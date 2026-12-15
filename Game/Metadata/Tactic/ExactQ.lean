import GameApi
import Lean.Elab.Tactic.LibrarySearch

/-!
# A game version of `exact?`

Replaces `exact?` in the game. Like Lean's `exact?`, it applies a lemma to the goal and closes
the remaining goals with `solve_by_elim`, but it only tries

* the hypotheses of the goal, and
* the theorems the player has unlocked in the current level,

instead of every theorem in the library. If it finds a proof, it says
`Try 'exact the_theorem h₁ h₂'`, but it does **not** close the goal.

The unlocked theorems are computed like the game server does in `findForbiddenTactics`:
the level's theorems (from `.lake/gamedata`) which are neither disabled nor locked, or locked
but in the player's inventory. The server writes the inventory into the `Runner` command in
front of the player's proof, which is where this tactic reads it from.

The file is self-contained, it only needs `GameApi`, so it works with an unmodified game server.
-/

namespace GameExact

open Lean Meta Elab Tactic LibrarySearch

/-- The level and the player's inventory of the `Runner` command around the tactic. -/
structure RunnerInfo where
  world : Name
  level : Nat
  inventory : Array String
  deriving Repr

/-- Parses the line `Runner "game" "world" level (difficulty := d) (inventory := [...]) := by`
which the game server puts in front of the player's proof. -/
def parseRunnerLine? (line : String) : Option RunnerInfo := do
  guard (line.startsWith "Runner \"")
  -- `Runner `, game, ` `, world, ` level (difficulty := …`
  let quoted := line.splitOn "\""
  let world ← quoted[3]?
  let levelStr ← (← quoted[4]?).splitOn " " |>.find? (· ≠ "")
  let level ← levelStr.toNat?
  let afterInventory ← (line.splitOn "(inventory := ")[1]?
  let list ← (afterInventory.splitOn "]").head?
  let json ← (Json.parse (list ++ "]")).toOption
  let inventory ← (fromJson? json : Except String (Array String)).toOption
  return { world := world.toName, level, inventory }

/-- The last `Runner` command in the document before the current tactic, if any. -/
def currentRunner? : TacticM (Option RunnerInfo) := do
  let fileMap ← getFileMap
  let some pos := (← getRef).getPos? | return none
  let line := (fileMap.toPosition pos).line
  let lines := (fileMap.source.splitOn "\n").take line
  return lines.reverse.findSome? parseRunnerLine?

/-- The current level: from the `Runner` command if there is one, otherwise from the `World`
and `Level` commands of the file, with an empty inventory. -/
def currentLevel? : TacticM (Option RunnerInfo) := do
  if let some info ← currentRunner? then return info
  try
    let id ← GameServer.getCurLevelId
    return some { world := id.world, level := id.level, inventory := #[] }
  catch _ => return none

/-- The theorems the player may use in the level, like `findForbiddenTactics` decides it. -/
def unlockedTheorems (info : RunnerInfo) : MetaM (Array Name) := do
  let .ok level ← (GameServer.loadLevelData "." info.world info.level).toBaseIO
    | return #[]
  let env ← getEnv
  return level.theorems.filterMap fun tile =>
    let name := tile.name
    if tile.disabled then none
    else if tile.locked && !info.inventory.contains name.toString then none
    -- the theorem of the level itself
    else if level.statementName == some name.toString then none
    else if !env.contains name then none
    else some name

def isTheorem {m : Type → Type} [Monad m] [MonadEnv m] (name : Name) : m Bool :=
  return (← getEnv).find? name matches some (.thmInfo ..)

/-- The lemmas which Lean's `exact?` uses for side goals besides the hypotheses. -/
def defaultSideLemmas : List Name := [``rfl, ``trivial, ``congrFun, ``congrArg]

register_option exactq.intro : Bool := {
  defValue := false
  descr := "whether the game's `exact?` may introduce the binders of the goal (`A → B`, `∀ x, …`) \
    itself, as Lean's `exact?` does. If false, the player has to use `intro` first."
}

/-- `solve_by_elim` as in Lean's `exact?`, but with the side lemmas `extra` instead of the
defaults, and introducing binders of the goals only if `intro`. -/
def solveSideGoals (extra : List Name) (goals : List MVarId) (intro := true) :
    MetaM (List MVarId) := do
  let cfg : SolveByElim.SolveByElimConfig :=
    { maxDepth := 6, exfalso := false, symm := true, commitIndependentGoals := true,
      transparency := ← getTransparency, constructor := false, intro }
  let (lemmas, ctx) ← SolveByElim.mkAssumptionSet (noDefaults := true) (star := true)
    (extra.map fun n => ⟨(mkCIdent n).raw⟩) [] #[]
  SolveByElim.solveByElim cfg lemmas ctx goals

/-- The ways to apply each theorem: itself, and both directions if it is an `↔`. -/
def candidateLemmas (theorems : Array Name) : MetaM (Array (Name × DeclMod)) := do
  let mut res := #[]
  for name in theorems do
    res := res.push (name, .none)
    let isIff ← forallTelescopeReducing (← getConstInfo name).type fun _ type =>
      return type.isAppOfArity ``Iff 2
    if isIff then
      res := res.push (name, .mp) |>.push (name, .mpr)
  return res

/--
The metavariable contexts in which `goal` is closed: first by the hypotheses alone, then by
applying one of `theorems` (as Lean's `exact?` does with all theorems). Only the first one
unless `all`. The binders of `goal` itself are introduced only if `intro`. The state is left
unchanged.
-/
def search (goal : MVarId) (theorems : Array Name) (sideLemmas : List Name) (all : Bool)
    (intro := true) : MetaM (Array MetavarContext) := do
  let s ← saveState
  let mut found := #[]
  try
    if (← solveSideGoals sideLemmas [goal] intro).isEmpty then
      found := found.push (← getMCtx)
  catch _ => pure ()
  s.restore
  if !found.isEmpty && !all then return found
  let candidates ← librarySearchSymm (fun _ => candidateLemmas theorems) goal
  let tryLemma : Candidate → MetaM (List MVarId) := fun ((g, mctx), (name, mod)) => do
    setMCtx mctx
    let lem ← mkLibrarySearchLemma name mod
    let newGoals ← g.apply lem { allowSynthFailures := true }
    solveSideGoals sideLemmas newGoals
  match ← tryOnEach tryLemma candidates (collectAll := all) with
  | none =>
    found := found.push (← getMCtx)
    s.restore
  | some results =>
    found := found ++ (results.filter (·.1.isEmpty)).map (·.2)
  return found

/-- The theorems among the identifiers of `stx`. Unlike `findForbiddenTactics`, this also
finds `foo` in `foo.mpr`. -/
partial def theoremIdents (stx : Syntax) : MetaM (Array Name) := do
  match stx with
  | .ident _ _ val _ =>
    let names ← try resolveGlobalName val catch _ => pure []
    names.toArray.map (·.1) |>.filterM isTheorem
  | .node _ _ args => args.foldlM (fun acc arg => return acc ++ (← theoremIdents arg)) #[]
  | _ => return #[]

/-- The proof `e` of `type` as syntax which uses no other theorems than `allowed` and
elaborates again, if there is such a way to print it. -/
def printable? (e : Expr) (type : Expr) (allowed : Array Name) : TermElabM (Option Term) := do
  -- `Nat.le_trans h₁ h₂` rather than `h₁.trans h₂`, unless only the latter is allowed
  for generalized in [false, true] do
    let stx ← withOptions (·.setBool `pp.fieldNotation.generalized generalized) do
      PrettyPrinter.delab e
    unless (← theoremIdents stx).all allowed.contains do continue
    let s ← saveState
    let ok ← try
        let e' ← Term.withoutErrToSorry <| Term.elabTermEnsuringType stx type
        Term.synthesizeSyntheticMVarsNoPostponing
        pure !(← instantiateMVars e').hasMVar
      catch _ => pure false
    s.restore
    if ok then return some stx
  return none

/-- All suggestions for the main goal with the unlocked `theorems`, or only the first one.
The state is left unchanged. -/
def suggestions (theorems : Array Name) (all : Bool := false) : TacticM (Array Term) := do
  let mvar ← getMainGoal
  let s ← saveState
  let sideLemmas ← defaultSideLemmas.filterM fun n =>
    return !(← isTheorem n) || theorems.contains n
  -- Lean's `exact?` starts with `intros`; the game's leaves that to the player by default
  let intro := exactq.intro.get (← getOptions)
  let goal ← if intro then pure (← mvar.intros).2 else pure mvar
  let res ← goal.withContext do
    let mut res := #[]
    for mctx in ← search goal theorems sideLemmas (all := true) (intro := intro) do
      -- e.g. `(fun {m n} => foo.mpr) h` from applying the `↔` theorem `foo`
      let e ← withMCtx mctx do Core.betaReduce (← instantiateMVars (mkMVar mvar))
      if let some stx ← mvar.withContext <| printable? e (← mvar.getType) theorems then
        res := res.push stx
        if !all then break
    return res
  s.restore
  return res

/-- The unlocked theorems of the current level, see `unlockedTheorems`. -/
def currentUnlockedTheorems : TacticM (Array Name) := do
  match ← currentLevel? with
  | some info => unlockedTheorems info
  | none => return #[]

@[tactic Lean.Parser.Tactic.exact?]
def evalGameExact : Tactic := fun stx => do
  let theorems ← currentUnlockedTheorems
  match (← suggestions theorems).toList with
  | s :: _ => logInfoAt stx m!"Try 'exact {s}'"
  | [] => logInfoAt stx m!"`exact?` could not find a proof with your hypotheses and theorems."

end GameExact
