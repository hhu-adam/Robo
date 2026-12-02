import Lean

open Lean PrettyPrinter.Delaborator

--     We don't want to display “match x with …”

/-- Delaborator for functions on products like `α × β → γ`:
display `fun x ↦ match x with | (m, n) => body` as `fun (m, n) ↦ body`.
Works for tuples of any length, and also when binder types are shown
(`pp.funBinderTypes`, e.g. for the values of `let` hypotheses). -/
@[delab lam]
def delabLamTuple : Delab :=
  -- TODO: add the right options from Lean.PrettyPrinter.Delaborator.Options
  -- here, so that `set_option pp.XXX` has de desired effect.
  whenPPOption getPPNotation do
  let stx ← delabLam
  match stx with
  | `(fun $x:ident ↦ match $x₁:ident with | ($m, $ns,*) => $body)
  | `(fun ($x:ident : $_) ↦ match $x₁:ident with | ($m, $ns,*) => $body) =>
    guard <| x.getId == x₁.getId
    `(fun ($m, $ns,*) ↦ $body)
  | _ => pure stx
