import Game.Metadata
import Mathlib.Analysis.Calculus.Deriv.Slope

World "Flux"
Level 11

open Topology Filter

/---/
TheoremDoc hasDerivAt_iff_tendsto_slope as "hasDerivAt_iff_tendsto_slope" in "Function"

Introduction "**Du**:  Oh, schau mal.  Das sieht ja jetzt fast wie Mathematik aus!"

Statement (preamble := grind_mode 1) {x : ℝ} :
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    HasDerivAt f (2 * x) x  := by
  Hint "**Du**:  Ich nehme an, `HasDerivAt f y x` bedeutet, `f` hat an der Stelle `x` die Ableitung `y`?

  **Robo**:  Ganz genau.  Du solltest das hier als erstes mit `hasDerivAt_iff_tendsto_slope` auf eine brauchbarere Form bringen."
  rw [hasDerivAt_iff_tendsto_slope]
  Hint "**Robo**:  Na bitte.  Dass `f` an der Stelle `x` die Ableitung `y` hat heißt eben:
  Die Steigung von `f` konvergiert in der Nähe (aber abseits von) `x` gegen `y`.

  "
  Hint (strict := true) "[Hint l49nj] We computed this slope earlier. Reproduce it here with `have`:
  `have : ∀ y ∈ ({x} : Set ℝ)ᶜ …`"
  have h : ∀ y ∈ ({x} : Set ℝ)ᶜ , y + x = slope f x y := by
    intro y hy
    rw [slope_def_field]
    grind
    /-
    TODO: This does not work in the browser.
    -/
  Hint (strict := true) "[Hint m8bkd] Excellent.  Now can use following fact:
    if two functions `f` and `g` agree on some set `s`, and the values of `f`
    along some sequence in `s` converge, then the values of `g` along that
    sequence also converge, and to the same value.
    This is `tendsto_nhdsWithin_congr`.
    `apply` it with the equality of functions {h} as hypothesis."
  apply tendsto_nhdsWithin_congr h
  Branch
    have hn : 𝓝[≠] x ≤ 𝓝 x := by
      Hint "useful step"
      apply nhdsWithin_le_nhds
    apply Tendsto.mono_left _ hn
    apply Continuous.tendsto'
    · fun_prop
    · ring
  Hint (strict := true) "[Hint bs7xd] Now compute the limit of `y ↦ y + x` at `x`.
    Start with `have : Tendsto (fun y : ℝ ↦ y + x) (𝓝 x) (𝓝 …)"
  Hint (strict := true) (hidden := true) "[Hint bs7xd] `(𝓝 (2 * x))`"
  have : Tendsto (fun y : ℝ ↦ y + x) (𝓝 x) (𝓝 (2 * x)) := by
    Hint "[Hint tscyx] Notice that $f(y) = y + x$ is continuous.
    Remember `Continuous.tendsto'`."
    apply Continuous.tendsto'
    · fun_prop
    · ring
  Hint (hidden := true) "[Hint bs7xd] Remember `Tendsto.mono_left`"
  apply Tendsto.mono_left this
  apply nhdsWithin_le_nhds

NewTheorem hasDerivAt_iff_tendsto_slope
NewDefinition HasDerivAt
