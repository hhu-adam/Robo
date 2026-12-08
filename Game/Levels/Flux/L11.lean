import Game.Metadata
import Mathlib.Analysis.Calculus.Deriv.Slope

World "Flux"
Level 11

open Topology Filter Set

/---/
TheoremDoc hasDerivAt_iff_tendsto_slope as "hasDerivAt_iff_tendsto_slope" in "Function"

Introduction "Intro Flux L11"

Statement (preamble := grind_mode 1) {x : ℝ} :
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    HasDerivAt f (2*x) x  := by
  Hint "[Hint flux11a] `HasDerivAt f c x` means that `f` has derivative `c` at `x`; so `HasDerivAt f` is followed by the derivative and then the point.
    First rewrite with `hasDerivAt_iff_tendsto_slope`."
  rw [hasDerivAt_iff_tendsto_slope]
  Hint (strict := true) "[Hint flux11b] `f` has derivative `c` at `x` means that the slope of f converges to c near, but not at, x:
    $$
    f'(x) = \\lim_\{y\\to x, y\\neq x} \\frac\{f(y)-f(x)}\{y-x}
    $$
    For $f(x) = x^2$ we computed the slope before.
    State it with `have`: for all $y$ in the complement of $\{x}$, $y + x$ is the slope of $f$ between y and $x$."
  Branch
    have h : ∀ y ∈ (univ : Set ℝ), y + x = slope f x y
    Hint "[Hint flux11c] This will not work. It is false for `y = x`."
  Branch
    have h : ∀ y ∈ (univ : Set ℝ),  slope f x y = y + x
    Hint "[Hint flux11c] This will not work. It is false for `y = x`."
  Branch
    have h : ∀ y ∈ ({x} : Set ℝ)ᶜ , slope f x y = x + y
    Hint (hidden := true) "[Hint flux11d] Looks good, but better formulate the equation the other way round: `y + x = slope f x y`."
  have h : ∀ y ∈ ({x}ᶜ : Set ℝ) , y + x = slope f x y := by
    intro y hy
    rw [slope_def_field]
    grind
  Hint "[Hint flux11e] Use `tendsto_nhdsWithin_congr` to replace `slope f x` in the goal by `y + x`."
  apply tendsto_nhdsWithin_congr h
  Hint (strict := true) "[Hint flux11f] Generalise from `𝓝[≠] x` to `𝓝 x`; the rest is then easy."
  Branch
    have : Tendsto (fun y : ℝ ↦ y + x) (𝓝 x) (𝓝 (2 * x)) := by
      Hint "[Hint flux11g] Since $y \\mapsto y + x$ is continuous, use `Continuous.tendsto'`."
      apply Continuous.tendsto'
      · fun_prop
      · ring
    Hint (hidden := true) "[Hint flux11h] Look at `Tendsto.mono_left` again."
    apply Tendsto.mono_left this
    apply nhdsWithin_le_nhds
  have hn : 𝓝[≠] x ≤ 𝓝 x := by
    Hint "[Hint flux11i] Yes, that is a good intermediate step."
    apply nhdsWithin_le_nhds
  Hint (hidden := true) "[Hint flux11j] Look at the statement of `Tendsto.mono_left` again. Last time we applied it as `Tendsto.mono_left _ {hn}`."
  apply Tendsto.mono_left _ hn
  Hint (hidden := true) "[Hint flux11k] Now only `Continuous.tendsto'` remains."
  apply Continuous.tendsto'
  · fun_prop
  · ring

NewTheorem hasDerivAt_iff_tendsto_slope
NewDefinition HasDerivAt
