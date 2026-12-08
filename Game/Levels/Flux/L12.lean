import Game.Metadata
import Mathlib.Analysis.Calculus.Deriv.Slope

World "Flux"
Level 12

open Topology Filter

Introduction "Intro Flux L12"

Statement (preamble := grind_mode 1) :
    let f : ℝ → ℝ := fun x ↦ |x|
    ¬∃ c : ℝ, HasDerivAt f c 0 := by
  Hint (strict := true) "[Hint flux12a] A kink is not differentiable: the slope from the left is constantly `-1`, from the right `+1`, but differentiability needs both slopes to agree.
    Proof by contradiction."
  by_contra h
  Hint (hidden := true) "[Hint flux12b] Take `c` with `HasDerivAt f c 0`."
  obtain ⟨c,hc⟩ := h
  Hint (hidden := true) "[Hint flux12c] Unfold `HasDerivAt` with `hasDerivAt_iff_tendsto_slope`."
  rw [hasDerivAt_iff_tendsto_slope] at hc
  Hint "[Hint flux12d] Show `c = 1` and `c = -1` separately; that gives a contradiction."
  have e₁ : c = 1 := by
    Hint (hidden := true) "[Hint flux12e] You need to show things like `𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0` or `∀ x ∈ Set.Ioi 0, 1 = slope f 0 x`."
    have hn : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0:= by
      apply nhdsWithin_mono
      grind
    have hcr := Tendsto.mono_left hc hn
    have pos_slope : ∀ x ∈ Set.Ioi 0, 1 = slope f 0 x := by
      intro y hy
      rw [slope_def_field]
      grind
    have h1r : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 1) := by
      apply tendsto_nhdsWithin_congr pos_slope
      apply tendsto_const_nhds
    apply tendsto_nhds_unique hcr h1r
  Hint (strict := true) "[Hint flux12f] Now `c = -1`, in the same way."
  have e₂ : c = -1 := by
    have hn : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0:= by
      apply nhdsWithin_mono
      grind
    have hcl := Tendsto.mono_left hc hn
    have neg_slope : ∀ x ∈ Set.Iio 0, -1 = slope f 0 x := by
      intro y hy
      rw [slope_def_field]
      grind
    have h1l : Tendsto (slope f 0) (𝓝[<] 0) (𝓝 (-1)) := by
      apply tendsto_nhdsWithin_congr neg_slope
      apply tendsto_const_nhds
    apply tendsto_nhds_unique hcl h1l
  grind

Conclusion "Conclusion Flux L12"
