import Game.Metadata
import Mathlib.LinearAlgebra.AffineSpace.Slope

World "Flux"
Level 2

Statement {x y : ℝ} (h : x ≠ y) :
    let f : ℝ → ℝ := fun x ↦ x
    slope f x y = 1 := by
  Hint "[Hint flux02a] The identity function has slope `1`.
    Unfold the definition as before."
  rw [slope_def_field]
  Hint (hidden := true) "[Hint flux02b] Coffee bean"
  Branch
    simp [f]
    Hint (hidden := true) "[Hint flux02b] Coffee bean"
  grind
