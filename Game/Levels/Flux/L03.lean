import Game.Metadata
import Mathlib.LinearAlgebra.AffineSpace.Slope

World "Flux"
Level 3

Introduction "Auf dem nächsten Blatt steht noch ein Beispiel."

Statement {x y : ℝ} (h : x ≠ y) :
    let f : ℝ → ℝ := fun x => x ^ 2
    slope f x y = x + y := by
  rw [slope_def_field]
  grind
