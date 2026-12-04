import Game.Metadata
import Mathlib.LinearAlgebra.AffineSpace.Slope

World "Flux"
Level 2

Statement {x y : ℝ} (h : x ≠ y) :
    let f : ℝ → ℝ := fun x ↦ x
    slope f x y = 1 := by
  Hint "**Du**: Und hier steht, dass die Identität Steigung `1` hat?

  **Robo**:  Ja. Setz einfach wie eben die Definition ein.
  Der Rest müsste dann wie von selbst gehen."
  rw [slope_def_field]
  Hint (hidden := true) "Robo reicht dir eine Kaffeebohne."
  Branch
    simp [f]
    Hint (hidden := true) "Robo reicht dir eine Kaffeebohne."
  grind
