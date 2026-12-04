import Game.Metadata
import Mathlib.LinearAlgebra.AffineSpace.Slope

World "Flux"
Level 1

Introduction "Die Notizen sind nicht schwer zu finden.
Ihr beugt euch über das erste Blatt."

Statement {x y : ℝ} {f : ℝ → ℝ} :
    slope f x y = (f y - f x) / (y - x)  := by
  Hint "**Du**: `slope` heißt Steigung, oder?

  **Robo**: Ja, genau – `slope f x y` ist die mittlere Steigung der Funktion `f` zwischen `x` und `y`.
  Und die kann man genau so ausrechnen, wie es hier steht.
  Du kannst einfach die linke Seite mit `slope_def_field` umformen."
  rw [slope_def_field]

/---/
TheoremDoc slope_def_field as "slope_def_field" in "Function"

NewTheorem slope_def_field
NewDefinition slope
