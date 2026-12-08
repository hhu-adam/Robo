import Game.Metadata
import Mathlib.LinearAlgebra.AffineSpace.Slope

World "Flux"
Level 1

Introduction "Intro Flux L01"

Statement {x y : ℝ} {f : ℝ → ℝ} :
    slope f x y = (f y - f x) / (y - x)  := by
  Hint "[Hint flux01a] `slope` is the slope function: `slope f x y` is the average slope of `f` between `x` and `y`.
    Rewrite the left side with `slope_def_field`."
  rw [slope_def_field]

/---/
TheoremDoc slope_def_field as "slope_def_field" in "Function"

NewTheorem slope_def_field
NewDefinition slope
