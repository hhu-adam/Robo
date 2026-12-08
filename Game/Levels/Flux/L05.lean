import Game.Metadata
import Mathlib.LinearAlgebra.AffineSpace.Slope

World "Flux"
Level 5

open Topology Filter

/- The absolute value function is continuous, so its limit
   at `0` is simply its value there: `|0| = 0`.
-/

/---/
TheoremDoc Continuous.tendsto' as "Continuous.tendsto'" in "Function"

Statement (preamble := grind_mode 1) :
    Tendsto (fun (x : ℝ) => |x|) (𝓝 0) (𝓝 0) := by
  Hint "[Hint flux05a] The absolute value function is continuous at $0$ with value 0.
    Since it is continuous everywhere, use `Continuous.tendsto'`."
  apply Continuous.tendsto'
  Hint (hidden := true) "[Hint flux05b] Recall `fun_prop`."
  fun_prop
  grind

NewTheorem Continuous.tendsto'
