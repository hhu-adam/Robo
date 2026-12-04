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
  Hint "**Du**:  Wenn ich dich richtig verstanden habe, sollte ich diese Aussage jetzt lesen als:

  „Die Betragsfunktion ist an der Stelle $0$ stetig mit Funktionswert $0$“.

  Richtig?

  **Robo**:  Richtig!  Wobei die gegebene Funktion ja sogar global stetig ist.
  Ich denke, da kannst du einfach `Continuous.tendsto'` anwenden."
  apply Continuous.tendsto'
  Hint (hidden := true) "**Robo**:  Erinner dich an `fun_prop`!"
  fun_prop
  grind

NewTheorem Continuous.tendsto'
