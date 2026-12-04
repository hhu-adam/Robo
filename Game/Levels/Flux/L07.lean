import Game.Metadata

World "Flux"
Level 7

open Topology Filter Metric Set


/-The previous level reconstructed it from `nhdsWithin_mono`.  In fact Mathlib records the general
fact directly: a neighborhood filter within any set is at most the full neighborhood filter.  This
is `nhdsWithin_le_nhds`, and it is the form we use throughout the rest of the planet.
-/

Introduction "**Du**:  Was hat sie gesagt?

**Robo**: `nhdsWithin_le_nhds`.  Kannst du ja auch mal ausprobieren!
"

/---/
TheoremDoc nhdsWithin_le_nhds as "nhdsWithin_le_nhds" in "Function"

Statement (preamble := grind_mode 1) : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 := by
  apply nhdsWithin_le_nhds

Conclusion ""

NewTheorem nhdsWithin_le_nhds
