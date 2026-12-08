import Game.Metadata

World "Flux"
Level 10

open Topology Filter

/-- Grenzwerte sind eindeutig: Konvergiert `f` entlang desselben Filters sowohl gegen `a`
als auch gegen `b`, dann ist `a = b`.-/
TheoremDoc tendsto_nhds_unique as "tendsto_nhds_unique" in "Function"

Statement (f : ℝ → ℝ) (a b : ℝ) (h₁ : Tendsto f (𝓝[≠] 0) (𝓝 a))
    (h₂ : Tendsto f (𝓝[≠] 0) (𝓝 b)) : a = b := by
  Hint "[Hint flux10a] `Tendsto f (𝓝[≠] 0) (𝓝 b)` means that $b$ is the limit of $f(x)$ as $x$ tends to zero with x not equal to $0$.
    Equivalently, every preimage of a neighbourhood of `b` contains a punctured neighbourhood $U\\setminus\{0}$ of 0.
    Limits in $\\mathbb\{R}$ are unique: `tendsto_nhds_unique`."
  Hint (hidden := true) "[Hint flux10b] Try `apply tendsto_nhds_unique h₁ h₂`."
  apply tendsto_nhds_unique h₁ h₂

Conclusion "Conclusion Flux L10"

NewTheorem tendsto_nhds_unique
