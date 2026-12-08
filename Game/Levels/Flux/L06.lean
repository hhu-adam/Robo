import Game.Metadata

World "Flux"
Level 6

open Topology Filter Metric Set


Introduction "Intro Flux L06"

Statement (preamble := grind_mode 1) : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 := by
  Hint "[Hint flux06a] Read `𝓝 0` as near $0$, `𝓝[≠] 0` as near 0 but not equal to 0, and `𝓝[>] 0` as near 0 and greater than 0.
    For a subset $s \\subseteq \\mathbb\{R}$, `𝓝[s] 0` consists of all supersets of sets $s \\cap U$ where $U$ is a neighbourhood of 0.
    Examples: `𝓝 0 = 𝓝[s] 0` with $s = \\mathbb\{R}$, `𝓝[≠] 0 = 𝓝[s] 0` with $s = \\mathbb\{R}\\setminus\{0}$, `𝓝[>] 0 = 𝓝[s] 0` with $s = (0,\\infty)$.
    The relation `≤` in `𝓝[≠] 0 ≤ 𝓝 0` means `𝓝[≠] 0 ⊇ 𝓝 0` as sets of sets, not `⊆`.
    Use `nhdsWithin_mono`
    ```
    𝓝[s] 0 ≤ 𝓝[t] 0
    ```
    to reduce this to
    ```
    s ⊆ t
    ```
    First state `𝓝 (0 : ℝ) = 𝓝[univ] 0` with `have`."
  have : 𝓝 (0 : ℝ) = 𝓝[univ] 0 := by
    simp
  rw [this]
  Hint (hidden := true) "[Hint flux06b] Now `apply nhdsWithin_mono`."
  apply nhdsWithin_mono
  grind

Conclusion "Conclusion Flux L06: `nhdsWithin_le_nhds`"
