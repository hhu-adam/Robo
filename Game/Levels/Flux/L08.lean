import Game.Metadata

World "Flux"
Level 8

open Topology Filter

/---/
TheoremDoc Filter.Tendsto.mono_left as "Tendsto.mono_left" in "Function"

Introduction "Intro Flux L08"

Statement (preamble := grind_mode 1) :
    Tendsto (fun (x : ℝ) ↦ |x|) (𝓝[<] 0) (𝓝 0) := by
  Hint (strict := true) "[Hint flux08a] This is the same statement as before, but without `[<]` in `𝓝[<] 0`.
    It is weaker: it only says that the left-sided limit at $0$ exists, i.e. the preimage of every neighbourhood of 0 contains the intersection of a neighbourhood of 0 with the ray $(-\\infty,0)$.
    Reduce it to
    ```
    Tendsto (fun (x : ℝ) ↦ |x|) (𝓝 0) (𝓝 0)
    ```
    using `𝓝[<] 0 ≤ 𝓝 0`."
  Branch -- older solution (a bit more typing)
    have h : Tendsto (fun (x : ℝ) ↦ |x|) (𝓝 0) (𝓝 0) := by
      Hint (hidden := true) "[Hint flux08b] Recall `Continuous.tendsto'`."
      apply Continuous.tendsto'
      fun_prop
      grind
    Hint "[Hint flux08c] The lemma needed here is `Tendsto.mono_left`."
    Hint (hidden := true) "[Hint flux08d] Try `apply Tendsto.mono_left {h}`"
    apply Tendsto.mono_left h
    Hint (hidden := true) "[Hint flux08e] This is the previous statement with `<` instead of `≠`. `nhdsWithin_le_nhds` holds for every set."
    apply nhdsWithin_le_nhds
  Branch -- very likely trap
    have : 𝓝[<] 0 ≤ 𝓝 0 := by
      Hint "[Hint flux08f] The `0` is a natural number. Write `𝓝[<] (0:ℝ) ≤ 𝓝 0` instead."
      apply nhdsWithin_le_nhds
  have hn : 𝓝[<] (0:ℝ) ≤ 𝓝 0 := by
    Hint (hidden := true) "[Hint flux08g] This is `nhdsWithin_le_nhds` again, now with `<`."
    apply nhdsWithin_le_nhds
  Hint "[Hint flux08h] The lemma needed here is
    ```
    Tendsto.mono_left (hf : Tendsto f l₂ l₃) (hl : l₁ ≤ l₂) : Tendsto f l₁ l₃
    ```
    With `hn` as `hl`, the goal is the conclusion of this lemma.
    The hypothesis `hf` is still missing; it can be proved later, or Lean can be asked to infer it via
    ```
    apply Tendsto.mono_left _ hn
    ```"
  apply Tendsto.mono_left _ hn
  Hint (hidden := true) "[Hint flux08i] Now only `Continuous.tendsto'` remains."
  apply Continuous.tendsto'
  fun_prop
  grind

NewTheorem Filter.Tendsto.mono_left
