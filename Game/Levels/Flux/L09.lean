import Game.Metadata

World "Flux"
Level 9

open Topology Filter

/---/
TheoremDoc tendsto_nhdsWithin_congr as "tendsto_nhdsWithin_congr" in "Function"

Statement : Tendsto (fun (x:ℝ) ↦ x/|x|) (𝓝[<] 0) (𝓝 (-1)) := by
  Hint (strict := true) "[Hint flux09a] The left-sided limit depends only on the values left of 0, and these are all `-1`.
    State this:
    ```
    have h : ∀ s ∈ Set.Iio (0:ℝ), (fun x ↦ -1) s = (fun (x:ℝ) ↦ x/|x|) s
    ```"
  Branch
    have : ∀ s ∈ Set.Iio 0, (fun x ↦ -1) s = (fun x ↦ x/|x|) s
    Hint "[Hint flux09b] Some numbers have the wrong type."
  Branch
    have : ∀ s ∈ Set.Iio 0, (fun x ↦ x/|x|) s = (fun x ↦ -1) s
    Hint "[Hint flux09b] Some numbers have the wrong type."
  Branch
    have : ∀ s ∈ Set.Iio (0:ℝ), (fun (x:ℝ) ↦ x/|x|) s = (fun x ↦ -1) s
    Hint "[Hint flux09c] The equation should be the other way round."
  have h : ∀ s ∈ Set.Iio (0:ℝ), (fun x ↦ -1) s = (fun (x:ℝ) ↦ x/|x|) s := by
    intro s hs
    simp at hs
    Hint "[Hint flux09d] State `|s| = -s` first."
    have : |s| = -s := by
      simp
      grind
    ring
    grind
  Hint "[Hint flux09e] Use `{h}` to replace the given function in the goal by the constant function `-1`, with `tendsto_nhdsWithin_congr`."
  apply tendsto_nhdsWithin_congr h
  Hint (hidden := true) "[Hint flux09f] Recall `tendsto_const_nhds`."
  apply tendsto_const_nhds

NewTheorem tendsto_nhdsWithin_congr
