import Game.Metadata

World "Flux"
Level 9

open Topology Filter

/---/
TheoremDoc tendsto_nhdsWithin_congr as "tendsto_nhdsWithin_congr" in "Function"

Statement : Tendsto (fun (x:ℝ) ↦ x/|x|) (𝓝[<] 0) (𝓝 (-1)) := by
  Hint (strict := true) "**Robo**:  Schau mal an.
  Wieder so ein linksseitiger Grenzwert.
  Aber diesmal ist unklar, was der Funktionswert an der Stelle Null überhaupt ist.
  Damit können wir nicht wie eben argumentieren.

  **Du**: Aber der Grenzwert hängt ja sicherlich auch nur von den Funktionswerten links der Null ab, und die sind alle `-1`!

  **Robo**:  Stimmt!  Dann schreib das doch mal auf.
  ```
  have h : ∀ s ∈ Set.Iio (0:ℝ), (fun x ↦ -1) s = (fun (x:ℝ) ↦ x/|x|) s
  ```
  "
  Branch
    have : ∀ s ∈ Set.Iio 0, (fun x ↦ -1) s = (fun x ↦ x/|x|) s
    Hint "**Robo**:  Vorsicht.  Ich glaube, da haben jetzt einige Zahlen den falschen Typ."
  Branch
    have : ∀ s ∈ Set.Iio 0, (fun x ↦ x/|x|) s = (fun x ↦ -1) s
    Hint "**Robo**:  Vorsicht.  Ich glaube, da haben jetzt einige Zahlen den falschen Typ."
  Branch
    have : ∀ s ∈ Set.Iio (0:ℝ), (fun (x:ℝ) ↦ x/|x|) s = (fun x ↦ -1) s
    Hint "**Robo**:  Ich würds anders herum sagen, aber wie du möchtest."
  have h : ∀ s ∈ Set.Iio (0:ℝ), (fun x ↦ -1) s = (fun (x:ℝ) ↦ x/|x|) s := by
    intro s hs
    simp at hs
    Hint "**Robo**:  Es würde vermutlich helfen, hier einmal `|s| = -s` festzuhalten."
    have : |s| = -s := by
      simp
      grind
    ring
    grind
  Hint "**Du**:  Und jetzt??

  **Robo**: Na jetzt benutzt du `{h}`, um die gegebene Funktion im Beweisziel durch die konstante Funktion `-1` zu ersetzen.
  Das müsste mit `tendsto_nhdsWithin_congr` klappen."
  apply tendsto_nhdsWithin_congr h
  Hint (hidden := true) "**Robo**:  Erinner dich an `tendsto_const_nhds`."
  apply tendsto_const_nhds

NewTheorem tendsto_nhdsWithin_congr
