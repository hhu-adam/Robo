import Game.Metadata

World "Flux"
Level 8

open Topology Filter

/---/
TheoremDoc Filter.Tendsto.mono_left as "Tendsto.mono_left" in "Function"

Introduction "Das nächste Blatt kommt dir irgendwie bekannt vor."

Statement (preamble := grind_mode 1) :
    Tendsto (fun (x : ℝ) ↦ |x|) (𝓝[<] 0) (𝓝 0) := by
  Hint (strict := true) "**Du**:  Hatten wir das nicht gerade schon einmal?

  **Robo**: Ja, fast.
  Wir hatten genau dieselbe Aussage bloß ohne das `[<]` in `𝓝[<] 0`.

  **Du**:  Und wie genau soll ich diese Variation jetzt interpretieren?

  **Robo**:  Die Aussage ist etwas schwächer.
  Hier wird nicht mehr behauptet, die Betragsfunktion sei an der Stelle $0$ stetig, sondern nur noch, dass der linksseitige Grenzwert an der Null existiert.
  Formal:  Das Urbild von jeder Umgebung von Null enthält einen Schnitt einer Umgebung der Null mit dem Strahl $(-\\infty,0)$.

  Da die Aussage schwächer ist, können wir sie bestimmt auf
  ```
  Tendsto (fun (x : ℝ) ↦ |x|) (𝓝 0) (𝓝 0)
  ```
  zurückführen, indem wir `𝓝[<] 0 ≤ 𝓝 0` benutzen.
  Formulier das doch mal aus."
  Branch -- older solution (a bit more typing)
    have h : Tendsto (fun (x : ℝ) ↦ |x|) (𝓝 0) (𝓝 0) := by
      Hint (hidden := true) "**Robo**:  Erinner dich an `Continuous.tendsto'`!"
      apply Continuous.tendsto'
      fun_prop
      grind
    Hint "**Robo**:  Jetzt fällt mir auch ein, welches Lemma wir hier brauchen:
    `Tendsto.mono_left`"
    Hint (hidden := true) "**Robo**:  Probier mal `apply Tendsto.mono_left {h}`"
    apply Tendsto.mono_left h
    Hint (hidden := true) "**Robo**:  Das ist die Aussage von eben, nur mit `<` statt `≠`.  `nhdsWithin_le_nhds` gilt für jede Menge."
    apply nhdsWithin_le_nhds
  Branch -- very likely trap
    have : 𝓝[<] 0 ≤ 𝓝 0 := by
      Hint "**Robo**:  Ah, nein.  Ich glaube, deine `0` ist eine natürliche Zahl.
      Schreib besser: `𝓝[<] (0:ℝ) ≤ 𝓝 0`."
      apply nhdsWithin_le_nhds
  have hn : 𝓝[<] (0:ℝ) ≤ 𝓝 0 := by
    Hint (hidden := true) "**Robo**: Das ist wieder `nhdsWithin_le_nhds`, diesmal mit `<`."
    apply nhdsWithin_le_nhds
  Hint "**Robo**:  Jetzt fällt mir auch ein, welches Lemma wir hier brauchen:
    ```
    Tendsto.mono_left (hf : Tendsto f l₂ l₃) (hl : l₁ ≤ l₂) :
      Tendsto f l₁ l₃
    ```
    Mit `hn` als `hl` ist unser Beweisziel genau die Folgerung dieses Lemmas.

    **Du**: Ja. Aber die Voraussetzung `hf` haben wir noch nicht ausgeschrieben.

    **Robo**: Kannst du ja noch nachholen.
    *Oder* du schaust mal, ob unser Papier nicht von selbst weiß, wie die heißen müsste.
    Probier mal
    ```
    apply Tendsto.mono_left _ hn
    ```
    "
  apply Tendsto.mono_left _ hn
  Hint (hidden := true) "**Robo**:  Sehr schön.  Jetzt nur noch `Continuous.tendsto'` und fertig."
  apply Continuous.tendsto'
  fun_prop
  grind

NewTheorem Filter.Tendsto.mono_left
