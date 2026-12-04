import Game.Metadata
import Mathlib.Analysis.Calculus.Deriv.Slope

World "Flux"
Level 12

open Topology Filter

Introduction "Das letzte Blatt.  Ihr seid beide gespannt, was auf diesem Planeten der Weisheit letzter Schluss ist."

Statement (preamble := grind_mode 1) (c : ℝ) :
    let f : ℝ → ℝ := fun x ↦ |x|
    ¬ HasDerivAt f c 0 := by
  Hint (strict := true) "**Robo**:  Hätten wir uns eigentlich denken können, worauf das alles hinausläuft:
    Ein Knick ist nicht differenzierbar.

    **Du**:  Ich glaube, ich erinnere mich auch, wie man das zeigt:
    von links kommend ist die Steigung konstant `-1`, von rechts kommend konstant `+1`, aber
    für Differenzierbarkeit müssen beide Steigungen übereinstimmen.

    **Robo**:  Also ein Widerspruchsbeweis?
    "
  by_contra h
  Hint (hidden := true) "**Robo**:  Du solltest die Definition von `HasDerivAt` jedenfalls wieder mit `hasDerivAt_iff_tendsto_slope` ausschreiben."
  rw [hasDerivAt_iff_tendsto_slope] at h
  Hint "**Robo**:  Ich würde vorschlagen, du zeigst separat `c = 1` und `c = -1`.
  Das sollte als Widerspruch reichen."
  have e₁ : c = 1 := by
    Hint (hidden := true) "**Robo**:  Du musst bestimmt wieder so Sachen wie `𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0` oder `∀ x ∈ Set.Ioi 0, 1 = slope f 0 x` zeigen."
    have hn : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0:= by
      apply nhdsWithin_mono
      grind
    have hc := Tendsto.mono_left h hn
    have pos_slope : ∀ x ∈ Set.Ioi 0, 1 = slope f 0 x := by
      intro y hy
      rw [slope_def_field]
      grind
    have h1 : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 1) := by
      apply tendsto_nhdsWithin_congr pos_slope
      apply tendsto_const_nhds
    apply tendsto_nhds_unique hc h1
  Hint (strict := true)"**Robo**:  Super!  Und jetzt `c = -1`, genauso."
  have e₂ : c = -1 := by
    have hn : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0:= by
      apply nhdsWithin_mono
      grind
    have hc := Tendsto.mono_left h hn
    have neg_slope : ∀ x ∈ Set.Iio 0, -1 = slope f 0 x := by
      intro y hy
      rw [slope_def_field]
      grind
    have h1 : Tendsto (slope f 0) (𝓝[<] 0) (𝓝 (-1)) := by
      apply tendsto_nhdsWithin_congr neg_slope
      apply tendsto_const_nhds
    apply tendsto_nhds_unique hc h1
  grind

Conclusion "**Schnecke**: Seid ihr schon fertig?

**Robo**:  Ja, sieht so aus.  Und du?

**Schnecke**:  Ich habe Zeit.  Aber schön, dass ihr mal vorbeigeschaut habt!"
