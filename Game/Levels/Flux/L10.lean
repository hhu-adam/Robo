import Game.Metadata

World "Flux"
Level 10

open Topology Filter

/-- Grenzwerte sind eindeutig: Konvergiert `f` entlang desselben Filters sowohl gegen `a`
als auch gegen `b`, dann ist `a = b`.-/
TheoremDoc tendsto_nhds_unique as "tendsto_nhds_unique" in "Function"

Statement (f : ℝ → ℝ) (a b : ℝ) (h₁ : Tendsto f (𝓝[≠] 0) (𝓝 a))
    (h₂ : Tendsto f (𝓝[≠] 0) (𝓝 b)) : a = b := by
  Hint "**Du**:  Kannst du mir sagen, was `Tendsto f (𝓝[≠] 0) (𝓝 b)` für ein Grenzwert ist?

  **Robo**: Klar.
  `Tendsto f (𝓝[≠] 0) (𝓝 b)` bedeutet, $b$ ist der Grenzwert von $f(x)$ für $x$ gegen Null, aber ungleich $0$.
  Anders ausgedrückt:  Jedes Urbild einer Umgebung von `b` enthält zumindest eine *punktierte* Umgebung $U\\setminus\{0}$ von Null.

  **Du**:  Und diese Grenzwerte – wird hier behauptet – sind eindeutig?

  **Robo**:  Ja, klar sind die eindeutig.  Alle Grenzwerte in $\\mathbb\{R}$ sind eindeutig.
  Diese Eindeutigkeit heißt auf Leansch `tendsto_nhds_unique`."
  Hint (hidden := true) "**Robo**:  Probier mal `apply tendsto_nhds_unique h₁ h₂`."
  apply tendsto_nhds_unique h₁ h₂

Conclusion "Ihr schaut noch einmal hoch zur Schnecke.
Sie scheint sich nicht bewegt zu haben, wirkt aber schwer beschäftigt."

NewTheorem tendsto_nhds_unique
