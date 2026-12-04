import Game.Metadata

World "Flux"
Level 6

open Topology Filter Metric Set


Introduction "Das nächste Blatt gefällt dir gar nicht."

Statement (preamble := grind_mode 1) : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 := by
  Hint "**Du**:  Och nö!  Noch mehr von diesem Nachbarschaftszeugs!

  Robo schmunzelt.

  **Robo**:  Lass dich nicht einschüchtern.
  Das sind alles Sachen, die du kennst, nur vielleicht ein *bisschen* anders aufgeschrieben.
  Wir hatten fast dieselbe Aussage schon auf Espresso gesehen.  Lesen solltest du:

  - `𝓝 0` als „in der Nähe von $0$“,
  - `𝓝[≠] 0` als „nahe an $0$ aber nicht gleich $0$“,
  - `𝓝[>] 0` als „nahe an $0$ aber größer als $0$“, usw.

  Genauer stehen dort gewisse Mengen von Mengen.
  Für eine Teilmenge $s \\subseteq \\mathbb\{R}$ besteht `𝓝[s] 0` aus allen Obermengen von Schnitten der Form $s \\cap U$, wobei $U$ eine Umgebung von $0$ ist.
  Jedes Beispiel oben ist von dieser Form:

  - `𝓝 0 = 𝓝[s] 0` mit $s = \\mathbb\{R}$,
  - `𝓝[≠] 0 = 𝓝[s] 0` mit $s = \\mathbb\{R}\\setminus\{0}$,
  - `𝓝[>] 0 = 𝓝[s] 0` mit $s = (0,\\infty)$, usw.

  **Du**:  Na schön.  Mengen von Mengen.
  Und das `≤` in der Aussage `𝓝[≠] 0 ≤ 𝓝 0` heißt hier noch einmal …?

  **Robo**:  In diesem Beispiel bedeutet das so viel wie:
  Nullfolgen, die die Null vermeiden, sind insbesondere Nullfolgen.
  Als Mengen von Mengen gelesen heißt das „`𝓝[≠] 0 ⊇ 𝓝 0`“, auch wenn das kein gutes Leansch ist.

  **Du**:  Nicht `⊆`??

  **Robo**:  Nein, genau umgekehrt, wie auf Espresso.
  Aber wie dort leuchtet das ein, sobald du mit `nhdsWithin_mono`
  ```
  𝓝[s] 0 ≤ 𝓝[t] 0
  ```
  auf
  ```
  s ⊆ t
  ```
  zurückführst.
  Du musst nur zunächst die rechte Seite auf die richtige Form bringen.
  Formulier dazu am besten erst einmal `𝓝 (0 : ℝ) = 𝓝[univ] 0` mit `have` aus."
  have : 𝓝 (0 : ℝ) = 𝓝[univ] 0 := by
    simp
  rw [this]
  Hint (hidden := true) "**Robo**:  Richtig. Und jetzt `apply nhdsWithin_mono`."
  apply nhdsWithin_mono
  grind

Conclusion "**Schnecke**:  Immer noch alles okay bei euch?

**Robo**:  Ja, ja.

**Schnecke**:  Dann ist ja gut.
Ich hatte von hier oben nur den Eindruck, ihr kennt `nhdsWithin_le_nhds` nicht."
