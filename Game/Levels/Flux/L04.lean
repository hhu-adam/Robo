import Game.Metadata

World "Flux"
Level 4

open Topology Filter

/-`Tendsto f (𝓝 a) (𝓝 b)` says that `f x` approaches `b` as `x` approaches `a` —
in usual notation, $\\lim_{x \\to a} f(x) = b$.

You already met the neighborhoods `𝓝 a` and `𝓝[s] a` on the planet *Espresso*.
Since `𝓝 a` consists of the points near `a`, the whole statement reads:
`f` sends points near `a` to points near `b`."
-/

/-- Die konstante Abbildung mit Wert `c` konvergiert überall gegen `c`.-/
TheoremDoc tendsto_const_nhds as "tendsto_const_nhds" in "Function"

Statement (a c : ℝ) :
    Tendsto (fun (x : ℝ) => c) (𝓝 a) (𝓝 c) := by
  Hint "**Du**: Das sieht jetzt aber komplizierter aus.

  **Robo**:  Nee, das ist nur kompliziert aufgeschrieben.
  `Tendsto f (𝓝 a) (𝓝 c)` bedeutet, dass $f(x)$ gegen $c$ konvergiert, wenn $x$ gegen $a$ konvergiert.

  **Du**:  Aber das ist wieder mit diesen … Nachbarschafts …

  **Robo**:  Ja, ja.  Das ist hier mit Umgebungsfiltern formuliert.
  Also, eigentlich bedeutet `Tendsto f (𝓝 a) (𝓝 c)`:

  > Für jede Umgebung $U$ von $c$
  > ist $f^\{-1}(U)$ eine Umgebung von $a$

  Das ist die allgemeine Definition von Stetigkeit an einer Stelle $a$ mit Funktionswert $c$.
  Aber wir reden hier ja über Abbildungen $f$ von $\\mathbb\{R}$ nach $\\mathbb\{R}$.
  Also kann man das auch einfach lesen als $f(x) \\to c$ für $x \\to a$.

  **Du**: Na gut.  Und die Funktion, um die es geht, ist … die konstante Abbildung!
  Na dann sollte das ja offensichtlich sein.

  **Robo**:  Sag ich doch.  Ich glaube, du kannst einfach `tendsto_const_nhds` anwenden."
  apply tendsto_const_nhds


Conclusion "**Schnecke**:  Kommt ihr zurecht?

**Robo**:  Glaub schon!  Lass dich nicht stören.

**Schnecke**:  Bei mir ist alles glatt.
Ich werde mal ein Epsilon höher kriechen."

NewTheorem tendsto_const_nhds
NewDefinition Filter.Tendsto
