import Game.Levels.Flux.L01
import Game.Levels.Flux.L02
import Game.Levels.Flux.L03
import Game.Levels.Flux.L04
import Game.Levels.Flux.L05
import Game.Levels.Flux.L06
import Game.Levels.Flux.L07
import Game.Levels.Flux.L08
import Game.Levels.Flux.L09
import Game.Levels.Flux.L10
import Game.Levels.Flux.L11
import Game.Levels.Flux.L12

/-!
The planet `Flux` introduces limits and derivatives via the slope of secant lines:
from `slope` and `Tendsto` up to `HasDerivAt`, ending with the non-differentiability
of `|x|` at `0`.
-/

World "Flux"
Title "Flux"

Image "images/Derivatives.png"

/-
Introduction "
**Du**:  Sag mal, Robo, was ist das denn dort für ein Wollknäuel?

Als ihr näher kommt, erkennt ihr, dass das Wollknäuel in Wahrheit eine riesige Pflanze ist, deren unfassbar langer Stängel sich mehrfach um den Planeten windet.  Die Blätter sind klein und unscheinbar.
Robo schafft es irgendwie, zu der Stelle zu navigieren, an der die Pflanze aus dem Boden schießt.
Und dort, nur ein kurzes Stück am Stängel aufwärts, sitzt eine große Schnecke.
Ihr klettert hinauf.

**Robo**:  Guten Tag, ich hoffe, es ist ok, dass wir hier landen.  Ich bin Robo.  Und du?

**Schnecke**:  Weiß nicht. Manche nennen mich Newton. Andere nennen mich Leibniz …
Schnecken haben ja eigentlich keine Namen.

**Robo**: Und was machst du hier?

**Schnecke**: Ich kümmere mich um meine Bohne.
Siehst du doch.
Ich prüfe den Stängel.
Ich muss aufpassen, dass er nirgends einen Knick hat.
Sonst staut sich innen das Wasser, und die Nährstoffe kommen nicht zu allen Blättern.

**Du**:  Und wozu hast du dieses …

Du zeigst auf ein altertümlich anmutendes Messgerät, das sie mit sich führt.

**Schnecke**: Mein Astrolabium?
Na, das habe ich doch gerade erklärt.
Um zu sehen, ob hier ein Knick ist, peile ich ein Stück des Stängels an und lese ab, wie steil es ansteigt.
Dann peile ich ein kürzeres Stück an, ein noch kürzeres, usw.
Und dasselbe in die andere Richtung.
Wenn sich die Werte beruhigen und übereinstimmen, ist der Stängel glatt.
Wenn nicht, muss ich Hilfe holen.

**Du**:  Klingt mühsam …

**Schnecke**:  Hauptsache, das Ergebnis stimmt.
Falls euch langweilig ist – ihr findet unten am Stängel ein kleines Fach mit Notizen, wo alles genau erklärt ist.
Die könnt ihr euch ja mal anschauen.
"
-/
Introduction "Intro Flux"
