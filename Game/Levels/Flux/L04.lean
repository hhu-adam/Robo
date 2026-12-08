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
  Hint "[Hint flux04a] `Tendsto f (𝓝 a) (𝓝 c)` means that $f(x)$ converges to $c$ as $x$ converges to $a$.
    In terms of neighbourhood filters: for every neighbourhood $U$ of c, the preimage $f^\{-1}(U)$ is a neighbourhood of a.
    This is continuity at a with value c.
    For maps $f$ from $\\mathbb\{R}$ to R, read it as $f(x) \\to c$ for $x \\to a$.
    The map is constant, so use `tendsto_const_nhds`."
  apply tendsto_const_nhds


Conclusion "Conclusion Flux L04"

NewTheorem tendsto_const_nhds
NewDefinition Filter.Tendsto
