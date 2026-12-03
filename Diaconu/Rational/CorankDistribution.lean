module

public import Diaconu.Rational.IntegerTwist

/-!
# The corank distribution (S2) in §2.3.1

In §2.3.1 of `rational-twists-final.tex`, the intended value of `corank A` is the
ℤ₂-corank of the 2-power Selmer group of `A/ℚ`. The relative theorem takes
one function on rational elliptic curves and uses it throughout (S1)–(S3).

Mathlib has no Selmer groups of elliptic curves, which is why `corank` is a parameter. The
proposition `CorankDistributionFor corank E` defined below is a hypothesis of Theorem 1.2.3.
It is not proved in this library.
-/

@[expose] public section

namespace Diaconu.Rational

open Filter
open scoped Topology

open Classical in
/-- **Hypothesis (S2) of Theorem 1.2.3, for one curve.** Smith's distribution, specialized to
`E`: for `r = 0` and for `r = 1`, the number of integers `d` with `0 < |d| ≤ H` and
`corank (E^{(d)}) = r`, divided by `2H`, tends to `1/2` as `H → ∞`.

The numerator counts all nonzero signed integers up to the absolute-value bound `H`, including
different representatives of the same square class. The source is Smith, Theorem 1.1. -/
def CorankDistributionFor (corank : RationalEllipticCurve → ℕ) (E : RationalEllipticCurve) :
    Prop :=
  ∀ r : Fin 2, Tendsto (fun H : ℝ ↦
    let D := (Finset.Icc (-⌊H⌋) ⌊H⌋).subtype fun z : ℤ ↦ z ≠ 0
    ((D.filter fun d ↦ corank (integerQuadraticTwist E d) = r.val).card : ℝ) / (2 * H))
    atTop (𝓝 (1 / 2 : ℝ))

end Diaconu.Rational
