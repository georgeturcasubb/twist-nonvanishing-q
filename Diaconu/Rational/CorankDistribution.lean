module

public import Diaconu.Rational.IntegerTwist

/-!
# The corank distribution in §2.3.1

In §2.3.1 of `rational-twists.tex`, the intended value of `corank A` is the
ℤ₂-corank of the 2-power Selmer group of `A/ℚ`. The relative theorem takes
one function on rational elliptic curves and uses it throughout (S1)–(S3).
-/

@[expose] public section

namespace Diaconu.Rational

open Filter
open scoped Topology

open Classical in
/-- Smith's distribution (S2), specialized to one curve. The numerator counts
all nonzero signed integers up to the absolute-value bound `H`, including
different representatives of the same square class. -/
def CorankDistributionFor (corank : RationalEllipticCurve → ℕ) (E : RationalEllipticCurve) :
    Prop :=
  ∀ r : Fin 2, Tendsto (fun H : ℝ ↦
    let D := (Finset.Icc (-⌊H⌋) ⌊H⌋).subtype fun z : ℤ ↦ z ≠ 0
    ((D.filter fun d ↦ corank (integerQuadraticTwist E d) = r.val).card : ℝ) / (2 * H))
    atTop (𝓝 (1 / 2 : ℝ))

end Diaconu.Rational
