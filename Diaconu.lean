module

public import Diaconu.Rational.Pair
public import Diaconu.Rational.Unconditional
public import Diaconu.Rational.CMExample
public import Diaconu.Rational.TwoDivisionField
public import Diaconu.Rational.Rank
public import Diaconu.Rational.FunctionalEquation
public import Diaconu.Rational.SquareClass
public import Diaconu.Rational.PositiveDensity
public import Diaconu.Rational.Sieve
public import Diaconu.Rational.SignTest
public import Diaconu.Rational.RankZero
public import Diaconu.Rational.FiniteFamily
public import Diaconu.Rational.PairDensity
public import Diaconu.Rational.DiagonalDensity
public import Diaconu.Rational.HeegnerPoints
public import Diaconu.Rational.Multiquadratic
public import Diaconu.Rational.TilingNumbers
public import Diaconu.Rational.TilingResidueDensity
public import Diaconu.Rational.Toric
public import Diaconu.Rational.ProductArithmetic
public import Diaconu.Rational.SelmerPatterns
public import Diaconu.Rational.TilingSeven

/-!
# Goldfeld's conjecture implies simultaneous non-vanishing

Lean companion to Adrian Diaconu's manuscript over ℚ. Theorem 1.2.2 is
`simultaneousNonvanishingOfRankZeroDensity`. Its conditional input is the
rank-zero density for each curve. Theorem 1.2.3 is
`simultaneousNonvanishingOfCMOrAbelianTwoDivisionFieldOfSelmerInputs`.
The standing results used in each proof are explicit in its statement.

`finiteFamilyNonvanishingAtPlaces` and `prescribedRankDensity` extend the
results to finite families, local square classes and mixed root numbers.
The README describes the applications and their literature inputs.
-/
