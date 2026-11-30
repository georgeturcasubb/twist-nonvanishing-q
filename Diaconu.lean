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

/-!
# Twist nonvanishing over ℚ

Lean companion to A. Diaconu and ChatGPT, *Simultaneous non-vanishing of central values of
quadratic twists over the rationals*. Building this file compiles the whole library, and
importing it makes the main results available.

Theorems 1.1.5 and 1.1.6 give density one and infinitely many simultaneous
nonvanishing twists. Both use the periodicity of root numbers. Their
single-curve inputs are the Goldfeld densities and the cited Selmer results,
respectively. The congruent-number curve realizes both geometric conditions.

The two main declarations, both in the namespace `Diaconu.Rational`:

* `simultaneousNonvanishingOfGoldfeldOfPeriodicity` is Theorem 1.1.5, relative to the announced
  density theorem (§1.1.4) and the periodicity of root numbers (§2.2.1). It is in
  `Diaconu/Rational/Pair.lean`.
* `simultaneousNonvanishingOfCMOrAbelianTwoDivisionFieldOfSelmerInputs` is Theorem 1.1.6,
  relative to periodicity (§2.2.1) and the Selmer inputs (S1)–(S3) of §2.3.1. It is in
  `Diaconu/Rational/Unconditional.lean`.

The cited inputs are explicit hypotheses of these theorems. The library adds no axiom. The
repository's `README.md` explains how to read the statements and lists the assumptions.
-/
