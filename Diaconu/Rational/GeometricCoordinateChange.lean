module

public import Diaconu.Rational.UnconditionalDefinitions
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Regular maps between geometric Weierstrass curves

Homogeneous coordinate descriptions compose by polynomial substitution. Multiplying the
substituted coordinates by one coordinate from the first chart restricts the composite chart
to the domain on which both descriptions hold, including for constant maps.
-/

@[expose] public section

namespace Diaconu.Rational

open WeierstrassCurve.Projective MvPolynomial
local notation "K" => AlgebraicClosure ℚ
local notation "Curve" => WeierstrassCurve.Projective K

/-- The homogeneous-chart definition of regularity with independent source and target. -/
def IsRegularGeometricMap (W V : Curve) (f : W.Point → V.Point) : Prop :=
  ∀ P : Fin 3 → K, W.Nonsingular P →
    ∃ (d : ℕ) (H : Fin 3 → MvPolynomial (Fin 3) K),
      (∀ i, (H i).IsHomogeneous d) ∧ (∃ i, eval P (H i) ≠ 0) ∧
      ∀ (Q : Fin 3 → K) (hQ : W.Nonsingular Q), (∃ i, eval Q (H i) ≠ 0) →
        (f (.mk (point := ⟦Q⟧) hQ)).point = ⟦fun i ↦ eval Q (H i)⟧

/-- Local homogeneous descriptions are stable under composition. -/
theorem IsRegularGeometricMap.comp {W V U : Curve} {f : W.Point → V.Point}
    {g : V.Point → U.Point} (hg : IsRegularGeometricMap V U g)
    (hf : IsRegularGeometricMap W V f) : IsRegularGeometricMap W U (g ∘ f) := by
  intro P hP
  obtain ⟨d, H, hh, ⟨k, hk⟩, hF⟩ := hf P hP
  -- H represents f near P. Wherever one H-coordinate is nonzero, its value R(Q)
  -- represents f(Q), so we can use R(P) as the base point for a chart of g.
  let R (Q : Fin 3 → K) := fun i ↦ eval Q (H i)
  have hR (Q : Fin 3 → K) (hQ : W.Nonsingular Q) (h : ∃ i, eval Q (H i) ≠ 0) :
      V.Nonsingular (R Q) := by
    change V.NonsingularLift ⟦R Q⟧
    rw [← hF Q hQ h]
    exact (f (.mk (point := ⟦Q⟧) hQ)).nonsingular
  obtain ⟨e, J, hj, ⟨l, hl⟩, hG⟩ := hg (R P) (hR P hP ⟨k, hk⟩)
  -- A constant chart J can have degree zero. Then J(H) alone could be nonzero
  -- even where all of H vanishes. The common factor Hₖ cuts the domain down
  -- to points where the first chart is valid, and Hₖ(P) is nonzero by choice.
  have ev (Q : Fin 3 → K) (i : Fin 3) :
      eval Q (H k * aeval H (J i)) = eval Q (H k) * eval (R Q) (J i) := by
    rw [map_mul]
    exact congrArg _ (aeval_bind₁ Q H (J i))
  refine ⟨d + d * e, fun i ↦ H k * aeval H (J i), fun i ↦ (hh k).mul ((hj i).aeval H hh), ?_, ?_⟩
  · exact ⟨l, by rw [ev]; exact mul_ne_zero hk hl⟩
  · intro Q hQ h
    obtain ⟨i, hi⟩ := h
    rw [ev] at hi
    obtain ⟨hkQ, hiQ⟩ := mul_ne_zero_iff.mp hi
    have heq : f (.mk (point := ⟦Q⟧) hQ) = .mk (point := ⟦R Q⟧) (hR Q hQ ⟨k, hkQ⟩) :=
      Point.ext (hF Q hQ ⟨k, hkQ⟩)
    rw [Function.comp_apply, heq, hG (R Q) _ ⟨i, hiQ⟩]
    -- Multiplying every coordinate by the same nonzero Hₖ(Q) preserves the
    -- projective point represented by the second chart.
    simp only [ev]
    exact (smul_eq (fun j ↦ eval (R Q) (J j)) hkQ.isUnit).symm

end Diaconu.Rational
