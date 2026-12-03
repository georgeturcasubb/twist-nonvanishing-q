module

public import Diaconu.Rational.Progression
import Diaconu.Rational.FunctionalEquation
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# A finite test for a common positive twist

Section 1.2.6 of the rational-twists manuscript uses the periodicity of the two
root numbers separately on positive and negative square-free integers. The
finite set below supplies a square-free representative of each attainable class
for each sign. Testing the signs on these representatives requires the local
root-number calculation for the two curves.
-/

public section

namespace Diaconu.Rational

/-- Every residue class `r mod P` with `gcd(r, P)` square-free contains a positive square-free
integer. -/
private theorem exists_squarefree_modEq (r P : ℕ) (hP : 0 < P) (hs : Squarefree (r.gcd P)) :
    ∃ n : ℕ, 0 < n ∧ Squarefree n ∧ n ≡ r [MOD P] := by
  -- With g = gcd(r,P), the reduced class r/g is a unit modulo P/g. Dirichlet's
  -- theorem supplies a prime in it larger than g, so multiplying by g preserves
  -- square-freeness and returns to the prescribed class modulo P.
  let g := r.gcd P
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hP
  have hdiv : g ∣ P := Nat.gcd_dvd_right _ _
  have hq : 0 < P / g := Nat.div_pos (Nat.le_of_dvd hP hdiv) hg
  obtain ⟨p, hpgt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq g hq.ne'
    (Nat.coprime_div_gcd_div_gcd hg)
  have hcop : p.Coprime g :=
    hp.coprime_iff_not_dvd.mpr (fun h ↦ hpgt.not_ge (Nat.le_of_dvd hg h))
  refine ⟨g * p, Nat.mul_pos hg hp.pos, (Nat.squarefree_mul hcop.symm).mpr ⟨hs, hp.squarefree⟩, ?_⟩
  have hrdiv : g * (r / r.gcd P) = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r P)
  simpa only [Nat.mul_div_cancel' hdiv, hrdiv] using hmod.mul_left' g

/-- The least positive square-free integer in an attainable residue class.
Search the progression `r % P, r % P + P, …`; the existence lemma guarantees termination. -/
private def representative (r P : ℕ) (hP : 0 < P) (hs : Squarefree (r.gcd P)) :
    {n : ℕ // 0 < n ∧ Squarefree n ∧ n ≡ r [MOD P]} := by
  have existsIndex : ∃ k : ℕ, 0 < r % P + P * k ∧ Squarefree (r % P + P * k) := by
    obtain ⟨n, hn, hsq, hmod⟩ := exists_squarefree_modEq r P hP hs
    have heq : r % P + P * (n / P) = n := by
      rw [← (show n % P = r % P from hmod), Nat.mod_add_div]
    refine ⟨n / P, ?_⟩
    rw [heq]
    exact ⟨hn, hsq⟩
  let k := Nat.find existsIndex
  have hk := Nat.find_spec existsIndex
  refine ⟨r % P + P * k, hk.1, hk.2, ?_⟩
  change (r % P + P * k) % P = r % P
  simp

/-- A square-free natural number `n`, as a positive twist parameter. -/
private def positiveParameter (n : ℕ) (hs : Squarefree n) : TwistParameter :=
  ⟨n, Int.natCast_ne_zero.mpr hs.ne_zero, Int.squarefree_natAbs.mp hs⟩

/-- The negative `-n` of a square-free natural number `n`, as a twist parameter. -/
private def negativeParameter (n : ℕ) (hs : Squarefree n) : TwistParameter :=
  ⟨-(n : ℤ), neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hs.ne_zero),
    Int.squarefree_natAbs.mp (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hs)⟩

/-- For each residue `r < P` with square-free `gcd(r,P)`, take the least positive
square-free integer congruent to `r` and also its negative. This is a computable
set of signed square-free parameters for every positive modulus. -/
def signedTwistRepresentatives (P : ℕ) (hP : 0 < P) : Finset TwistParameter :=
  (Finset.range P).biUnion fun r ↦
    if hs : Squarefree (r.gcd P) then
      let n := representative r P hP hs
      {positiveParameter n.val n.property.2.1, negativeParameter n.val n.property.2.1}
    else ∅

/-- Every twist is represented with the same sign and the same residue modulo `P`. -/
theorem exists_mem_signedTwistRepresentatives (P : ℕ) (hP : 0 < P) (d : TwistParameter) :
    ∃ e ∈ signedTwistRepresentatives P hP,
      d.val.sign = e.val.sign ∧ d.val ≡ e.val [ZMOD (P : ℤ)] := by
  let r := d.val.natAbs % P
  have hr : r ≡ d.val.natAbs [MOD P] := Nat.mod_modEq _ _
  -- A square dividing both the residue and P would divide the original |d|.
  have hs : Squarefree (r.gcd P) := by
    rw [hr.gcd_eq]
    exact (Int.squarefree_natAbs.mpr d.property.2).squarefree_of_dvd (Nat.gcd_dvd_left _ _)
  let n := representative r P hP hs
  have hcong : (d.val.natAbs : ℤ) ≡ (n.val : ℤ) [ZMOD (P : ℤ)] :=
    Int.natCast_modEq_iff.mpr (hr.symm.trans n.property.2.2.symm)
  have hn : (0 : ℤ) < n.val := Int.natCast_pos.mpr n.property.1
  have hmem {e : TwistParameter}
      (he : e ∈ ({positiveParameter n.val n.property.2.1, negativeParameter n.val n.property.2.1} :
        Finset TwistParameter)) : e ∈ signedTwistRepresentatives P hP := by
    unfold signedTwistRepresentatives
    apply Finset.mem_biUnion.mpr
    exact ⟨r, Finset.mem_range.mpr (Nat.mod_lt _ hP), by simpa only [dite_eq_left hs] using he⟩
  rcases lt_or_gt_of_ne d.property.1 with hd | hd
  · refine ⟨negativeParameter n.val n.property.2.1, hmem (by simp), ?_, ?_⟩
    · exact (Int.sign_eq_neg_one_of_neg hd).trans (Int.sign_eq_neg_one_of_neg (neg_neg_of_pos hn)).symm
    · change d.val ≡ -(n.val : ℤ) [ZMOD (P : ℤ)]
      simpa only [Int.natCast_natAbs, abs_of_neg hd, neg_neg] using hcong.neg
  · refine ⟨positiveParameter n.val n.property.2.1, hmem (by simp), ?_, ?_⟩
    · exact (Int.sign_eq_one_of_pos hd).trans (Int.sign_eq_one_of_pos hn).symm
    · change d.val ≡ (n.val : ℤ) [ZMOD (P : ℤ)]
      simpa only [Int.natCast_natAbs, abs_of_pos hd] using hcong

/-- Section 1.2.6. Given a period for each curve, a common positive twist exists
exactly when one of the finitely many signed representatives passes both sign tests. -/
theorem exists_bothRootNumbersPositive_iff_mem_representatives
    {E₁ E₂ : RationalEllipticCurve} {P₁ P₂ : ℕ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (h₁ : IsRootNumberPeriod E₁ P₁) (h₂ : IsRootNumberPeriod E₂ P₂) :
    (∃ d : TwistParameter, BothRootNumbersPositive E₁ E₂ d) ↔
      ∃ e ∈ signedTwistRepresentatives (P₁.lcm P₂) (Nat.lcm_pos hP₁ hP₂),
        BothRootNumbersPositive E₁ E₂ e := by
  constructor
  · rintro ⟨d, hd₁, hd₂⟩
    obtain ⟨e, he, hs, hmod⟩ := exists_mem_signedTwistRepresentatives _ (Nat.lcm_pos hP₁ hP₂) d
    refine ⟨e, he, (h₁ d e hs (hmod.of_dvd ?_)).mp hd₁, (h₂ d e hs (hmod.of_dvd ?_)).mp hd₂⟩
    · exact_mod_cast Nat.dvd_lcm_left P₁ P₂
    · exact_mod_cast Nat.dvd_lcm_right P₁ P₂
  · exact fun ⟨e, _, he⟩ ↦ ⟨e, he⟩

/-- Finite sign test once the positive periods and Boolean sign evaluators are supplied. -/
def commonPositiveTwistTest (P₁ P₂ : ℕ) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (plus₁ plus₂ : TwistParameter → Bool) : Bool :=
  let reps := signedTwistRepresentatives (P₁.lcm P₂) (Nat.lcm_pos hP₁ hP₂)
  decide (reps.filter fun d ↦ plus₁ d = true ∧ plus₂ d = true).Nonempty

/-- If the supplied evaluators compute the actual signs on the finite test set,
the test decides the common-twist hypothesis of both main theorems. -/
theorem commonPositiveTwistTest_eq_true_iff
    {E₁ E₂ : RationalEllipticCurve} {P₁ P₂ : ℕ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (h₁ : IsRootNumberPeriod E₁ P₁) (h₂ : IsRootNumberPeriod E₂ P₂)
    (plus₁ plus₂ : TwistParameter → Bool)
    (hplus₁ : ∀ d ∈ signedTwistRepresentatives (P₁.lcm P₂) (Nat.lcm_pos hP₁ hP₂),
      plus₁ d = true ↔ HasPositiveRootNumber (quadraticTwist E₁ d))
    (hplus₂ : ∀ d ∈ signedTwistRepresentatives (P₁.lcm P₂) (Nat.lcm_pos hP₁ hP₂),
      plus₂ d = true ↔ HasPositiveRootNumber (quadraticTwist E₂ d)) :
    commonPositiveTwistTest P₁ P₂ hP₁ hP₂ plus₁ plus₂ = true ↔
      ∃ d : TwistParameter, BothRootNumbersPositive E₁ E₂ d := by
  rw [exists_bothRootNumbersPositive_iff_mem_representatives hP₁ hP₂ h₁ h₂]
  simp only [commonPositiveTwistTest, decide_eq_true_eq, Finset.filter_nonempty_iff]
  constructor
  · rintro ⟨d, hd, hpos₁, hpos₂⟩
    exact ⟨d, hd, (hplus₁ d hd).mp hpos₁, (hplus₂ d hd).mp hpos₂⟩
  · rintro ⟨d, hd, hpos₁, hpos₂⟩
    exact ⟨d, hd, (hplus₁ d hd).mpr hpos₁, (hplus₂ d hd).mpr hpos₂⟩

/-- Section 1.2.6. For any twist parameter `d` where the two arithmetic signs
have product −1, the product of the two continued central values is zero.
If the signs are opposite at every twist, the product vanishes identically.
The functions and functional equations here are the modularity input of §2.1.2. -/
theorem centralProduct_eq_zero_of_opposite_signs
    {E : Fin 2 → RationalEllipticCurve} {d : TwistParameter}
    {N : Fin 2 → ℕ} (hN : ∀ i, 0 < N i) {L Λ : Fin 2 → ℂ → ℂ}
    (hL : ∀ i, IsHasseWeilLFunction (quadraticTwist (E i) d) (L i))
    (hΛ : ∀ i, Differentiable ℂ (Λ i))
    (hformula : ∀ i (s : ℂ), 2 < s.re →
      Λ i s = (N i : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L i s)
    {ε : Fin 2 → ℂ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hFE : ∀ i (s : ℂ), Λ i (2 - s) = ε i * Λ i s)
    (hopposite : ε 0 * ε 1 = -1) :
    L 0 1 * L 1 1 = 0 := by
  have vanishes (i : Fin 2) (hi : ε i = -1) : L i 1 = 0 :=
    centralValue_eq_zero_of_negative_sign (hN i) (hL i) (hΛ i) (hformula i)
      (fun s ↦ by simpa only [hi, neg_one_mul] using hFE i s)
  rcases hε 0 with hplus | hminus
  · exact mul_eq_zero_of_right _ (vanishes 1 (by simpa only [hplus, one_mul] using hopposite))
  · exact mul_eq_zero_of_left (vanishes 0 hminus) _

end Diaconu.Rational
