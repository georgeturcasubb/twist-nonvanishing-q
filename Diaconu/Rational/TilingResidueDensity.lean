module

public import Diaconu.Rational.SignedDensity
public import Diaconu.Rational.TilingCurve

/-!
# The square-free residue classes in the tiling application

After excluding squares of primes at least five, every residue class modulo
72 has the same density. The other prime squares exclude the classes divisible
by four or nine. Fourteen of the 48 surviving classes lie above the five
tiling residues modulo 24, and three lie above seven. This is the arithmetic
argument at lines 495–497 of Corollary 6.5.2. The counts follow from the
square-free sieve and the Chinese remainder theorem.
-/

public section

namespace Diaconu.Rational

open Finset Filter
open scoped Topology Classical

/-- Decompose the count by the unique residue of each positive integer, keeping the auxiliary sieve condition. -/
private theorem count_residues (P : ℕ → Prop) (R : Finset ℕ) {M : ℕ} (hR : R ⊆ range M) (N : ℕ) :
    positiveCount (fun n ↦ n % M ∈ R ∧ P n) N =
      ∑ a ∈ R, positiveCount (fun n ↦ n ≡ a [MOD M] ∧ P n) N := by
  -- Reduction assigns each counted integer to exactly one chosen residue.
  let A := (Ioc 0 N).filter (fun n ↦ n % M ∈ R ∧ P n)
  have hmap : Set.MapsTo (fun n : ℕ ↦ n % M) (↑A) (↑R) :=
    fun n hn ↦ (mem_filter.mp hn).2.1
  rw [positiveCount_eq]
  refine (card_eq_sum_card_fiberwise hmap).trans (sum_congr rfl ?_)
  intro a ha
  rw [positiveCount_eq]
  congr 1
  ext n
  simp only [A, mem_filter, Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp (hR ha))]
  constructor
  · tauto
  · rintro ⟨hn, heq, hp⟩
    exact ⟨⟨hn, heq ▸ ha, hp⟩, heq⟩

/-- Intersecting a periodic condition with one class of a coprime modulus
divides its density by that modulus, independently of the chosen class. -/
private theorem tendsto_count_crt (P : ℕ → Prop) {M L : ℕ} (hM : 0 < M) (hL : 0 < L)
    (hco : L.Coprime M) (hP : ∀ {i j : ℕ}, i ≡ j [MOD L] → (P i ↔ P j)) (a : ℕ) :
    Tendsto (fun N : ℕ ↦ (positiveCount (fun n ↦ n ≡ a [MOD M] ∧ P n) N : ℝ) / N) atTop
      (𝓝 ((((range L).filter P).card : ℝ) / (L * M))) := by
  -- Resolve the filter P into residue classes of its period L.
  let R := (range L).filter P
  have heq : (fun n ↦ n ≡ a [MOD M] ∧ P n) =
      fun n ↦ n % L ∈ R ∧ n ≡ a [MOD M] := by
    funext n
    apply propext
    simp only [R, mem_filter, mem_range, Nat.mod_lt _ hL, true_and,
      hP (Nat.mod_modEq n L), and_comm]
  -- Each surviving pair of residues determines one progression modulo L·M.
  have hterm (r : ℕ) : (fun n ↦ n ≡ r [MOD L] ∧ n ≡ a [MOD M]) =
      fun n ↦ n ≡ (Nat.chineseRemainder hco r a).val [MOD L*M] := by
    funext n
    exact propext ⟨fun h ↦ Nat.chineseRemainder_modEq_unique hco h.1 h.2, fun h ↦
      ⟨(h.of_dvd (dvd_mul_right _ _)).trans (Nat.chineseRemainder hco r a).property.1,
        (h.of_dvd (dvd_mul_left _ _)).trans (Nat.chineseRemainder hco r a).property.2⟩⟩
  -- Summing these progressions counts one copy of 1/(L·M) for each allowed residue modulo L.
  have hsum := tendsto_finsetSum R fun r _ ↦
    tendsto_positiveCount_modEq (Nat.mul_pos hL hM) (Nat.chineseRemainder hco r a).val
  simp_rw [heq, count_residues _ R (filter_subset _ _), hterm]
  simpa only [Nat.cast_sum, sum_div, R, sum_const, Nat.cast_mul, nsmul_eq_mul, mul_one_div] using hsum

/-- Prime squares coprime to 72 form the common part of the sieve in all 72 classes. -/
private def largePrime (p : ℕ) : Prop := p.Prime ∧ 3 < p

/-- After sieving the squares of primes greater than three, the density of each
class modulo 72 is the same. The CRT gives independence for each least excluded prime. -/
private theorem exists_uniform_sieved_density :
    ∃ c : ℝ, ∀ a : ℕ, Tendsto (fun N : ℕ ↦
      (positiveCount (fun n ↦ n ≡ a [MOD 72] ∧ AvoidsSquares largePrime n) N : ℝ) / N)
        atTop (𝓝 c) := by
  -- For a fixed first deleted prime the relevant square tests use only primes larger than three.
  have hex (p : ℕ) : ∃ t : ℝ, ∀ a : ℕ, Tendsto (fun N : ℕ ↦
      (positiveCount (fun n ↦ n ≡ a [MOD 72] ∧ FirstSquareDivisor largePrime p n) N : ℝ)/N)
        atTop (𝓝 t) := by
    obtain ⟨L,hL,hparts,hperiod⟩ := exists_period_firstSquareDivisor largePrime (fun _ hp ↦ hp.1) p
    -- Any prime dividing 72 is two or three, hence absent from the period of the square tests.
    have hco : L.Coprime 72 := by
      apply Nat.coprime_of_dvd
      intro q hq hqL hq72
      obtain ⟨t,_,ht,rfl⟩ := hparts q hq hqL
      have ht3 := ht.2
      have hdiv : q ∣ 2^3 * 3^2 := by norm_num; exact hq72
      rcases hq.dvd_mul.mp hdiv with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)
        omega
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h)
        omega
    exact ⟨_, fun a ↦ tendsto_count_crt _ (by decide : 0 < 72) hL hco hperiod a⟩
  -- Each modulus-72 residue loses the same summable sequence of densities.
  choose b hb using hex
  exact ⟨1/72 - ∑' p, b p, fun a ↦
    tendsto_positiveCount_sieved _ _ (tendsto_positiveCount_modEq (by decide : 0<72) a) (fun p ↦ hb p a)⟩

/-- Avoiding four and nine captures the prime-square obstructions already visible modulo 72. -/
private def admissible (r : ℕ) : Prop := ¬4 ∣ r ∧ ¬9 ∣ r

/-- Separate the square divisors at two and three from the common sieve at all larger primes. -/
private theorem squarefree_iff_local (n : ℕ) :
    Squarefree n ↔ admissible (n % 72) ∧ AvoidsSquares largePrime n := by
  -- Both 4 and 9 divide 72, so their divisibility tests depend only on the residue.
  have hm := Nat.mod_modEq n 72
  have h4 := hm.dvd_iff (by decide : 4 ∣ 72)
  have h9 := hm.dvd_iff (by decide : 9 ∣ 72)
  rw [Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro h
    exact ⟨⟨fun hd ↦ h 2 Nat.prime_two (h4.mp hd), fun hd ↦ h 3 Nat.prime_three (h9.mp hd)⟩,
      fun p hp hd ↦ h p hp.1 (by simpa only [sq] using hd)⟩
  · rintro ⟨ha,h⟩ p hp
    -- Every other prime is at least five and is covered by the remaining sieve.
    by_cases hbig : 3 < p
    · simpa only [sq] using h p ⟨hp,hbig⟩
    have hp2 := hp.two_le
    rcases (show p = 2 ∨ p = 3 by omega) with rfl | rfl
    · exact fun hd ↦ ha.1 (h4.mpr hd)
    · exact fun hd ↦ ha.2 (h9.mpr hd)

/-- The 48 classes modulo 72 compatible with squarefreeness at two and three. -/
private def admissibleResidues : Finset ℕ :=
  (range 72).filter (fun r ↦ ¬4 ∣ r ∧ ¬9 ∣ r)

/-- The density of any union of residue classes modulo 24 among positive
square-free parameters, computed by counting its admissible lifts modulo 72. -/
private theorem tendsto_tilingClasses_density (classes : Finset ℕ) :
    Tendsto (fun X : ℝ ↦ (((positiveParametersUpTo X).filter
      (fun d ↦ d.val.natAbs % 24 ∈ classes)).card : ℝ) / (positiveParametersUpTo X).card)
      atTop (𝓝 (((admissibleResidues.filter (fun r ↦ r % 24 ∈ classes)).card : ℝ) / 48)) := by
  let selected := fun n : ℕ ↦ n % 24 ∈ classes
  let selectedResidues := admissibleResidues.filter selected
  -- Sum the common large-prime sieve density over a chosen set of residues.
  obtain ⟨c,hc⟩ := exists_uniform_sieved_density
  have hlim (R : Finset ℕ) (hR : R ⊆ range 72) :
      Tendsto (fun N : ℕ ↦ (positiveCount
        (fun n ↦ n % 72 ∈ R ∧ AvoidsSquares largePrime n) N : ℝ) / N) atTop (𝓝 (R.card*c)) := by
    simp_rw [count_residues _ R hR]
    simpa only [Nat.cast_sum, sum_div, sum_const, nsmul_eq_mul] using tendsto_finsetSum R (fun a _ ↦ hc a)
  have hA (n : ℕ) : n % 72 ∈ admissibleResidues ↔ admissible (n%72) := by
    simp [admissibleResidues,admissible,Nat.mod_lt n (by decide : 0<72)]
  have hS (n : ℕ) : n % 72 ∈ selectedResidues ↔ admissible (n%72) ∧ selected n := by
    simp only [selectedResidues,mem_filter,hA,selected,Nat.mod_mod_of_dvd _ (by decide : 24 ∣ 72)]
  -- The denominator uses all 48 classes avoiding 4 and 9; the numerator uses the selected lifts.
  have h48 : admissibleResidues.card = 48 := by decide
  have ha := hlim admissibleResidues (filter_subset _ _)
  have ht := hlim selectedResidues ((filter_subset _ _).trans (filter_subset _ _))
  simp_rw [hA, ← squarefree_iff_local, h48] at ha
  have hsel (n : ℕ) : n % 72 ∈ selectedResidues ∧ AvoidsSquares largePrime n ↔
      selected n ∧ Squarefree n := by rw [hS,squarefree_iff_local]; tauto
  simp_rw [hsel] at ht
  -- Identify those two natural counts with the positive square-free twist cutoffs.
  have key (X : ℝ) : (positiveParametersUpTo X).card = positiveCount Squarefree ⌊X⌋₊ := by
    simpa only [positiveParametersUpTo, true_and, and_true] using positive_twists_count (fun _ ↦ True) X
  have htkey (X : ℝ) : ((positiveParametersUpTo X).filter (fun d ↦ d.val.natAbs % 24 ∈ classes)).card =
      positiveCount (fun n ↦ selected n ∧ Squarefree n) ⌊X⌋₊ := by
    rw [← positive_twists_count selected X]
    congr 1
    ext d
    simp [positiveParametersUpTo,selected,and_assoc]
  -- The modulus-one progression gives a positive lower bound for the denominator density.
  have hcpos : (0 : ℝ) < 48*c := by
    apply lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8)
    apply ge_of_tendsto ha
    filter_upwards [tendsto_natCast_atTop_atTop.eventually eventually_positive_twists_lower,
      eventually_gt_atTop (0 : ℕ)] with N hN hpos
    rw [le_div_iff₀ (by exact_mod_cast hpos)]
    change (1 / 8 : ℝ) * N ≤ ((positiveParametersUpTo N).card : ℝ) at hN
    simpa only [key, Nat.floor_natCast] using hN
  -- Divide the limits and cancel the common density of one admissible lift.
  have hratio := (ht.div ha (by exact_mod_cast hcpos.ne')).comp (tendsto_nat_floor_atTop (α := ℝ))
  have hcne : c ≠ 0 := by intro h; rw [h,mul_zero] at hcpos; exact lt_irrefl _ hcpos
  have hr : (selectedResidues.card : ℝ)*c/(48*c) = selectedResidues.card/48 := by field_simp
  simp only [Nat.cast_ofNat,hr] at hratio
  apply hratio.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  rw [htkey,key]
  apply div_div_div_cancel_right₀
  exact_mod_cast Nat.ne_of_gt ((Nat.one_le_floor_iff _).mpr hX)

/-- Of the positive square-free numbers, the proportion in the five residue
classes modulo 24 tends to 7/24. -/
theorem tendsto_tilingResidue_density :
    Tendsto (fun X : ℝ ↦ (((positiveParametersUpTo X).filter tilingResidue).card : ℝ) /
      (positiveParametersUpTo X).card) atTop (𝓝 (7/24 : ℝ)) := by
  let classes : Finset ℕ := {1,2,3,7,14}
  -- Four classes have three lifts each. The class 3 mod 24 loses the lift 27, leaving two.
  have h14 : (admissibleResidues.filter (fun r ↦ r % 24 ∈ classes)).card = 14 := by decide
  have h := tendsto_tilingClasses_density classes
  rw [h14] at h
  have hr : ((14 : ℕ) : ℝ) / 48 = 7 / 24 := by norm_num
  rw [hr] at h
  apply h.congr (fun X ↦ ?_)
  congr 3
  ext d
  simp [tilingResidue, classes]

/-- The positive square-free parameters congruent to seven modulo 24 have
three admissible lifts modulo 72, hence density 1/16. -/
theorem tendsto_tilingSeven_density :
    Tendsto (fun X : ℝ ↦ (((positiveParametersUpTo X).filter
      (fun d ↦ d.val.natAbs % 24 = 7)).card : ℝ) / (positiveParametersUpTo X).card)
      atTop (𝓝 (1/16 : ℝ)) := by
  -- The representatives 7, 31 and 55 all survive the square tests at two and three.
  have h3 : (admissibleResidues.filter (fun r ↦ r % 24 ∈ ({7} : Finset ℕ))).card = 3 := by decide
  have h := tendsto_tilingClasses_density {7}
  rw [h3] at h
  simpa only [Nat.cast_ofNat, mem_singleton, show (3/48 : ℝ) = 1/16 by norm_num] using h

end Diaconu.Rational
