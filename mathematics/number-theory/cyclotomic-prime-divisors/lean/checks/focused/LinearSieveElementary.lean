module

public import checks.focused.LinearSieveBarrier
public import checks.focused.GoldfeldSelbergBound
public import PaperLib.NumberTheory.Sieve.BetaSieveLemma
public import PaperLib.NumberTheory.EulerProduct.MertensProduct
import Mathlib.Tactic

/-!
# Elementary Linear-Sieve Upper and Lower Bounds for Odd-Prime Sifting

Establishes the Rosser--Iwaniec linear-sieve ($\kappa = 1$, $\beta = 2$) upper and lower bounds
for the odd-prime sifting density $g(d) = 1 / \varphi(d)$ on `oddProd b = Goldfeld.siftProd 2 b`,
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace MersennePrimes.LinearSieve

open Real Finset Filter MersennePrimes.Goldfeld
open scoped Classical Topology

/-! ### 1. Odd-Prime Sifting Product, Twin-Prime Constant, and Quantitative Mertens -/

/-- Product of all odd primes `3 ≤ p ≤ b`. -/
@[expose] def oddProd (b : ℕ) : ℕ := siftProd 2 b

/-- Odd-prime sifting density $V_{\mathrm{odd}}(b) = \prod_{3 \le p \le b} (1 - 1 / (p - 1))$. -/
@[expose] def oddDensity (b : ℕ) : ℝ := siftDensity 2 b

@[expose] def twinLogTerm (p : ℕ) : ℝ :=
  if p.Prime ∧ 3 ≤ p then Real.log (1 - 1 / ((p : ℝ) - 1) ^ 2) else 0

/-- The Hardy--Littlewood twin-prime constant $C_2 = \prod_{p \ge 3} (1 - 1 / (p - 1)^2)$. -/
@[expose] def twinPrimeConst : ℝ := Real.exp (∑' p : ℕ, twinLogTerm p)

/-- Asymptotic Mertens constant $c_{\mathrm{odd}} = 2 C_2 e^{-\gamma}$ for `oddDensity`. -/
@[expose] def cOdd : ℝ := 2 * twinPrimeConst * Real.exp (-Real.eulerMascheroniConstant)

theorem oddProd_squarefree (b : ℕ) : Squarefree (oddProd b) := siftProd_squarefree 2 b
theorem oddProd_pos (b : ℕ) : 0 < oddProd b := siftProd_pos 2 b
theorem oddDensity_pos (b : ℕ) : 0 < oddDensity b := siftDensity_pos dvd_rfl
theorem twinPrimeConst_pos : 0 < twinPrimeConst := Real.exp_pos _
theorem cOdd_pos : 0 < cOdd :=
  mul_pos (mul_pos two_pos twinPrimeConst_pos) (Real.exp_pos _)

theorem mem_primeFactors_oddProd {b p : ℕ} :
    p ∈ (oddProd b).primeFactors ↔ p.Prime ∧ 3 ≤ p ∧ p ≤ b := by
  rw [oddProd, mem_primeFactors_siftProd]
  constructor
  · rintro ⟨hp, hpb, hp2⟩
    have h2 : p ≠ 2 := fun h ↦ hp2 (h ▸ dvd_rfl)
    have := hp.two_le
    exact ⟨hp, by omega, hpb⟩
  · rintro ⟨hp, hp3, hpb⟩
    refine ⟨hp, hpb, fun h2 ↦ ?_⟩
    have := Nat.le_of_dvd (by decide) h2
    omega

theorem oddProd_primeFactors_filter_lt {b p : ℕ} (hp : p ≤ b) :
    (oddProd b).primeFactors.filter (· < p) = (oddProd (p - 1)).primeFactors := by
  ext q
  simp only [Finset.mem_filter, mem_primeFactors_oddProd]
  constructor
  · rintro ⟨⟨hqP, hq3, _⟩, hqp⟩; exact ⟨hqP, hq3, by omega⟩
  · rintro ⟨hqP, hq3, hqp⟩; exact ⟨⟨hqP, hq3, by omega⟩, by omega⟩

theorem oddDensity_eq_prod_totient (b : ℕ) :
    oddDensity b = ∏ p ∈ (oddProd b).primeFactors, (1 - 1 / (p.totient : ℝ)) := by
  unfold oddDensity siftDensity oddProd
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpP := Nat.prime_of_mem_primeFactors hp
  rw [Nat.totient_prime hpP, Nat.cast_sub hpP.one_le, Nat.cast_one]

theorem oddDensity_antitone {a b : ℕ} (hab : a ≤ b) : oddDensity b ≤ oddDensity a := by
  rw [oddDensity_eq_prod_totient a, oddDensity_eq_prod_totient b]
  have hsub : (oddProd a).primeFactors ⊆ (oddProd b).primeFactors := fun p hp ↦ by
    rcases mem_primeFactors_oddProd.mp hp with ⟨hpP, hp3, hpa⟩
    exact mem_primeFactors_oddProd.mpr ⟨hpP, hp3, hpa.trans hab⟩
  rw [← Finset.prod_sdiff hsub]
  refine mul_le_of_le_one_left (Finset.prod_nonneg fun p hp ↦ ?_)
    (Finset.prod_le_one₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_))
  · have hpP := Nat.prime_of_mem_primeFactors hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_primeFactors_oddProd.mp hp).2.1
    rw [Nat.totient_prime hpP, Nat.cast_sub hpP.one_le, Nat.cast_one, sub_nonneg,
      div_le_one (by linarith)]
    linarith
  · have hp' := (Finset.mem_sdiff.mp hp).1
    have hpP := Nat.prime_of_mem_primeFactors hp'
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_primeFactors_oddProd.mp hp').2.1
    rw [Nat.totient_prime hpP, Nat.cast_sub hpP.one_le, Nat.cast_one, sub_nonneg,
      div_le_one (by linarith)]
    linarith
  · have hp' := (Finset.mem_sdiff.mp hp).1
    have hpP := Nat.prime_of_mem_primeFactors hp'
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_primeFactors_oddProd.mp hp').2.1
    rw [Nat.totient_prime hpP, Nat.cast_sub hpP.one_le, Nat.cast_one]
    have : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    linarith

/-- Exact Euler-product telescoping of `oddDensity` over primes in `(a, b]`. -/
theorem oddDensity_telescope {a b : ℕ} (hab : a ≤ b) :
    (∑ p ∈ (oddProd b).primeFactors.filter (fun p ↦ a < p),
        (1 / (p.totient : ℝ)) * oddDensity (p - 1)) =
      oddDensity a - oddDensity b := by
  let S := (oddProd b).primeFactors.filter (fun p ↦ a < p)
  let Slt := (oddProd a).primeFactors
  have hpart : (oddProd b).primeFactors = Slt ∪ S := by
    ext q; simp only [Finset.mem_union, S, Slt, Finset.mem_filter, mem_primeFactors_oddProd]
    constructor
    · rintro ⟨hqP, hq3, hqb⟩
      rcases le_or_gt q a with hqa | hqa
      · exact Or.inl ⟨hqP, hq3, hqa⟩
      · exact Or.inr ⟨⟨hqP, hq3, hqb⟩, hqa⟩
    · rintro (⟨hqP, hq3, hqa⟩ | ⟨⟨hqP, hq3, hqb⟩, _⟩)
      · exact ⟨hqP, hq3, hqa.trans hab⟩
      · exact ⟨hqP, hq3, hqb⟩
  have hdisj : Disjoint Slt S := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    have hqa := (mem_primeFactors_oddProd.mp h1).2.2
    have haq := (Finset.mem_filter.mp h2).2
    omega
  have hsplit_p : ∀ p ∈ S, (oddProd (p - 1)).primeFactors = Slt ∪ S.filter (· < p) := fun p hp ↦ by
    have hpb := (mem_primeFactors_oddProd.mp (Finset.mem_filter.mp hp).1).2.2
    have hap := (Finset.mem_filter.mp hp).2
    rw [← oddProd_primeFactors_filter_lt hpb]
    ext q; simp only [Finset.mem_filter, Finset.mem_union, S, Slt, mem_primeFactors_oddProd]
    constructor
    · rintro ⟨⟨hqP, hq3, hqb⟩, hqp⟩
      rcases le_or_gt q a with hqa | hqa
      · exact Or.inl ⟨hqP, hq3, hqa⟩
      · exact Or.inr ⟨⟨⟨hqP, hq3, hqb⟩, hqa⟩, hqp⟩
    · rintro (⟨hqP, hq3, hqa⟩ | ⟨⟨⟨hqP, hq3, hqb⟩, _⟩, hqp⟩)
      · exact ⟨⟨hqP, hq3, hqa.trans hab⟩, by omega⟩
      · exact ⟨⟨hqP, hq3, hqb⟩, hqp⟩
  have hrew : ∀ p ∈ S, (1 / (p.totient : ℝ)) * oddDensity (p - 1) =
      oddDensity a * ((1 / (p.totient : ℝ)) * ∏ q ∈ S.filter (· < p), (1 - 1 / (q.totient : ℝ))) :=
    fun p hp ↦ by
      rw [oddDensity_eq_prod_totient (p - 1), hsplit_p p hp,
        Finset.prod_union (hdisj.mono_right (Finset.filter_subset _ _)),
        ← oddDensity_eq_prod_totient a]
      ring
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum,
    Finset.sum_mul_prod_lt_eq_one_sub_prod S (fun q ↦ 1 / (q.totient : ℝ)),
    oddDensity_eq_prod_totient b, hpart, Finset.prod_union hdisj, ← oddDensity_eq_prod_totient a]
  ring

private lemma neg_twinLogTerm_bounds {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    0 ≤ -twinLogTerm p ∧ -twinLogTerm p ≤ 2 / ((p : ℝ) - 1) ^ 2 := by
  unfold twinLogTerm
  rw [ite_eq_left ⟨hp, hp3⟩]
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hsq_pos : 0 < ((p : ℝ) - 1) ^ 2 := by nlinarith
  set u := (1 : ℝ) / ((p : ℝ) - 1) ^ 2
  have hu0 : 0 ≤ u := div_nonneg zero_le_one hsq_pos.le
  have hu_le : u ≤ 1 / 4 := by
    dsimp only [u]; rw [div_le_div_iff₀ hsq_pos (by norm_num)]; nlinarith
  have hu1 : u < 1 := by linarith
  constructor
  · have hle : 1 - u ≤ 1 := by linarith
    have hlog := Real.log_nonpos (by linarith) hle
    linarith
  · have h := EulerProduct.neg_log_one_sub_sub_le hu1
    have h2 : u ^ 2 / (1 - u) ≤ u := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2u : 2 * u = 2 / ((p : ℝ) - 1) ^ 2 := by dsimp only [u]; ring
    linarith

private lemma summable_neg_twinLogTerm : Summable (fun p : ℕ ↦ -twinLogTerm p) := by
  have hdom : Summable (fun p : ℕ ↦ (2 : ℝ) * (1 / ((p - 1 : ℕ) : ℝ) ^ 2)) := by
    have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have h2 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n - 1 : ℕ) : ℝ) ^ 2) := by
      rw [← summable_nat_add_iff 1]
      simp only [Nat.add_sub_cancel]
      exact h1
    exact h2.mul_left 2
  refine hdom.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
  · by_cases h : p.Prime ∧ 3 ≤ p
    · exact (neg_twinLogTerm_bounds h.1 h.2).1
    · unfold twinLogTerm; rw [ite_eq_right h]; norm_num
  · by_cases h : p.Prime ∧ 3 ≤ p
    · have hb := (neg_twinLogTerm_bounds h.1 h.2).2
      have hcast : (((p - 1 : ℕ) : ℝ)) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast, show (2 : ℝ) * (1 / ((p : ℝ) - 1) ^ 2) = 2 / ((p : ℝ) - 1) ^ 2 by ring]
      exact hb
    · unfold twinLogTerm; rw [ite_eq_right h, neg_zero]; positivity

private lemma summable_twinLogTerm : Summable twinLogTerm := by
  simpa using summable_neg_twinLogTerm.neg

private lemma prod_twin_eq_exp_sum (b : ℕ) :
    (∏ p ∈ (oddProd b).primeFactors, (1 - 1 / ((p : ℝ) - 1) ^ 2)) =
      Real.exp (∑ p ∈ Finset.range (b + 1), twinLogTerm p) := by
  have hsub : (oddProd b).primeFactors ⊆ Finset.range (b + 1) := fun p hp ↦
    Finset.mem_range.mpr (by have := (mem_primeFactors_oddProd.mp hp).2.2; omega)
  have hsum : (∑ p ∈ Finset.range (b + 1), twinLogTerm p) =
      ∑ p ∈ (oddProd b).primeFactors, Real.log (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rcases mem_primeFactors_oddProd.mp hp with ⟨hpP, hp3, _⟩
      unfold twinLogTerm; exact ite_eq_left ⟨hpP, hp3⟩
    · intro p hp hnot
      unfold twinLogTerm
      refine ite_eq_right fun ⟨hpP, hp3⟩ ↦ hnot (mem_primeFactors_oddProd.mpr ⟨hpP, hp3, ?_⟩)
      have := Finset.mem_range.mp hp; omega
  rw [hsum, Real.exp_sum]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_primeFactors_oddProd.mp hp).2.1
  have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
    have : 1 / ((p : ℝ) - 1) ^ 2 < 1 := by
      rw [div_lt_one (by nlinarith)]; nlinarith
    linarith
  exact (Real.exp_log hpos).symm

private lemma tail_neg_twinLogTerm_finset_le {b : ℕ} (hb : 2 ≤ b) (s : Finset ℕ) :
    (∑ k ∈ s, -twinLogTerm (k + (b + 1))) ≤ 2 / ((b : ℝ) - 1) := by
  have hnn : ∀ k : ℕ, 0 ≤ -twinLogTerm (k + (b + 1)) := fun k ↦ by
    by_cases h : (k + (b + 1)).Prime ∧ 3 ≤ k + (b + 1)
    · exact (neg_twinLogTerm_bounds h.1 h.2).1
    · unfold twinLogTerm; rw [ite_eq_right h]; norm_num
  let N := s.sup id + 1
  have hsub : s ⊆ Finset.range N := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have htele : ∀ n : ℕ,
      (∑ k ∈ Finset.range n,
          (2 : ℝ) * (1 / ((b - 1 + k : ℕ) : ℝ) - 1 / ((b + k : ℕ) : ℝ))) =
        2 * (1 / ((b - 1 : ℕ) : ℝ) - 1 / ((b - 1 + n : ℕ) : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : b - 1 + (n + 1) = b + n := by omega
      rw [h1]; ring
  have hstep_le : ∀ k : ℕ,
      -twinLogTerm (k + (b + 1)) ≤
        (2 : ℝ) * (1 / ((b - 1 + k : ℕ) : ℝ) - 1 / ((b + k : ℕ) : ℝ)) := fun k ↦ by
    have hpos1 : (0 : ℝ) < ((b - 1 + k : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - 1 + k by omega)
    have hpos2 : (0 : ℝ) < ((b + k : ℕ) : ℝ) := by exact_mod_cast (show 0 < b + k by omega)
    have hadd1 : ((b - 1 + k : ℕ) : ℝ) + 1 = ((b + k : ℕ) : ℝ) := by
      exact_mod_cast (show b - 1 + k + 1 = b + k by omega)
    by_cases h : (k + (b + 1)).Prime ∧ 3 ≤ k + (b + 1)
    · refine (neg_twinLogTerm_bounds h.1 h.2).2.trans ?_
      have hcast : ((k + (b + 1) : ℕ) : ℝ) - 1 = ((b + k : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      have hdiff : 1 / ((b - 1 + k : ℕ) : ℝ) - 1 / ((b + k : ℕ) : ℝ) =
          1 / (((b - 1 + k : ℕ) : ℝ) * ((b + k : ℕ) : ℝ)) := by
        field_simp [hpos1.ne', hpos2.ne']; linarith
      rw [hdiff]
      have hsq : ((b - 1 + k : ℕ) : ℝ) * ((b + k : ℕ) : ℝ) ≤ ((b + k : ℕ) : ℝ) ^ 2 := by nlinarith
      have hinv := one_div_le_one_div_of_le (mul_pos hpos1 hpos2) hsq
      have h2eq : (2 : ℝ) * (1 / (((b - 1 + k : ℕ) : ℝ) * ((b + k : ℕ) : ℝ))) =
          2 / (((b - 1 + k : ℕ) : ℝ) * ((b + k : ℕ) : ℝ)) := by ring
      have h2eq' : (2 : ℝ) * (1 / ((b + k : ℕ) : ℝ) ^ 2) = 2 / ((b + k : ℕ) : ℝ) ^ 2 := by ring
      linarith
    · unfold twinLogTerm; rw [ite_eq_right h, neg_zero]
      have hinv : (1 : ℝ) / ((b + k : ℕ) : ℝ) ≤ 1 / ((b - 1 + k : ℕ) : ℝ) :=
        one_div_le_one_div_of_le hpos1 (by linarith)
      linarith
  calc (∑ k ∈ s, -twinLogTerm (k + (b + 1)))
      ≤ ∑ k ∈ Finset.range N, -twinLogTerm (k + (b + 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hnn _
    _ ≤ ∑ k ∈ Finset.range N,
          (2 : ℝ) * (1 / ((b - 1 + k : ℕ) : ℝ) - 1 / ((b + k : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ hstep_le k
    _ = 2 * (1 / ((b - 1 : ℕ) : ℝ) - 1 / ((b - 1 + N : ℕ) : ℝ)) := htele N
    _ ≤ 2 / ((b : ℝ) - 1) := by
        have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast]
        have hposN : (0 : ℝ) < ((b - 1 + N : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - 1 + N by omega)
        have : (0 : ℝ) ≤ 1 / ((b - 1 + N : ℕ) : ℝ) := by positivity
        linarith [show (2 : ℝ) * (1 / ((b : ℝ) - 1) - 1 / ((b - 1 + N : ℕ) : ℝ)) =
            2 / ((b : ℝ) - 1) - 2 * (1 / ((b - 1 + N : ℕ) : ℝ)) by ring]

private lemma tail_neg_twinLogTerm_le {b : ℕ} (hb : 2 ≤ b) :
    0 ≤ (∑' k : ℕ, -twinLogTerm (k + (b + 1))) ∧
      (∑' k : ℕ, -twinLogTerm (k + (b + 1))) ≤ 2 / ((b : ℝ) - 1) := by
  have hsum_shift : Summable (fun k : ℕ ↦ -twinLogTerm (k + (b + 1))) :=
    summable_neg_twinLogTerm.comp_injective (add_left_injective (b + 1))
  have hnn : ∀ k : ℕ, 0 ≤ -twinLogTerm (k + (b + 1)) := fun k ↦ by
    by_cases h : (k + (b + 1)).Prime ∧ 3 ≤ k + (b + 1)
    · exact (neg_twinLogTerm_bounds h.1 h.2).1
    · unfold twinLogTerm; rw [ite_eq_right h]; norm_num
  exact ⟨tsum_nonneg hnn, hsum_shift.tsum_le_of_sum_le (tail_neg_twinLogTerm_finset_le hb)⟩

private lemma oddDensity_eq_two_mul_mertens_mul_twin {b : ℕ} (hb : 2 ≤ b) :
    oddDensity b =
      2 * (∏ p ∈ (Finset.Icc 1 b).filter Nat.Prime, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ (oddProd b).primeFactors, (1 - 1 / ((p : ℝ) - 1) ^ 2)) := by
  have h2mem : 2 ∈ (Finset.Icc 1 b).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hb⟩, Nat.prime_two⟩
  have herase : ((Finset.Icc 1 b).filter Nat.Prime).erase 2 = (oddProd b).primeFactors := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc, mem_primeFactors_oddProd]
    constructor
    · rintro ⟨hp2, ⟨_, hpb⟩, hpP⟩; have := hpP.two_le; exact ⟨hpP, by omega, hpb⟩
    · rintro ⟨hpP, hp3, hpb⟩; exact ⟨by omega, ⟨by omega, hpb⟩, hpP⟩
  have hsplit := (Finset.mul_prod_erase ((Finset.Icc 1 b).filter Nat.Prime)
    (fun p : ℕ ↦ 1 - 1 / (p : ℝ)) h2mem).symm
  rw [herase] at hsplit
  rw [hsplit, show 1 - 1 / ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) by norm_num]
  rw [show 2 * ((1 / 2 : ℝ) * ∏ p ∈ (oddProd b).primeFactors, (1 - 1 / (p : ℝ))) *
      (∏ p ∈ (oddProd b).primeFactors, (1 - 1 / ((p : ℝ) - 1) ^ 2)) =
      (∏ p ∈ (oddProd b).primeFactors, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ (oddProd b).primeFactors, (1 - 1 / ((p : ℝ) - 1) ^ 2)) by ring,
    ← Finset.prod_mul_distrib]
  unfold oddDensity siftDensity oddProd
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_primeFactors_oddProd.mp hp).2.1
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hp0, hp1]; ring

/-- Quantitative Mertens third theorem for `oddDensity`:
`|oddDensity ⌊x⌋₊ - cOdd / log x| ≤ C_M / (log x) ^ 2` for all `x ≥ 3`. -/
theorem exists_oddDensity_mertens :
    ∃ C_M : ℝ, 0 < C_M ∧ ∀ x : ℝ, 3 ≤ x →
      |oddDensity ⌊x⌋₊ - cOdd / Real.log x| ≤ C_M / (Real.log x) ^ 2 := by
  obtain ⟨C₁, hC₁, hM⟩ := EulerProduct.exists_abs_prod_prime_one_sub_one_div_mul_log_sub_le
  set e₀ := Real.exp (-Real.eulerMascheroniConstant)
  have he₀_pos : 0 < e₀ := Real.exp_pos _
  have htp_pos : 0 < twinPrimeConst := twinPrimeConst_pos
  have hexp2_pos : 0 < Real.exp 2 := Real.exp_pos 2
  set C_M := 2 * twinPrimeConst * Real.exp 2 * C₁ + 12 * twinPrimeConst * Real.exp 2 * e₀ + 1
  have hC_M_pos : 0 < C_M := by
    have h1 : 0 < 2 * twinPrimeConst * Real.exp 2 * C₁ := by positivity
    have h2 : 0 < 12 * twinPrimeConst * Real.exp 2 * e₀ := by positivity
    dsimp only [C_M]; linarith
  refine ⟨C_M, hC_M_pos, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := by linarith
  have hb2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set P₁ := ∏ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))
  set P₂ := ∏ p ∈ (oddProd ⌊x⌋₊).primeFactors, (1 - 1 / ((p : ℝ) - 1) ^ 2)
  have hfac : oddDensity ⌊x⌋₊ = 2 * P₁ * P₂ := oddDensity_eq_two_mul_mertens_mul_twin hb2
  set tail := ∑' k : ℕ, -twinLogTerm (k + (⌊x⌋₊ + 1))
  have hP₂_eq : P₂ = twinPrimeConst * Real.exp tail := by
    dsimp only [P₂]
    rw [prod_twin_eq_exp_sum, twinPrimeConst, ← Real.exp_add]
    congr 1
    have hsplit := summable_twinLogTerm.sum_add_tsum_nat_add (⌊x⌋₊ + 1)
    have hneg : tail = -(∑' k : ℕ, twinLogTerm (k + (⌊x⌋₊ + 1))) := by
      simp only [tail, tsum_neg]
    linarith
  have ⟨htail_nn, htail_le⟩ := tail_neg_twinLogTerm_le hb2
  have hfloor_ge : x / 3 ≤ (⌊x⌋₊ : ℝ) - 1 := by
    have h1 := Nat.lt_floor_add_one x
    linarith
  have htail_x : tail ≤ 6 / x := by
    have h1 : 2 / ((⌊x⌋₊ : ℝ) - 1) ≤ 2 / (x / 3) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hfloor_ge
    linarith [show 2 / (x / 3) = 6 / x by ring]
  have htail_2 : tail ≤ 2 := htail_x.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
  have htail_log : tail ≤ 6 / Real.log x := by
    have hlog_le_x : Real.log x ≤ x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    exact htail_x.trans (div_le_div_of_nonneg_left (by norm_num) hlogx_pos hlog_le_x)
  have hexp_tail : 0 ≤ Real.exp tail - 1 ∧ Real.exp tail - 1 ≤ tail * Real.exp 2 := by
    constructor
    · linarith [Real.one_le_exp htail_nn]
    · have h1 := Real.add_one_le_exp (-tail)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos tail).le
      rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      have h3 : Real.exp tail - 1 ≤ tail * Real.exp tail := by linarith
      exact h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htail_2) htail_nn)
  have hP₂_le : P₂ ≤ twinPrimeConst * Real.exp 2 := by
    rw [hP₂_eq]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htail_2) htp_pos.le
  have hP₂_nn : 0 ≤ P₂ := by rw [hP₂_eq]; exact mul_nonneg htp_pos.le (Real.exp_pos _).le
  have hP₁_err : |P₁ - e₀ / Real.log x| ≤ C₁ / (Real.log x) ^ 2 := by
    have h1 := hM x hx2
    have heq : P₁ - e₀ / Real.log x = (P₁ * Real.log x - e₀) / Real.log x := by
      field_simp [hlogx_pos.ne']
    rw [heq, abs_div, abs_of_pos hlogx_pos, sq, ← div_div]
    exact div_le_div_of_nonneg_right h1 hlogx_pos.le
  have hsplit_err : oddDensity ⌊x⌋₊ - cOdd / Real.log x =
      2 * P₂ * (P₁ - e₀ / Real.log x) + 2 * (e₀ / Real.log x) * (P₂ - twinPrimeConst) := by
    rw [hfac]; unfold cOdd e₀; ring
  rw [hsplit_err]
  have ht1 : |2 * P₂ * (P₁ - e₀ / Real.log x)| ≤
      (2 * twinPrimeConst * Real.exp 2 * C₁) / (Real.log x) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    calc 2 * P₂ * |P₁ - e₀ / Real.log x|
        ≤ (2 * (twinPrimeConst * Real.exp 2)) * (C₁ / (Real.log x) ^ 2) :=
          mul_le_mul (by linarith) hP₁_err (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have ht2 : |2 * (e₀ / Real.log x) * (P₂ - twinPrimeConst)| ≤
      (12 * twinPrimeConst * Real.exp 2 * e₀) / (Real.log x) ^ 2 := by
    have hP₂_sub : P₂ - twinPrimeConst = twinPrimeConst * (Real.exp tail - 1) := by
      rw [hP₂_eq]; ring
    rw [hP₂_sub]
    have hnn_term : 0 ≤ 2 * (e₀ / Real.log x) * (twinPrimeConst * (Real.exp tail - 1)) :=
      mul_nonneg (mul_nonneg zero_le_two (div_nonneg he₀_pos.le hlogx_pos.le))
        (mul_nonneg htp_pos.le hexp_tail.1)
    rw [abs_of_nonneg hnn_term]
    have hbound_e : Real.exp tail - 1 ≤ 6 / Real.log x * Real.exp 2 :=
      hexp_tail.2.trans (mul_le_mul_of_nonneg_right htail_log hexp2_pos.le)
    calc 2 * (e₀ / Real.log x) * (twinPrimeConst * (Real.exp tail - 1))
        ≤ 2 * (e₀ / Real.log x) * (twinPrimeConst * (6 / Real.log x * Real.exp 2)) := by gcongr
      _ = (12 * twinPrimeConst * Real.exp 2 * e₀) / (Real.log x) ^ 2 := by ring
  calc |2 * P₂ * (P₁ - e₀ / Real.log x) + 2 * (e₀ / Real.log x) * (P₂ - twinPrimeConst)|
      ≤ |2 * P₂ * (P₁ - e₀ / Real.log x)| + |2 * (e₀ / Real.log x) * (P₂ - twinPrimeConst)| :=
        abs_add_le _ _
    _ ≤ (2 * twinPrimeConst * Real.exp 2 * C₁) / (Real.log x) ^ 2 +
          (12 * twinPrimeConst * Real.exp 2 * e₀) / (Real.log x) ^ 2 := add_le_add ht1 ht2
    _ ≤ C_M / (Real.log x) ^ 2 := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        dsimp only [C_M]; linarith

/-! ### 2. Hybrid Linear-Sieve Weights `linWeight` and Exact Peeling Identities -/

/-- Auxiliary product `eraseMax P hne = ∏ q ∈ P.primeFactors.erase (P.primeFactors.max' hne), q`. -/
private def eraseMax (P : ℕ) (hne : P.primeFactors.Nonempty) : ℕ :=
  ∏ q ∈ P.primeFactors.erase (P.primeFactors.max' hne), q

private lemma eraseMax_primeFactors (P : ℕ) (hne : P.primeFactors.Nonempty) :
    (eraseMax P hne).primeFactors = P.primeFactors.erase (P.primeFactors.max' hne) := by
  unfold eraseMax
  exact Nat.primeFactors_prod fun q hq ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2

private lemma eraseMax_card_lt (P : ℕ) (hne : P.primeFactors.Nonempty) :
    (eraseMax P hne).primeFactors.card < P.primeFactors.card := by
  rw [eraseMax_primeFactors]
  exact Finset.card_erase_lt_of_mem (Finset.max'_mem P.primeFactors hne)

private lemma eraseMax_mul_max_eq {P : ℕ} (hP : Squarefree P) (hne : P.primeFactors.Nonempty) :
    eraseMax P hne * P.primeFactors.max' hne = P := by
  unfold eraseMax
  rw [mul_comm]
  exact (Finset.mul_prod_erase P.primeFactors id (Finset.max'_mem P.primeFactors hne)).trans
    (Nat.prod_primeFactors_of_squarefree hP)

private lemma eraseMax_coprime_max {P : ℕ} (hne : P.primeFactors.Nonempty) :
    (eraseMax P hne).Coprime (P.primeFactors.max' hne) := by
  set p := P.primeFactors.max' hne
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.max'_mem P.primeFactors hne)
  refine (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
  have hmem : p ∈ (eraseMax P hne).primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hp, hdvd, ?_⟩
    unfold eraseMax
    exact (Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2).pos).ne'
  rw [eraseMax_primeFactors] at hmem
  exact (Finset.mem_erase.mp hmem).1 rfl

private lemma eraseMax_squarefree {P : ℕ} (hP : Squarefree P) (hne : P.primeFactors.Nonempty) :
    Squarefree (eraseMax P hne) :=
  hP.squarefree_of_dvd ⟨P.primeFactors.max' hne, (eraseMax_mul_max_eq hP hne).symm⟩

private lemma eraseMax_oddProd {b : ℕ} (hne : (oddProd b).primeFactors.Nonempty) :
    eraseMax (oddProd b) hne = oddProd ((oddProd b).primeFactors.max' hne - 1) := by
  set p := (oddProd b).primeFactors.max' hne
  have hp_mem : p ∈ (oddProd b).primeFactors := Finset.max'_mem _ hne
  have hpb : p ≤ b := (mem_primeFactors_oddProd.mp hp_mem).2.2
  have hpf : (eraseMax (oddProd b) hne).primeFactors = (oddProd (p - 1)).primeFactors := by
    rw [eraseMax_primeFactors, ← oddProd_primeFactors_filter_lt hpb]
    ext q; simp only [Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hne', hq⟩; exact ⟨hq, lt_of_le_of_ne (Finset.le_max' _ q hq) hne'⟩
    · rintro ⟨hq, hlt⟩; exact ⟨ne_of_lt hlt, hq⟩
  rw [← Nat.prod_primeFactors_of_squarefree (eraseMax_squarefree (oddProd_squarefree b) hne),
    ← Nat.prod_primeFactors_of_squarefree (oddProd_squarefree (p - 1)), hpf]

/-- Hybrid Rosser--Iwaniec linear-sieve weights combining largest-prime Buchstab peeling for
`p ^ S₀ > D` with `Nat.betaSieveWeight upper P D 10` for `p ^ S₀ ≤ D`. -/
def linWeight (S₀ : ℝ) (upper : Bool) (P : ℕ) (D : ℝ) (d : ℕ) : ℝ :=
  if hne : P.primeFactors.Nonempty then
    let p := P.primeFactors.max' hne
    if (p : ℝ) ^ S₀ ≤ D then
      Nat.betaSieveWeight upper P D 10 d
    else
      let P' := eraseMax P hne
      if p ∣ d then
        if upper then
          if (p : ℝ) ^ 3 < D then -linWeight S₀ false P' (D / p) (d / p) else 0
        else
          -linWeight S₀ true P' (D / p) (d / p)
      else
        linWeight S₀ upper P' D d
  else
    Nat.betaSieveWeight upper P D 10 d
termination_by P.primeFactors.card
decreasing_by all_goals exact eraseMax_card_lt P hne

/-- Sifting-density weighted sum `linSum S₀ upper P D = ∑ d ∣ P, linWeight S₀ upper P D d / φ(d)`. -/
def linSum (S₀ : ℝ) (upper : Bool) (P : ℕ) (D : ℝ) : ℝ :=
  ∑ d ∈ P.divisors, linWeight S₀ upper P D d * (1 / (d.totient : ℝ))

theorem abs_linWeight_le_one (S₀ : ℝ) :
    ∀ (n : ℕ) (upper : Bool) (P : ℕ) (D : ℝ) (d : ℕ), P.primeFactors.card = n →
      |linWeight S₀ upper P D d| ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro upper P D d hcard
    rw [linWeight]
    by_cases hne : P.primeFactors.Nonempty
    · rw [dite_eq_left hne]
      by_cases hbase : ((P.primeFactors.max' hne : ℕ) : ℝ) ^ S₀ ≤ D
      · rw [ite_eq_left hbase]; exact Nat.abs_betaSieveWeight_le_one upper P D 10 d
      · rw [ite_eq_right hbase]
        by_cases hdvd : P.primeFactors.max' hne ∣ d
        · rw [ite_eq_left hdvd]
          cases upper
          · simp only [Bool.false_eq_true, ↓reduceIte, abs_neg]
            exact ih _ (hcard ▸ eraseMax_card_lt P hne) true _ (D / _) (d / _) rfl
          · simp only [↓reduceIte]
            by_cases h3 : ((P.primeFactors.max' hne : ℕ) : ℝ) ^ 3 < D
            · rw [ite_eq_left h3, abs_neg]
              exact ih _ (hcard ▸ eraseMax_card_lt P hne) false _ (D / _) (d / _) rfl
            · rw [ite_eq_right h3, abs_zero]; norm_num
        · rw [ite_eq_right hdvd]
          exact ih _ (hcard ▸ eraseMax_card_lt P hne) upper _ D d rfl
    · rw [dite_eq_right hne]; exact Nat.abs_betaSieveWeight_le_one upper P D 10 d

theorem linWeight_eq_zero_of_not_dvd (S₀ : ℝ) :
    ∀ (n : ℕ) (upper : Bool) (P : ℕ) (D : ℝ) (d : ℕ),
      P.primeFactors.card = n → Squarefree P → ¬ d ∣ P → linWeight S₀ upper P D d = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro upper P D d hcard hP hndvd
    rw [linWeight]
    by_cases hne : P.primeFactors.Nonempty
    · rw [dite_eq_left hne]
      by_cases hbase : ((P.primeFactors.max' hne : ℕ) : ℝ) ^ S₀ ≤ D
      · rw [ite_eq_left hbase]; unfold Nat.betaSieveWeight; exact ite_eq_right fun h ↦ hndvd h.1
      · rw [ite_eq_right hbase]
        by_cases hdvd : P.primeFactors.max' hne ∣ d
        · rw [ite_eq_left hdvd]
          have hnd' : ¬ d / P.primeFactors.max' hne ∣ eraseMax P hne := fun hdiv ↦ hndvd <| by
            rw [← eraseMax_mul_max_eq hP hne, ← Nat.div_mul_cancel hdvd]
            exact mul_dvd_mul_right hdiv _
          cases upper
          · simp only [Bool.false_eq_true, ↓reduceIte, neg_eq_zero]
            exact ih _ (hcard ▸ eraseMax_card_lt P hne) true _ (D / _) (d / _) rfl
              (eraseMax_squarefree hP hne) hnd'
          · simp only [↓reduceIte]
            by_cases h3 : ((P.primeFactors.max' hne : ℕ) : ℝ) ^ 3 < D
            · rw [ite_eq_left h3, neg_eq_zero]
              exact ih _ (hcard ▸ eraseMax_card_lt P hne) false _ (D / _) (d / _) rfl
                (eraseMax_squarefree hP hne) hnd'
            · exact ite_eq_right h3
        · rw [ite_eq_right hdvd]
          exact ih _ (hcard ▸ eraseMax_card_lt P hne) upper _ D d rfl
            (eraseMax_squarefree hP hne) fun hdiv ↦ hndvd (hdiv.trans ⟨_, (eraseMax_mul_max_eq hP hne).symm⟩)
    · rw [dite_eq_right hne]; unfold Nat.betaSieveWeight; exact ite_eq_right fun h ↦ hndvd h.1

theorem linWeight_eq_zero_of_le (S₀ : ℝ) :
    ∀ (n : ℕ) (upper : Bool) (P : ℕ) (D : ℝ) (d : ℕ),
      P.primeFactors.card = n → Squarefree P → 1 < D →
      (upper = false → ∀ q ∈ P.primeFactors, (q : ℝ) ^ 2 ≤ D) →
      D ≤ (d : ℝ) → linWeight S₀ upper P D d = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro upper P D d hcard hP hD1 hsq hDd
    rw [linWeight]
    by_cases hne : P.primeFactors.Nonempty
    · rw [dite_eq_left hne]
      set p := P.primeFactors.max' hne
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.max'_mem P.primeFactors hne)
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      by_cases hbase : (p : ℝ) ^ S₀ ≤ D
      · rw [ite_eq_left hbase]
        cases upper
        · refine Nat.betaSieveWeight_false_eq_zero_of_le hP.ne_zero hD1 (by norm_num) ?_ hDd
          intro q hq
          have hq2 := hsq rfl q hq
          have hqP : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
          nlinarith
        · exact Nat.betaSieveWeight_true_eq_zero_of_le hD1 (by norm_num) hDd
      · rw [ite_eq_right hbase]
        by_cases hdvd : p ∣ d
        · rw [ite_eq_left hdvd]
          cases upper
          · simp only [Bool.false_eq_true, ↓reduceIte, neg_eq_zero]
            have hp_sq : (p : ℝ) ^ 2 ≤ D := hsq rfl p (Finset.max'_mem P.primeFactors hne)
            have hDp1 : 1 < D / (p : ℝ) := by rw [one_lt_div hp_pos]; nlinarith
            refine ih _ (hcard ▸ eraseMax_card_lt P hne) true _ (D / p) (d / p) rfl
              (eraseMax_squarefree hP hne) hDp1 (fun h ↦ Bool.noConfusion h) ?_
            rw [div_le_iff₀ hp_pos, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]; exact hDd
          · simp only [↓reduceIte]
            by_cases h3 : (p : ℝ) ^ 3 < D
            · rw [ite_eq_left h3, neg_eq_zero]
              have hDp1 : 1 < D / (p : ℝ) := by
                rw [one_lt_div hp_pos]; nlinarith [sq_nonneg ((p : ℝ) - 1)]
              refine ih _ (hcard ▸ eraseMax_card_lt P hne) false _ (D / p) (d / p) rfl
                (eraseMax_squarefree hP hne) hDp1 (fun _ q hq ↦ ?_) ?_
              · rw [eraseMax_primeFactors] at hq
                have hqp : (q : ℝ) ≤ p := by exact_mod_cast Finset.le_max' _ q (Finset.mem_erase.mp hq).2
                have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
                rw [le_div_iff₀ hp_pos]
                nlinarith [sq_nonneg ((p : ℝ) - q)]
              · rw [div_le_iff₀ hp_pos, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]; exact hDd
            · exact ite_eq_right h3
        · rw [ite_eq_right hdvd]
          refine ih _ (hcard ▸ eraseMax_card_lt P hne) upper _ D d rfl
            (eraseMax_squarefree hP hne) hD1 (fun huf q hq ↦ ?_) hDd
          rw [eraseMax_primeFactors] at hq
          exact hsq huf q (Finset.mem_erase.mp hq).2
    · rw [dite_eq_right hne]
      cases upper
      · exact Nat.betaSieveWeight_false_eq_zero_of_le hP.ne_zero hD1 (by norm_num)
          (fun q hq ↦ False.elim (hne ⟨q, hq⟩)) hDd
      · exact Nat.betaSieveWeight_true_eq_zero_of_le hD1 (by norm_num) hDd

private lemma sum_divisors_mul_prime_split {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hndvd : ¬ p ∣ m)
    (f : ℕ → ℝ) :
    (∑ d ∈ (m * p).divisors, f d) =
      (∑ d ∈ m.divisors, f d) + ∑ d ∈ m.divisors, f (d * p) := by
  have hmp0 : m * p ≠ 0 := mul_ne_zero hm0 hp.ne_zero
  have hdisj : Disjoint m.divisors (m.divisors.image (· * p)) :=
    Finset.disjoint_left.mpr fun d hd1 hd2 ↦ by
      rcases Finset.mem_image.mp hd2 with ⟨a, _, rfl⟩
      exact hndvd ((dvd_mul_left p a).trans (Nat.dvd_of_mem_divisors hd1))
  have hunion : (m * p).divisors = m.divisors ∪ m.divisors.image (· * p) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hd, _⟩
      by_cases hpd : p ∣ d
      · refine Or.inr ⟨d / p, ⟨?_, hm0⟩, Nat.div_mul_cancel hpd⟩
        rcases hpd with ⟨k, rfl⟩
        rw [Nat.mul_div_cancel_left _ hp.pos]
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa [mul_comm] using hd)
      · exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_right hd, hm0⟩
    · rintro (⟨hdm, _⟩ | ⟨a, ⟨ham, _⟩, rfl⟩)
      · exact ⟨hdm.trans (dvd_mul_right m p), hmp0⟩
      · exact ⟨mul_dvd_mul_right ham p, hmp0⟩
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h ↦ Nat.eq_of_mul_eq_mul_right hp.pos h)]

private lemma gcd_mul_prime_of_dvd {m a p : ℕ} (hp : p.Prime) (hcop : a.Coprime p) (hpm : p ∣ m) :
    Nat.gcd m (a * p) = Nat.gcd m a * p := by
  have h1 : Nat.gcd m a * p ∣ Nat.gcd m (a * p) := by
    have hcop_g : (Nat.gcd m a).Coprime p := hcop.coprime_dvd_left (Nat.gcd_dvd_right m a)
    exact Nat.dvd_gcd (hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left m a) hpm)
      (mul_dvd_mul_right (Nat.gcd_dvd_right m a) p)
  have h2 : Nat.gcd m (a * p) ∣ Nat.gcd m a * p := by
    have hp_dvd_g : p ∣ Nat.gcd m (a * p) := Nat.dvd_gcd hpm (dvd_mul_left p a)
    rcases hp_dvd_g with ⟨k, hk⟩
    have hkm : k ∣ m := (dvd_mul_left k p).trans (hk ▸ Nat.gcd_dvd_left m (a * p))
    have hka : k ∣ a := by
      have : p * k ∣ a * p := hk ▸ Nat.gcd_dvd_right m (a * p)
      rw [mul_comm a p] at this
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp this
    exact hk ▸ mul_comm p k ▸ mul_dvd_mul_right (Nat.dvd_gcd hkm hka) p
  exact Nat.dvd_antisymm h2 h1

private lemma gcd_mul_prime_of_not_dvd {m a p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) :
    Nat.gcd m (a * p) = Nat.gcd m a := by
  have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr hpm
  rw [Nat.gcd_comm, mul_comm a p, hcop.gcd_mul_left_cancel, Nat.gcd_comm]

/-- Pointwise Möbius upper and lower inequalities for `linWeight`. -/
theorem linWeight_moebius (S₀ : ℝ) :
    ∀ (n : ℕ) (P : ℕ) (D : ℝ) (m : ℕ), P.primeFactors.card = n → Squarefree P →
      ((if Nat.Coprime m P then (1 : ℝ) else 0) ≤
          ∑ d ∈ (Nat.gcd m P).divisors, linWeight S₀ true P D d) ∧
      ((∑ d ∈ (Nat.gcd m P).divisors, linWeight S₀ false P D d) ≤
          if Nat.Coprime m P then (1 : ℝ) else 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P D m hcard hP
    by_cases hne : P.primeFactors.Nonempty
    · set p := P.primeFactors.max' hne
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.max'_mem P.primeFactors hne)
      by_cases hbase : (p : ℝ) ^ S₀ ≤ D
      · have hwt : ∀ upper d, linWeight S₀ upper P D d = Nat.betaSieveWeight upper P D 10 d := by
          intro upper d; rw [linWeight, dite_eq_left hne, ite_eq_left hbase]
        simp_rw [hwt]
        exact ⟨Nat.le_sum_divisors_gcd_betaSieveWeight_true hP D 10 m,
               Nat.sum_divisors_gcd_betaSieveWeight_false_le hP D 10 m⟩
      · set P' := eraseMax P hne
        have hP'_sq : Squarefree P' := eraseMax_squarefree hP hne
        have hP_eq : P = P' * p := (eraseMax_mul_max_eq hP hne).symm
        have hcop_Pp : P'.Coprime p := eraseMax_coprime_max hne
        have hp_ndvd_P' : ¬ p ∣ P' := fun hd ↦
          hp.not_dvd_one (hcop_Pp.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
        have hlt : P'.primeFactors.card < n := hcard ▸ eraseMax_card_lt P hne
        have ihD := ih _ hlt P' D m rfl hP'_sq
        have ihDp := ih _ hlt P' (D / p) m rfl hP'_sq
        have hwt_ndvd : ∀ upper d, ¬ p ∣ d → linWeight S₀ upper P D d = linWeight S₀ upper P' D d := by
          intro upper d hnd
          rw [linWeight, dite_eq_left hne, ite_eq_right hbase, ite_eq_right hnd]
        have hwt_dvd_true : ∀ d, p ∣ d →
            linWeight S₀ true P D d =
              if (p : ℝ) ^ 3 < D then -linWeight S₀ false P' (D / p) (d / p) else 0 := by
          intro d hd
          rw [linWeight, dite_eq_left hne, ite_eq_right hbase, ite_eq_left hd]; rfl
        have hwt_dvd_false : ∀ d, p ∣ d →
            linWeight S₀ false P D d = -linWeight S₀ true P' (D / p) (d / p) := by
          intro d hd
          rw [linWeight, dite_eq_left hne, ite_eq_right hbase, ite_eq_left hd]; rfl
        by_cases hpm : p ∣ m
        · have hncop : ¬ Nat.Coprime m P := fun hc ↦
            hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpm (hP_eq ▸ dvd_mul_left p P'))
          have hgcd_eq : Nat.gcd m P = Nat.gcd m P' * p :=
            hP_eq ▸ gcd_mul_prime_of_dvd hp hcop_Pp hpm
          have hgcd_ne0 : Nat.gcd m P' ≠ 0 :=
            Nat.pos_of_ne_zero (fun h ↦ hP'_sq.ne_zero (Nat.gcd_eq_zero_iff.mp h).2) |>.ne'
          have hndvd_g : ¬ p ∣ Nat.gcd m P' := fun hd ↦ hp_ndvd_P' (hd.trans (Nat.gcd_dvd_right m P'))
          have hsum_t : (∑ d ∈ (Nat.gcd m P).divisors, linWeight S₀ true P D d) =
              (∑ d ∈ (Nat.gcd m P').divisors, linWeight S₀ true P' D d) -
                if (p : ℝ) ^ 3 < D then
                  ∑ d ∈ (Nat.gcd m P').divisors, linWeight S₀ false P' (D / p) d
                else 0 := by
            rw [hgcd_eq, sum_divisors_mul_prime_split hgcd_ne0 hp hndvd_g]
            have h1 : (∑ d ∈ (Nat.gcd m P').divisors, linWeight S₀ true P D d) =
                ∑ d ∈ (Nat.gcd m P').divisors, linWeight S₀ true P' D d :=
              Finset.sum_congr rfl fun d hd ↦
                hwt_ndvd true d fun hpd ↦ hndvd_g (hpd.trans (Nat.dvd_of_mem_divisors hd))
            have h2 : (∑ d ∈ (Nat.gcd m P').divisors, linWeight S₀ true P D (d * p)) =
                if (p : ℝ) ^ 3 < D then
                  -(∑ d ∈ (Nat.gcd m P').divisors, linWeight S₀ false P' (D / p) d)
                else 0 := by
              split_ifs with h3
              · rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun d _ ↦ ?_
                rw [hwt_dvd_true (d * p) (dvd_mul_left p d), ite_eq_left h3,
                  Nat.mul_div_cancel d hp.pos]
              · refine Finset.sum_eq_zero fun d _ ↦ ?_
                rw [hwt_dvd_true (d * p) (dvd_mul_left p d), ite_eq_right h3]
            rw [h1, h2]; split_ifs <;> ring
          have hsum_f : (∑ d ∈ (Nat.gcd m P).divisors, linWeight S₀ false P D d) =
              (∑ d ∈ (Nat.gcd m P').divisors, linWeight S₀ false P' D d) -
                ∑ d ∈ (Nat.gcd m P').divisors, linWeight S₀ true P' (D / p) d := by
            rw [hgcd_eq, sum_divisors_mul_prime_split hgcd_ne0 hp hndvd_g]
            have h1 : (∑ d ∈ (Nat.gcd m P').divisors, linWeight S₀ false P D d) =
                ∑ d ∈ (Nat.gcd m P').divisors, linWeight S₀ false P' D d :=
              Finset.sum_congr rfl fun d hd ↦
                hwt_ndvd false d fun hpd ↦ hndvd_g (hpd.trans (Nat.dvd_of_mem_divisors hd))
            have h2 : (∑ d ∈ (Nat.gcd m P').divisors, linWeight S₀ false P D (d * p)) =
                -(∑ d ∈ (Nat.gcd m P').divisors, linWeight S₀ true P' (D / p) d) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun d _ ↦ ?_
              rw [hwt_dvd_false (d * p) (dvd_mul_left p d), Nat.mul_div_cancel d hp.pos]
            rw [h1, h2]; ring
          rw [ite_eq_right hncop, hsum_t, hsum_f]
          constructor
          · split_ifs
            · linarith [ihD.1, ihDp.2]
            · have : (0 : ℝ) ≤ if Nat.Coprime m P' then 1 else 0 := by split_ifs <;> norm_num
              linarith [ihD.1]
          · linarith [ihD.2, ihDp.1]
        · have hcop_mp : m.Coprime p := (hp.coprime_iff_not_dvd.mpr hpm).symm
          have hgcd_eq : Nat.gcd m P = Nat.gcd m P' :=
            hP_eq ▸ gcd_mul_prime_of_not_dvd hp hpm
          have hcop_iff : m.Coprime P ↔ m.Coprime P' := by
            rw [hP_eq, Nat.coprime_mul_iff_right, and_iff_left hcop_mp]
          have hsum_eq : ∀ upper,
              (∑ d ∈ (Nat.gcd m P).divisors, linWeight S₀ upper P D d) =
                ∑ d ∈ (Nat.gcd m P').divisors, linWeight S₀ upper P' D d := fun upper ↦ by
            rw [hgcd_eq]
            refine Finset.sum_congr rfl fun d hd ↦
              hwt_ndvd upper d fun hpd ↦ hpm (hpd.trans ((Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_left m P')))
          rw [hsum_eq true, hsum_eq false]
          simpa only [hcop_iff] using ihD
    · have hwt : ∀ upper d, linWeight S₀ upper P D d = Nat.betaSieveWeight upper P D 10 d := by
        intro upper d; rw [linWeight, dite_eq_right hne]
      simp_rw [hwt]
      exact ⟨Nat.le_sum_divisors_gcd_betaSieveWeight_true hP D 10 m,
             Nat.sum_divisors_gcd_betaSieveWeight_false_le hP D 10 m⟩

/-- Base-case evaluation: if all prime factors of `P` satisfy `p ^ S₀ ≤ D`, then
`linSum S₀ upper P D = ∑ d ∣ P, Nat.betaSieveWeight upper P D 10 d / φ(d)`. -/
theorem linSum_eq_betaSieve {S₀ : ℝ} {upper : Bool} {P : ℕ} {D : ℝ}
    (hbase : ∀ p ∈ P.primeFactors, (p : ℝ) ^ S₀ ≤ D) :
    linSum S₀ upper P D =
      ∑ d ∈ P.divisors, Nat.betaSieveWeight upper P D 10 d * (1 / (d.totient : ℝ)) := by
  unfold linSum
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  congr 1
  rw [linWeight]
  by_cases hne : P.primeFactors.Nonempty
  · rw [dite_eq_left hne, ite_eq_left (hbase _ (Finset.max'_mem P.primeFactors hne))]
  · rw [dite_eq_right hne]

private lemma linSum_peel_step {S₀ : ℝ} {P : ℕ} (hP : Squarefree P) (hne : P.primeFactors.Nonempty)
    {D : ℝ} (hgt : D < ((P.primeFactors.max' hne : ℕ) : ℝ) ^ S₀) :
    let p := P.primeFactors.max' hne
    let P' := eraseMax P hne
    (linSum S₀ true P D = linSum S₀ true P' D -
        if (p : ℝ) ^ 3 < D then (1 / (p.totient : ℝ)) * linSum S₀ false P' (D / p) else 0) ∧
    (linSum S₀ false P D = linSum S₀ false P' D -
        (1 / (p.totient : ℝ)) * linSum S₀ true P' (D / p)) := by
  intro p P'
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.max'_mem P.primeFactors hne)
  have hP'_sq : Squarefree P' := eraseMax_squarefree hP hne
  have hP_eq : P = P' * p := (eraseMax_mul_max_eq hP hne).symm
  have hcop_Pp : P'.Coprime p := eraseMax_coprime_max hne
  have hp_ndvd_P' : ¬ p ∣ P' := fun hd ↦
    hp.not_dvd_one (hcop_Pp.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
  have hbase : ¬ ((p : ℝ) ^ S₀ ≤ D) := not_le.mpr hgt
  have hwt_ndvd : ∀ upper d, ¬ p ∣ d → linWeight S₀ upper P D d = linWeight S₀ upper P' D d := by
    intro upper d hnd; rw [linWeight, dite_eq_left hne, ite_eq_right hbase, ite_eq_right hnd]
  have htot_mul : ∀ d ∈ P'.divisors,
      (1 : ℝ) / ((d * p).totient : ℝ) = (1 / (p.totient : ℝ)) * (1 / (d.totient : ℝ)) := fun d hd ↦ by
    have hcop_dp : d.Coprime p := hcop_Pp.coprime_dvd_left (Nat.dvd_of_mem_divisors hd)
    rw [Nat.totient_mul hcop_dp, Nat.cast_mul]; ring
  constructor
  · unfold linSum
    rw [hP_eq, sum_divisors_mul_prime_split hP'_sq.ne_zero hp hp_ndvd_P']
    have h1 : (∑ d ∈ P'.divisors, linWeight S₀ true (P' * p) D d * (1 / (d.totient : ℝ))) =
        ∑ d ∈ P'.divisors, linWeight S₀ true P' D d * (1 / (d.totient : ℝ)) :=
      Finset.sum_congr rfl fun d hd ↦ by
        rw [← hP_eq, hwt_ndvd true d fun hpd ↦ hp_ndvd_P' (hpd.trans (Nat.dvd_of_mem_divisors hd))]
    have h2 : (∑ d ∈ P'.divisors, linWeight S₀ true (P' * p) D (d * p) * (1 / ((d * p).totient : ℝ))) =
        if (p : ℝ) ^ 3 < D then
          -((1 / (p.totient : ℝ)) *
            ∑ d ∈ P'.divisors, linWeight S₀ false P' (D / p) d * (1 / (d.totient : ℝ)))
        else 0 := by
      split_ifs with h3
      · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [← hP_eq, linWeight, dite_eq_left hne, ite_eq_right hbase, ite_eq_left (dvd_mul_left p d)]
        simp only [↓reduceIte]
        have h3' : ((P.primeFactors.max' hne : ℕ) : ℝ) ^ 3 < D := h3
        rw [ite_eq_left h3']
        have hdiv : d * p / P.primeFactors.max' hne = d := Nat.mul_div_cancel d hp.pos
        rw [hdiv, htot_mul d hd]
        dsimp only [p, P']; ring
      · refine Finset.sum_eq_zero fun d _ ↦ ?_
        rw [← hP_eq, linWeight, dite_eq_left hne, ite_eq_right hbase, ite_eq_left (dvd_mul_left p d)]
        simp only [↓reduceIte]
        have h3' : ¬ ((P.primeFactors.max' hne : ℕ) : ℝ) ^ 3 < D := h3
        rw [ite_eq_right h3', zero_mul]
    rw [h1, h2]; split_ifs <;> ring
  · unfold linSum
    rw [hP_eq, sum_divisors_mul_prime_split hP'_sq.ne_zero hp hp_ndvd_P']
    have h1 : (∑ d ∈ P'.divisors, linWeight S₀ false (P' * p) D d * (1 / (d.totient : ℝ))) =
        ∑ d ∈ P'.divisors, linWeight S₀ false P' D d * (1 / (d.totient : ℝ)) :=
      Finset.sum_congr rfl fun d hd ↦ by
        rw [← hP_eq, hwt_ndvd false d fun hpd ↦ hp_ndvd_P' (hpd.trans (Nat.dvd_of_mem_divisors hd))]
    have h2 : (∑ d ∈ P'.divisors, linWeight S₀ false (P' * p) D (d * p) * (1 / ((d * p).totient : ℝ))) =
        -((1 / (p.totient : ℝ)) *
          ∑ d ∈ P'.divisors, linWeight S₀ true P' (D / p) d * (1 / (d.totient : ℝ))) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [← hP_eq, linWeight, dite_eq_left hne, ite_eq_right hbase, ite_eq_left (dvd_mul_left p d)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hdiv : d * p / P.primeFactors.max' hne = d := Nat.mul_div_cancel d hp.pos
      rw [hdiv, htot_mul d hd]; ring
    rw [h1, h2]; ring

/-- Iterated largest-prime peeling on `oddProd b` down to `oddProd b₀` whenever every prime in
`(b₀, b]` satisfies `D < p ^ S₀`. -/
theorem linSum_peel_Ioc {S₀ : ℝ} {D : ℝ} {b₀ : ℕ} :
    ∀ (b : ℕ), b₀ ≤ b →
      (∀ p ∈ (oddProd b).primeFactors, b₀ < p → D < (p : ℝ) ^ S₀) →
      (linSum S₀ true (oddProd b) D = linSum S₀ true (oddProd b₀) D -
          ∑ p ∈ (oddProd b).primeFactors.filter (fun p ↦ b₀ < p ∧ (p : ℝ) ^ 3 < D),
            (1 / (p.totient : ℝ)) * linSum S₀ false (oddProd (p - 1)) (D / p)) ∧
      (linSum S₀ false (oddProd b) D = linSum S₀ false (oddProd b₀) D -
          ∑ p ∈ (oddProd b).primeFactors.filter (fun p ↦ b₀ < p),
            (1 / (p.totient : ℝ)) * linSum S₀ true (oddProd (p - 1)) (D / p)) := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro hb₀ hgt
    by_cases hne : ((oddProd b).primeFactors.filter (fun p ↦ b₀ < p)).Nonempty
    · have hneP : (oddProd b).primeFactors.Nonempty := by
        rcases hne with ⟨q, hq⟩; exact ⟨q, (Finset.mem_filter.mp hq).1⟩
      set p := (oddProd b).primeFactors.max' hneP
      have hp_mem : p ∈ (oddProd b).primeFactors := Finset.max'_mem _ hneP
      have hp_gt : b₀ < p := by
        rcases hne with ⟨q, hq⟩
        have h1 := (Finset.mem_filter.mp hq).2
        have h2 : q ≤ p := Finset.le_max' _ q (Finset.mem_filter.mp hq).1
        omega
      have hpb : p ≤ b := (mem_primeFactors_oddProd.mp hp_mem).2.2
      have hstep := linSum_peel_step (S₀ := S₀) (oddProd_squarefree b) hneP (hgt p hp_mem hp_gt)
      rw [eraseMax_oddProd hneP] at hstep
      have hih := ih (p - 1) (by omega) (by omega) fun q hq hq0 ↦ by
        rcases mem_primeFactors_oddProd.mp hq with ⟨hqP, hq3, hqp⟩
        exact hgt q (mem_primeFactors_oddProd.mpr ⟨hqP, hq3, by omega⟩) hq0
      have hflt_eq : (oddProd b).primeFactors.filter (fun q ↦ b₀ < q) =
          insert p ((oddProd (p - 1)).primeFactors.filter (fun q ↦ b₀ < q)) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_insert, mem_primeFactors_oddProd]
        constructor
        · rintro ⟨⟨hqP, hq3, hqb⟩, hq0⟩
          have hqp : q ≤ p := Finset.le_max' _ q (mem_primeFactors_oddProd.mpr ⟨hqP, hq3, hqb⟩)
          rcases eq_or_lt_of_le hqp with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨hqP, hq3, by omega⟩, hq0⟩
        · rintro (rfl | ⟨⟨hqP, hq3, hqp⟩, hq0⟩)
          · exact ⟨mem_primeFactors_oddProd.mp hp_mem, hp_gt⟩
          · exact ⟨⟨hqP, hq3, by omega⟩, hq0⟩
      have hp_nmem : p ∉ (oddProd (p - 1)).primeFactors.filter (fun q ↦ b₀ < q) := fun h ↦ by
        have := (mem_primeFactors_oddProd.mp (Finset.mem_filter.mp h).1).2.2; omega
      have hflt3_eq :
          (oddProd b).primeFactors.filter (fun q ↦ b₀ < q ∧ (q : ℝ) ^ 3 < D) =
            if (p : ℝ) ^ 3 < D then
              insert p ((oddProd (p - 1)).primeFactors.filter (fun q ↦ b₀ < q ∧ (q : ℝ) ^ 3 < D))
            else
              (oddProd (p - 1)).primeFactors.filter (fun q ↦ b₀ < q ∧ (q : ℝ) ^ 3 < D) := by
        split_ifs with h3
        · ext q; simp only [Finset.mem_filter, Finset.mem_insert, mem_primeFactors_oddProd]
          constructor
          · rintro ⟨⟨hqP, hq3, hqb⟩, hq0, hqD⟩
            have hqp : q ≤ p := Finset.le_max' _ q (mem_primeFactors_oddProd.mpr ⟨hqP, hq3, hqb⟩)
            rcases eq_or_lt_of_le hqp with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨⟨hqP, hq3, by omega⟩, hq0, hqD⟩
          · rintro (rfl | ⟨⟨hqP, hq3, hqp⟩, hq0, hqD⟩)
            · exact ⟨mem_primeFactors_oddProd.mp hp_mem, hp_gt, h3⟩
            · exact ⟨⟨hqP, hq3, by omega⟩, hq0, hqD⟩
        · ext q; simp only [Finset.mem_filter, mem_primeFactors_oddProd]
          constructor
          · rintro ⟨⟨hqP, hq3, hqb⟩, hq0, hqD⟩
            have hqp : q ≤ p := Finset.le_max' _ q (mem_primeFactors_oddProd.mpr ⟨hqP, hq3, hqb⟩)
            have hne_qp : q ≠ p := fun heq ↦ h3 (heq ▸ hqD)
            exact ⟨⟨hqP, hq3, by omega⟩, hq0, hqD⟩
          · rintro ⟨⟨hqP, hq3, hqp⟩, hq0, hqD⟩
            exact ⟨⟨hqP, hq3, by omega⟩, hq0, hqD⟩
      have hp_nmem3 : p ∉ (oddProd (p - 1)).primeFactors.filter (fun q ↦ b₀ < q ∧ (q : ℝ) ^ 3 < D) :=
        fun h ↦ hp_nmem (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩)
      constructor
      · rw [hstep.1, hih.1, hflt3_eq]
        split_ifs with h3
        · rw [Finset.sum_insert hp_nmem3]; ring
        · ring
      · rw [hstep.2, hih.2, hflt_eq, Finset.sum_insert hp_nmem]; ring
    · have heq_pf : (oddProd b).primeFactors = (oddProd b₀).primeFactors := by
        ext q; simp only [mem_primeFactors_oddProd]
        constructor
        · rintro ⟨hqP, hq3, hqb⟩
          refine ⟨hqP, hq3, ?_⟩
          by_contra hlt
          exact hne ⟨q, Finset.mem_filter.mpr ⟨mem_primeFactors_oddProd.mpr ⟨hqP, hq3, hqb⟩, by omega⟩⟩
        · rintro ⟨hqP, hq3, hqb₀⟩; exact ⟨hqP, hq3, hqb₀.trans hb₀⟩
      have heq_P : oddProd b = oddProd b₀ := by
        rw [← Nat.prod_primeFactors_of_squarefree (oddProd_squarefree b),
            ← Nat.prod_primeFactors_of_squarefree (oddProd_squarefree b₀), heq_pf]
      have hemp1 : (oddProd b).primeFactors.filter (fun p ↦ b₀ < p) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hne
      have hemp2 : (oddProd b).primeFactors.filter (fun p ↦ b₀ < p ∧ (p : ℝ) ^ 3 < D) = ∅ :=
        Finset.subset_empty.mp (hemp1 ▸ fun x hx ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩)
      rw [hemp1, hemp2, heq_P]; simp

/-! ### 3. Bucket Telescoping, Beta-Sieve Base Case, and Main Linear-Sieve Bounds -/

private lemma Fbar_bounds {s : ℝ} (hs : 1 ≤ s) : 1 ≤ Fbar s ∧ Fbar s ≤ A_bar := by
  constructor
  · have h22 := Fbar_antitone hs (le_max_right s 22 |>.trans' (by norm_num)) (le_max_left s 22)
    rw [Fbar_tail (le_max_right s 22)] at h22
    have hnn : 0 ≤ d22_bar * Real.exp (-(max s 22 - 22) / 2) := by
      unfold d22_bar d4_bar; positivity
    linarith
  · have h1 := Fbar_antitone (le_rfl : (1 : ℝ) ≤ 1) hs hs
    rw [Fbar_eq_A_bar_div (s := 1) (by norm_num), div_one] at h1
    exact h1

private lemma fbar_bounds {s : ℝ} (hs : 2 ≤ s) : -2 ≤ fbar s ∧ fbar s ≤ 1 := by
  constructor
  · have h2 := fbar_monotone (le_rfl : (2 : ℝ) ≤ 2) hs hs
    have hf2 : fbar 2 = C0_bar / 2 := by
      unfold fbar f24; rw [ite_eq_left (by norm_num)]; norm_num [Real.log_one]
    have hlog3 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hC0 : -4 ≤ C0_bar := by
      unfold C0_bar d4_bar A_bar; linarith
    linarith
  · have h22 := fbar_monotone hs (le_max_right s 22 |>.trans' (by norm_num)) (le_max_left s 22)
    rw [fbar_tail (le_max_right s 22)] at h22
    have hnn : 0 ≤ d22_bar * Real.exp (-(max s 22 - 22) / 2) := by
      unfold d22_bar d4_bar; positivity
    linarith

private lemma oddDensity_pred_le_two_mul {b : ℕ} (hb : 3 ≤ b) :
    oddDensity (b - 1) ≤ 2 * oddDensity b := by
  by_cases hmem : b ∈ (oddProd b).primeFactors
  · have hstep := oddDensity_telescope (a := b - 1) (b := b) (by omega)
    have hflt : (oddProd b).primeFactors.filter (fun p ↦ b - 1 < p) = {b} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_singleton, mem_primeFactors_oddProd]
      constructor
      · rintro ⟨⟨_, _, hpb⟩, hgt⟩; omega
      · rintro rfl; exact ⟨mem_primeFactors_oddProd.mp hmem, by omega⟩
    rw [hflt, Finset.sum_singleton] at hstep
    have hbP := Nat.prime_of_mem_primeFactors hmem
    have htot : (2 : ℝ) ≤ (b.totient : ℝ) := by
      rw [Nat.totient_prime hbP, Nat.cast_sub hbP.one_le, Nat.cast_one]
      have : (3 : ℝ) ≤ b := by exact_mod_cast hb
      linarith
    have hinv : 1 / (b.totient : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) htot
    have hnn := (oddDensity_pos (b - 1)).le
    have : (1 / (b.totient : ℝ)) * oddDensity (b - 1) ≤ (1 / 2) * oddDensity (b - 1) :=
      mul_le_mul_of_nonneg_right hinv hnn
    linarith
  · have hpf : (oddProd b).primeFactors = (oddProd (b - 1)).primeFactors := by
      ext p; simp only [mem_primeFactors_oddProd]
      constructor
      · rintro ⟨hpP, hp3, hpb⟩
        have hne : p ≠ b := fun h ↦ hmem (mem_primeFactors_oddProd.mpr ⟨h ▸ hpP, h ▸ hp3, le_rfl⟩)
        exact ⟨hpP, hp3, by omega⟩
      · rintro ⟨hpP, hp3, hpb⟩; exact ⟨hpP, hp3, by omega⟩
    have heq : oddDensity b = oddDensity (b - 1) := by
      rw [oddDensity_eq_prod_totient b, oddDensity_eq_prod_totient (b - 1), hpf]
    linarith [oddDensity_pos (b - 1)]

private lemma abs_linSum_le_oddProd (S₀ : ℝ) (upper : Bool) (b : ℕ) (D : ℝ) :
    |linSum S₀ upper (oddProd b) D| ≤ (oddProd b : ℝ) := by
  unfold linSum
  calc |∑ d ∈ (oddProd b).divisors, linWeight S₀ upper (oddProd b) D d * (1 / (d.totient : ℝ))|
      ≤ ∑ d ∈ (oddProd b).divisors, |linWeight S₀ upper (oddProd b) D d * (1 / (d.totient : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ (oddProd b).divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rw [abs_mul]
        have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
        have htot1 : (1 : ℝ) ≤ (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd0
        have hinv : |1 / (d.totient : ℝ)| ≤ 1 := by
          rw [abs_of_pos (by positivity), div_le_one (by linarith)]; exact htot1
        have hw := abs_linWeight_le_one S₀ _ upper (oddProd b) D d rfl
        calc |linWeight S₀ upper (oddProd b) D d| * |1 / (d.totient : ℝ)|
            ≤ 1 * 1 := mul_le_mul hw hinv (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = ((oddProd b).divisors.card : ℝ) := by simp
    _ ≤ (oddProd b : ℝ) := by
        exact_mod_cast (Finset.card_le_card (show (oddProd b).divisors ⊆ Finset.Icc 1 (oddProd b) from
          fun d hd ↦ Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
            Nat.le_of_dvd (oddProd_pos b) (Nat.dvd_of_mem_divisors hd)⟩)).trans (by simp)

private lemma oddProd_mono {a b : ℕ} (hab : a ≤ b) : oddProd a ≤ oddProd b := by
  have hsub : (oddProd a).primeFactors ⊆ (oddProd b).primeFactors := fun p hp ↦ by
    rcases mem_primeFactors_oddProd.mp hp with ⟨hpP, hp3, hpa⟩
    exact mem_primeFactors_oddProd.mpr ⟨hpP, hp3, hpa.trans hab⟩
  have hdvd : oddProd a ∣ oddProd b := by
    rw [← Nat.prod_primeFactors_of_squarefree (oddProd_squarefree a),
        ← Nat.prod_primeFactors_of_squarefree (oddProd_squarefree b)]
    exact Finset.prod_dvd_prod_of_subset _ _ id hsub
  exact Nat.le_of_dvd (oddProd_pos b) hdvd

private lemma oddDensity_mertens_rpow {C_M D u : ℝ}
    (hM : ∀ x : ℝ, 3 ≤ x → |oddDensity ⌊x⌋₊ - cOdd / Real.log x| ≤ C_M / (Real.log x) ^ 2)
    (hD : 1 < D) (hu : 0 < u) (hx3 : 3 ≤ D ^ (1 / u)) :
    |oddDensity ⌊D ^ (1 / u)⌋₊ - cOdd * u / Real.log D| ≤ C_M * u ^ 2 / (Real.log D) ^ 2 := by
  have h1 := hM (D ^ (1 / u)) hx3
  have hlog : Real.log (D ^ (1 / u)) = Real.log D / u := by
    rw [Real.log_rpow (by linarith)]; ring
  rw [hlog] at h1
  have hLne : Real.log D ≠ 0 := (Real.log_pos hD).ne'
  have heq1 : cOdd / (Real.log D / u) = cOdd * u / Real.log D := by field_simp [hLne, hu.ne']
  have heq2 : C_M / (Real.log D / u) ^ 2 = C_M * u ^ 2 / (Real.log D) ^ 2 := by
    field_simp [hLne, hu.ne']
  rwa [heq1, heq2] at h1

private lemma log_ratio_rpow_le {D p s₀ c : ℝ} (hD : 1 < D) (hp : 1 < p) (hs₀ : 1 < s₀)
    (hsp : s₀ ≤ Real.log D / Real.log p) (hc0 : 0 ≤ c) (hc : s₀ / (s₀ - 1) ≤ c ^ 10) :
    (Real.log D / Real.log (D / p)) ^ (1 / 10 : ℝ) ≤ c := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogp : 0 < Real.log p := Real.log_pos hp
  have hDp_pos : 0 < Real.log (D / p) := by
    rw [Real.log_div (by linarith) (by linarith)]
    have : Real.log p < Real.log D := by
      have h1 := (le_div_iff₀ hlogp).mp hsp
      nlinarith
    linarith
  have hDp_sub : 0 < Real.log D - Real.log p := by
    rwa [Real.log_div (by linarith) (by linarith)] at hDp_pos
  have hrat_le : Real.log D / Real.log (D / p) ≤ s₀ / (s₀ - 1) := by
    rw [Real.log_div (by linarith) (by linarith), div_le_div_iff₀ hDp_sub (by linarith)]
    have h1 := (le_div_iff₀ hlogp).mp hsp
    nlinarith
  have h10 : ((Real.log D / Real.log (D / p)) ^ (1 / 10 : ℝ)) ^ (10 : ℕ) ≤ c ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hlogD.le hDp_pos.le)]
    norm_num
    exact hrat_le.trans hc
  exact le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) hc0 h10

private lemma bucket_disjoint_union {D u₀ u₁ : ℝ} {M : ℕ} (hM : 1 ≤ M) (hD : 1 < D)
    (hu₀ : 0 < u₀) (hu : u₀ ≤ u₁) :
    let Δ := (u₁ - u₀) / (M : ℝ)
    let u : ℕ → ℝ := fun k ↦ u₀ + (k : ℝ) * Δ
    let b : ℕ → ℕ := fun k ↦ ⌊D ^ (1 / u k)⌋₊
    (oddProd (b 0)).primeFactors.filter (fun p ↦ b M < p) =
      (Finset.range M).biUnion (fun k ↦ (oddProd (b k)).primeFactors.filter (fun p ↦ b (k + 1) < p)) ∧
    Set.PairwiseDisjoint (↑(Finset.range M) : Set ℕ)
      (fun k ↦ (oddProd (b k)).primeFactors.filter (fun p ↦ b (k + 1) < p)) := by
  intro Δ u b
  have hΔ : 0 ≤ Δ := div_nonneg (by linarith) (Nat.cast_nonneg M)
  have hu_pos : ∀ k, 0 < u k := fun k ↦ by dsimp only [u]; positivity
  have hb_anti : Antitone b := fun i j hij ↦ by
    apply Nat.floor_mono
    refine Real.rpow_le_rpow_of_exponent_le hD.le ?_
    refine one_div_le_one_div_of_le (hu_pos i) ?_
    dsimp only [u]
    have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    nlinarith
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range M) : Set ℕ)
      (fun k ↦ (oddProd (b k)).primeFactors.filter (fun p ↦ b (k + 1) < p)) := by
    intro i _ j _ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    have h1 := Finset.mem_filter.mp hp1
    have h2 := Finset.mem_filter.mp hp2
    have hpi := (mem_primeFactors_oddProd.mp h1.1).2.2
    have hpj := (mem_primeFactors_oddProd.mp h2.1).2.2
    rcases lt_or_gt_of_ne hne with hij | hji
    · have : b j ≤ b (i + 1) := hb_anti (Nat.succ_le_of_lt hij)
      omega
    · have : b i ≤ b (j + 1) := hb_anti (Nat.succ_le_of_lt hji)
      omega
  refine ⟨?_, hdisj⟩
  ext p
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_primeFactors_oddProd]
  constructor
  · rintro ⟨⟨hpP, hp3, hpb0⟩, hpbM⟩
    have hex : ∃ k ≤ M, b k < p := ⟨M, le_rfl, hpbM⟩
    let k₁ := Nat.find hex
    have hk₁_spec : k₁ ≤ M ∧ b k₁ < p := Nat.find_spec hex
    have hk₁_ne0 : k₁ ≠ 0 := fun h0 ↦ by
      have := hk₁_spec.2; rw [h0] at this; omega
    refine ⟨k₁ - 1, by omega, ⟨hpP, hp3, ?_⟩, ?_⟩
    · have hmin := Nat.find_min hex (show k₁ - 1 < k₁ by omega)
      push Not at hmin
      exact hmin (by omega)
    · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk₁_ne0)]; exact hk₁_spec.2
  · rintro ⟨k, hkM, ⟨hpP, hp3, hpbk⟩, hpbk1⟩
    exact ⟨⟨hpP, hp3, hpbk.trans (hb_anti (Nat.zero_le k))⟩,
      lt_of_le_of_lt (hb_anti (Nat.succ_le_of_lt hkM)) hpbk1⟩

private lemma bucket_sum_antitone_le {C_M S₀ D u₀ u₁ Bφ : ℝ} {M : ℕ} {φ : ℝ → ℝ}
    (hM_ert : ∀ x : ℝ, 3 ≤ x → |oddDensity ⌊x⌋₊ - cOdd / Real.log x| ≤ C_M / (Real.log x) ^ 2)
    (hCM : 0 < C_M) (hM : 1 ≤ M) (hD : 1 < D) (hu₀ : 1 ≤ u₀) (hu : u₀ ≤ u₁) (hu₁ : u₁ ≤ S₀)
    (hx3 : 3 ≤ D ^ (1 / u₁)) (hanti : AntitoneOn φ (Set.Icc u₀ u₁))
    (hBφ : ∀ t ∈ Set.Icc u₀ u₁, |φ t| ≤ Bφ) :
    let Δ := (u₁ - u₀) / (M : ℝ)
    let u : ℕ → ℝ := fun k ↦ u₀ + (k : ℝ) * Δ
    let b : ℕ → ℕ := fun k ↦ ⌊D ^ (1 / u k)⌋₊
    (∑ p ∈ (oddProd (b 0)).primeFactors.filter (fun p ↦ b M < p),
        (1 / (p.totient : ℝ)) * oddDensity (p - 1) * φ (Real.log D / Real.log p)) ≤
      (cOdd / Real.log D) * (∑ k ∈ Finset.range M, Δ * φ (u k)) +
        (2 * C_M * Bφ * (M : ℝ) * S₀ ^ 2) / (Real.log D) ^ 2 := by
  intro Δ u b
  have hΔ : 0 ≤ Δ := div_nonneg (by linarith) (Nat.cast_nonneg M)
  have hBφ_nn : 0 ≤ Bφ := (abs_nonneg (φ u₀)).trans (hBφ u₀ ⟨le_rfl, hu⟩)
  have hu_mem : ∀ k ≤ M, u k ∈ Set.Icc u₀ u₁ := fun k hk ↦ by
    dsimp only [u, Δ]
    have hk' : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    refine ⟨by nlinarith, ?_⟩
    have : (k : ℝ) * ((u₁ - u₀) / (M : ℝ)) ≤ (M : ℝ) * ((u₁ - u₀) / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right hk' hΔ
    rw [mul_div_cancel₀ _ hMpos.ne'] at this; linarith
  have hx3_k : ∀ k ≤ M, 3 ≤ D ^ (1 / u k) := fun k hk ↦ by
    refine hx3.trans (Real.rpow_le_rpow_of_exponent_le hD.le ?_)
    exact one_div_le_one_div_of_le (by linarith [(hu_mem k hk).1]) (hu_mem k hk).2
  obtain ⟨hunion, hdisj⟩ := bucket_disjoint_union hM hD (by linarith) hu
  rw [hunion, Finset.sum_biUnion hdisj]
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD
  have hstep : ∀ k ∈ Finset.range M,
      (∑ p ∈ (oddProd (b k)).primeFactors.filter (fun p ↦ b (k + 1) < p),
          (1 / (p.totient : ℝ)) * oddDensity (p - 1) * φ (Real.log D / Real.log p)) ≤
        (cOdd / Real.log D) * (Δ * φ (u k)) +
          (2 * C_M * Bφ * S₀ ^ 2) / (Real.log D) ^ 2 := fun k hk ↦ by
    have hkM : k < M := Finset.mem_range.mp hk
    have huk : u k ∈ Set.Icc u₀ u₁ := hu_mem k hkM.le
    have huk1 : u (k + 1) ∈ Set.Icc u₀ u₁ := hu_mem (k + 1) hkM
    have hbk_le : b (k + 1) ≤ b k := by
      apply Nat.floor_mono
      refine Real.rpow_le_rpow_of_exponent_le hD.le ?_
      refine one_div_le_one_div_of_le (by linarith [huk.1]) ?_
      dsimp only [u]; push_cast; linarith
    have hpt : ∀ p ∈ (oddProd (b k)).primeFactors.filter (fun p ↦ b (k + 1) < p),
        (1 / (p.totient : ℝ)) * oddDensity (p - 1) * φ (Real.log D / Real.log p) ≤
          (1 / (p.totient : ℝ)) * oddDensity (p - 1) * φ (u k) := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpP, hgt⟩
      rcases mem_primeFactors_oddProd.mp hpP with ⟨_, hp3, hple⟩
      have hp_pos : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_pos
      have hple_r : (p : ℝ) ≤ D ^ (1 / u k) :=
        (by exact_mod_cast hple : (p : ℝ) ≤ (b k : ℝ)).trans (Nat.floor_le (by positivity))
      have hgt_r : D ^ (1 / u (k + 1)) < (p : ℝ) :=
        Nat.lt_of_floor_lt hgt
      have hsp_lo : u k ≤ Real.log D / Real.log (p : ℝ) := by
        have h1 := Real.log_le_log (by linarith) hple_r
        rw [Real.log_rpow (by linarith)] at h1
        rw [le_div_iff₀ hlogp_pos]
        have hu_pos : 0 < u k := by linarith [huk.1]
        have := mul_le_mul_of_nonneg_left h1 hu_pos.le
        rw [show u k * (1 / u k * Real.log D) = Real.log D by field_simp [hu_pos.ne']] at this
        linarith
      have hsp_hi : Real.log D / Real.log (p : ℝ) < u (k + 1) := by
        have h1 := Real.log_lt_log (by positivity) hgt_r
        rw [Real.log_rpow (by linarith)] at h1
        rw [div_lt_iff₀ hlogp_pos]
        have hu1_pos : 0 < u (k + 1) := by linarith [huk1.1]
        have := mul_lt_mul_of_pos_left h1 hu1_pos
        rw [show u (k + 1) * (1 / u (k + 1) * Real.log D) = Real.log D by field_simp [hu1_pos.ne']] at this
        linarith
      have hφ_le := hanti huk ⟨huk.1.trans hsp_lo, hsp_hi.le.trans huk1.2⟩ hsp_lo
      have hnn : 0 ≤ (1 / (p.totient : ℝ)) * oddDensity (p - 1) :=
        mul_nonneg (by positivity) (oddDensity_pos _).le
      exact mul_le_mul_of_nonneg_left hφ_le hnn
    calc (∑ p ∈ (oddProd (b k)).primeFactors.filter (fun p ↦ b (k + 1) < p),
            (1 / (p.totient : ℝ)) * oddDensity (p - 1) * φ (Real.log D / Real.log p))
        ≤ ∑ p ∈ (oddProd (b k)).primeFactors.filter (fun p ↦ b (k + 1) < p),
            (1 / (p.totient : ℝ)) * oddDensity (p - 1) * φ (u k) := Finset.sum_le_sum hpt
      _ = (oddDensity (b (k + 1)) - oddDensity (b k)) * φ (u k) := by
          rw [← Finset.sum_mul, oddDensity_telescope hbk_le]
      _ ≤ (cOdd / Real.log D) * (Δ * φ (u k)) + (2 * C_M * Bφ * S₀ ^ 2) / (Real.log D) ^ 2 := by
          have hm1 := oddDensity_mertens_rpow hM_ert hD (by linarith [huk1.1]) (hx3_k (k + 1) hkM)
          have hm0 := oddDensity_mertens_rpow hM_ert hD (by linarith [huk.1]) (hx3_k k hkM.le)
          have hdiff_u : u (k + 1) - u k = Δ := by dsimp only [u]; push_cast; ring
          have hdiff_abs : |(oddDensity (b (k + 1)) - oddDensity (b k)) - cOdd * Δ / Real.log D| ≤
              2 * C_M * S₀ ^ 2 / (Real.log D) ^ 2 := by
            have hrew : (oddDensity (b (k + 1)) - oddDensity (b k)) - cOdd * Δ / Real.log D =
                (oddDensity (b (k + 1)) - cOdd * u (k + 1) / Real.log D) -
                  (oddDensity (b k) - cOdd * u k / Real.log D) := by rw [← hdiff_u]; ring
            rw [hrew]
            have hsq1 : (u (k + 1)) ^ 2 ≤ S₀ ^ 2 :=
              sq_le_sq' (by linarith [huk1.1, hu₁]) (huk1.2.trans hu₁)
            have hsq0 : (u k) ^ 2 ≤ S₀ ^ 2 :=
              sq_le_sq' (by linarith [huk.1, hu₁]) (huk.2.trans hu₁)
            calc |(oddDensity (b (k + 1)) - cOdd * u (k + 1) / Real.log D) -
                    (oddDensity (b k) - cOdd * u k / Real.log D)|
                ≤ |oddDensity (b (k + 1)) - cOdd * u (k + 1) / Real.log D| +
                    |oddDensity (b k) - cOdd * u k / Real.log D| := abs_sub _ _
              _ ≤ C_M * (u (k + 1)) ^ 2 / (Real.log D) ^ 2 + C_M * (u k) ^ 2 / (Real.log D) ^ 2 :=
                  add_le_add hm1 hm0
              _ ≤ C_M * S₀ ^ 2 / (Real.log D) ^ 2 + C_M * S₀ ^ 2 / (Real.log D) ^ 2 := by gcongr
              _ = 2 * C_M * S₀ ^ 2 / (Real.log D) ^ 2 := by ring
          have hmul_err : |((oddDensity (b (k + 1)) - oddDensity (b k)) - cOdd * Δ / Real.log D) * φ (u k)| ≤
              2 * C_M * Bφ * S₀ ^ 2 / (Real.log D) ^ 2 := by
            rw [abs_mul]
            calc |(oddDensity (b (k + 1)) - oddDensity (b k)) - cOdd * Δ / Real.log D| * |φ (u k)|
                ≤ (2 * C_M * S₀ ^ 2 / (Real.log D) ^ 2) * Bφ :=
                  mul_le_mul hdiff_abs (hBφ (u k) huk) (abs_nonneg _) (by positivity)
              _ = 2 * C_M * Bφ * S₀ ^ 2 / (Real.log D) ^ 2 := by ring
          linarith [(abs_le.mp hmul_err).2,
            show (cOdd / Real.log D) * (Δ * φ (u k)) = cOdd * Δ / Real.log D * φ (u k) by ring]
  calc (∑ k ∈ Finset.range M,
          ∑ p ∈ (oddProd (b k)).primeFactors.filter (fun p ↦ b (k + 1) < p),
            (1 / (p.totient : ℝ)) * oddDensity (p - 1) * φ (Real.log D / Real.log p))
      ≤ ∑ k ∈ Finset.range M,
          ((cOdd / Real.log D) * (Δ * φ (u k)) + (2 * C_M * Bφ * S₀ ^ 2) / (Real.log D) ^ 2) :=
        Finset.sum_le_sum hstep
    _ = (cOdd / Real.log D) * (∑ k ∈ Finset.range M, Δ * φ (u k)) +
          (2 * C_M * Bφ * (M : ℝ) * S₀ ^ 2) / (Real.log D) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        ring

private lemma bucket_sum_monotone_ge {C_M S₀ D u₀ u₁ Bφ : ℝ} {M : ℕ} {φ : ℝ → ℝ}
    (hM_ert : ∀ x : ℝ, 3 ≤ x → |oddDensity ⌊x⌋₊ - cOdd / Real.log x| ≤ C_M / (Real.log x) ^ 2)
    (hCM : 0 < C_M) (hM : 1 ≤ M) (hD : 1 < D) (hu₀ : 1 ≤ u₀) (hu : u₀ ≤ u₁) (hu₁ : u₁ ≤ S₀)
    (hx3 : 3 ≤ D ^ (1 / u₁)) (hmono : MonotoneOn φ (Set.Icc u₀ u₁))
    (hBφ : ∀ t ∈ Set.Icc u₀ u₁, |φ t| ≤ Bφ) :
    let Δ := (u₁ - u₀) / (M : ℝ)
    let u : ℕ → ℝ := fun k ↦ u₀ + (k : ℝ) * Δ
    let b : ℕ → ℕ := fun k ↦ ⌊D ^ (1 / u k)⌋₊
    (cOdd / Real.log D) * (∑ k ∈ Finset.range M, Δ * φ (u k)) -
        (2 * C_M * Bφ * (M : ℝ) * S₀ ^ 2) / (Real.log D) ^ 2 ≤
      ∑ p ∈ (oddProd (b 0)).primeFactors.filter (fun p ↦ b M < p),
        (1 / (p.totient : ℝ)) * oddDensity (p - 1) * φ (Real.log D / Real.log p) := by
  have hanti : AntitoneOn (fun t ↦ -φ t) (Set.Icc u₀ u₁) :=
    fun x hx y hy hxy ↦ neg_le_neg (hmono hx hy hxy)
  have hB : ∀ t ∈ Set.Icc u₀ u₁, |-φ t| ≤ Bφ := fun t ht ↦ by rw [abs_neg]; exact hBφ t ht
  have h := bucket_sum_antitone_le hM_ert hCM hM hD hu₀ hu hu₁ hx3 hanti hB
  simp only [mul_neg, Finset.sum_neg_distrib] at h
  linarith

private lemma sum_mul_fbar_ge {u₀ u₁ : ℝ} {M : ℕ} (hM : 1 ≤ M) (hu₀ : 3 ≤ u₀) (hu : u₀ ≤ u₁) :
    let Δ := (u₁ - u₀) / (M : ℝ)
    let u : ℕ → ℝ := fun k ↦ u₀ + (k : ℝ) * Δ
    u₁ * Fbar u₁ - u₀ * Fbar u₀ - 3 * Δ ≤ ∑ k ∈ Finset.range M, Δ * fbar (u k - 1) := by
  intro Δ u
  have hΔ : 0 ≤ Δ := div_nonneg (by linarith) (Nat.cast_nonneg M)
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have huM : u M = u₁ := by dsimp only [u, Δ]; field_simp [hMne]; ring
  have hu0 : u 0 = u₀ := by dsimp only [u]; simp
  have hstep : ∀ k ∈ Finset.range M,
      (u (k + 1) * Fbar (u (k + 1)) - u k * Fbar (u k)) -
        Δ * (fbar (u (k + 1) - 1) - fbar (u k - 1)) ≤ Δ * fbar (u k - 1) := fun k _ ↦ by
    have hdiff : u (k + 1) - u k = Δ := by dsimp only [u]; push_cast; ring
    have hle := mul_Fbar_sub_le (u := u k) (v := u (k + 1))
      (by dsimp only [u]; nlinarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
    rw [hdiff] at hle; linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k ↦ u k * Fbar (u k)),
    ← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ fbar (u k - 1)), huM, hu0] at hsum
  have hb1 := (fbar_bounds (by linarith : 2 ≤ u₁ - 1)).2
  have hb0 := (fbar_bounds (by linarith : 2 ≤ u₀ - 1)).1
  have h3 : fbar (u₁ - 1) - fbar (u₀ - 1) ≤ 3 := by linarith
  nlinarith

private lemma sum_mul_Fbar_le {u₀ u₁ : ℝ} {M : ℕ} (hM : 1 ≤ M) (hu₀ : 2 ≤ u₀) (hu : u₀ ≤ u₁) :
    let Δ := (u₁ - u₀) / (M : ℝ)
    let u : ℕ → ℝ := fun k ↦ u₀ + (k : ℝ) * Δ
    (∑ k ∈ Finset.range M, Δ * Fbar (u k - 1)) ≤ u₁ * fbar u₁ - u₀ * fbar u₀ + A_bar * Δ := by
  intro Δ u
  have hΔ : 0 ≤ Δ := div_nonneg (by linarith) (Nat.cast_nonneg M)
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have huM : u M = u₁ := by dsimp only [u, Δ]; field_simp [hMne]; ring
  have hu0 : u 0 = u₀ := by dsimp only [u]; simp
  have hstep : ∀ k ∈ Finset.range M,
      Δ * Fbar (u k - 1) ≤
        (u (k + 1) * fbar (u (k + 1)) - u k * fbar (u k)) +
          Δ * (Fbar (u k - 1) - Fbar (u (k + 1) - 1)) := fun k _ ↦ by
    have hdiff : u (k + 1) - u k = Δ := by dsimp only [u]; push_cast; ring
    have hge := mul_fbar_sub_ge (u := u k) (v := u (k + 1))
      (by dsimp only [u]; nlinarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
    rw [hdiff] at hge; linarith
  have hsum := Finset.sum_le_sum hstep
  have htel1 : (∑ k ∈ Finset.range M, (u (k + 1) * fbar (u (k + 1)) - u k * fbar (u k))) =
      u₁ * fbar u₁ - u₀ * fbar u₀ := by
    rw [Finset.sum_range_sub (fun k ↦ u k * fbar (u k)), huM, hu0]
  have htel2 : (∑ k ∈ Finset.range M, Δ * (Fbar (u k - 1) - Fbar (u (k + 1) - 1))) =
      Δ * (Fbar (u₀ - 1) - Fbar (u₁ - 1)) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ Fbar (u k - 1)), huM, hu0]
  rw [Finset.sum_add_distrib, htel1, htel2] at hsum
  have hb0 := (Fbar_bounds (by linarith : 1 ≤ u₀ - 1)).2
  have hb1 := (Fbar_bounds (by linarith : 1 ≤ u₁ - 1)).1
  have hA : Fbar (u₀ - 1) - Fbar (u₁ - 1) ≤ A_bar := by linarith
  nlinarith

private lemma sum_mul_hPlus_23_le {u₀ u₁ : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hu₀ : 2 ≤ u₀) (hu : u₀ ≤ u₁) (hu₁ : u₁ ≤ 3) :
    let Δ := (u₁ - u₀) / (M : ℝ)
    let u : ℕ → ℝ := fun k ↦ u₀ + (k : ℝ) * Δ
    (∑ k ∈ Finset.range M, Δ * hPlus (u k - 1)) ≤
      (1 + Δ) * (305 / 100) * (Real.log (u₁ - 1) - Real.log (u₀ - 1)) := by
  intro Δ u
  have hΔ : 0 ≤ Δ := div_nonneg (by linarith) (Nat.cast_nonneg M)
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have huM : u M = u₁ := by dsimp only [u, Δ]; field_simp [hMne]; ring
  have hu0 : u 0 = u₀ := by dsimp only [u]; simp
  have hstep : ∀ k ∈ Finset.range M,
      Δ * hPlus (u k - 1) ≤
        (1 + Δ) * (305 / 100) * (Real.log (u (k + 1) - 1) - Real.log (u k - 1)) := fun k hk ↦ by
    have hkM : k < M := Finset.mem_range.mp hk
    have huk_ge : 2 ≤ u k := by dsimp only [u]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have huk1_le : u (k + 1) ≤ u₁ := by
      dsimp only [u, Δ]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
      have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      have := mul_le_mul_of_nonneg_right hk1 hΔ
      rw [mul_div_cancel₀ _ hMpos.ne'] at this; linarith
    have hdiff : u (k + 1) - u k = Δ := by dsimp only [u]; push_cast; ring
    have hlt3 : u k - 1 < 3 := by linarith
    unfold hPlus; rw [ite_eq_left hlt3]
    have hlog_ge : Δ / (u (k + 1) - 1) ≤ Real.log (u (k + 1) - 1) - Real.log (u k - 1) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (u k - 1) / (u (k + 1) - 1) by
        exact div_pos (by linarith) (by linarith))
      rw [Real.log_div (by linarith) (by linarith)] at h1
      have heq : (u k - 1) / (u (k + 1) - 1) - 1 = -(Δ / (u (k + 1) - 1)) := by
        field_simp [show u (k + 1) - 1 ≠ 0 by linarith]; linarith
      rw [heq] at h1; linarith
    have hinv_le : 1 / (u k - 1) ≤ (1 + Δ) / (u (k + 1) - 1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have : u (k + 1) - 1 = (u k - 1) + Δ := by linarith
      rw [this]; nlinarith
    have hcomb : Δ / (u k - 1) ≤ (1 + Δ) * (Real.log (u (k + 1) - 1) - Real.log (u k - 1)) := by
      have h1 : Δ / (u k - 1) ≤ (1 + Δ) * (Δ / (u (k + 1) - 1)) := by
        have := mul_le_mul_of_nonneg_left hinv_le hΔ
        linarith [show Δ * (1 / (u k - 1)) = Δ / (u k - 1) by ring,
          show Δ * ((1 + Δ) / (u (k + 1) - 1)) = (1 + Δ) * (Δ / (u (k + 1) - 1)) by ring]
      exact h1.trans (mul_le_mul_of_nonneg_left hlog_ge (by linarith))
    have hrew : Δ * (305 / (100 * (u k - 1))) = (305 / 100) * (Δ / (u k - 1)) := by
      have hne : u k - 1 ≠ 0 := by linarith
      field_simp [hne]
    rw [hrew]; linarith
  calc (∑ k ∈ Finset.range M, Δ * hPlus (u k - 1))
      ≤ ∑ k ∈ Finset.range M,
          (1 + Δ) * (305 / 100) * (Real.log (u (k + 1) - 1) - Real.log (u k - 1)) :=
        Finset.sum_le_sum hstep
    _ = (1 + Δ) * (305 / 100) * (Real.log (u₁ - 1) - Real.log (u₀ - 1)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ Real.log (u k - 1)), huM, hu0]

private lemma sum_mul_hMinus_34_le {u₀ u₁ : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hu₀ : 3 ≤ u₀) (hu : u₀ ≤ u₁) (hu₁ : u₁ ≤ 4) :
    let Δ := (u₁ - u₀) / (M : ℝ)
    let u : ℕ → ℝ := fun k ↦ u₀ + (k : ℝ) * Δ
    (∑ k ∈ Finset.range M, Δ * hMinus (u k - 1)) ≤ intUH u₀ - intUH u₁ + 4 * Δ := by
  intro Δ u
  have hΔ : 0 ≤ Δ := div_nonneg (by linarith) (Nat.cast_nonneg M)
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have huM : u M = u₁ := by dsimp only [u, Δ]; field_simp [hMne]; ring
  have hu0 : u 0 = u₀ := by dsimp only [u]; simp
  have hstep : ∀ k ∈ Finset.range M,
      Δ * hMinus (u k - 1) ≤
        (intUH (u k) - intUH (u (k + 1))) + Δ * (hMinus (u k - 1) - hMinus (u (k + 1) - 1)) :=
    fun k hk ↦ by
      have hkM : k < M := Finset.mem_range.mp hk
      have huk_ge : 3 ≤ u k := by dsimp only [u]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have huk1_le : u (k + 1) ≤ 4 := by
        dsimp only [u, Δ]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
        have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
        have := mul_le_mul_of_nonneg_right hk1 hΔ
        rw [mul_div_cancel₀ _ hMpos.ne'] at this; linarith
      have hdiff : u (k + 1) - u k = Δ := by dsimp only [u]; push_cast; ring
      have h := hMinus_interval_le_intUH huk_ge (by linarith) huk1_le
      rwa [hdiff] at h
  have hsum := Finset.sum_le_sum hstep
  have htel1 : (∑ k ∈ Finset.range M, (intUH (u k) - intUH (u (k + 1)))) = intUH u₀ - intUH u₁ := by
    rw [Finset.sum_range_sub' (fun k ↦ intUH (u k)), huM, hu0]
  have htel2 : (∑ k ∈ Finset.range M, Δ * (hMinus (u k - 1) - hMinus (u (k + 1) - 1))) =
      Δ * (hMinus (u₀ - 1) - hMinus (u₁ - 1)) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ hMinus (u k - 1)), huM, hu0]
  rw [Finset.sum_add_distrib, htel1, htel2] at hsum
  have hh2 : hMinus (u₀ - 1) ≤ 4 := by
    have hm := hMinus_antitone (a := 2) (b := u₀ - 1) (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (by linarith)) (by linarith)
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
    have hval : hMinus 2 ≤ 4 := by
      unfold hMinus; rw [ite_eq_left (by norm_num)]; norm_num; linarith
    exact hm.trans hval
  have hh1 : 0 ≤ hMinus (u₁ - 1) := (hMinus_pos (by linarith)).le
  nlinarith

private lemma sum_mul_hMinus_ge4_le {u₀ u₁ : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hu₀ : 4 ≤ u₀) (hu : u₀ ≤ u₁) :
    let Δ := (u₁ - u₀) / (M : ℝ)
    let u : ℕ → ℝ := fun k ↦ u₀ + (k : ℝ) * Δ
    (∑ k ∈ Finset.range M, Δ * hMinus (u k - 1)) ≤ (1 + Δ) * Real.exp (4 - u₀) := by
  intro Δ u
  have hΔ : 0 ≤ Δ := div_nonneg (by linarith) (Nat.cast_nonneg M)
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have huM : u M = u₁ := by dsimp only [u, Δ]; field_simp [hMne]; ring
  have hu0 : u 0 = u₀ := by dsimp only [u]; simp
  have hstep : ∀ k ∈ Finset.range M,
      Δ * hMinus (u k - 1) ≤ (1 + Δ) * (Real.exp (4 - u k) - Real.exp (4 - u (k + 1))) :=
    fun k _ ↦ by
      have huk_ge : 4 ≤ u k := by dsimp only [u]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiff : u (k + 1) - u k = Δ := by dsimp only [u]; push_cast; ring
      unfold hMinus; rw [ite_eq_right (by linarith), show 3 - (u k - 1) = 4 - u k by ring]
      have h1 : Δ * Real.exp (4 - u (k + 1)) ≤ Real.exp (4 - u k) - Real.exp (4 - u (k + 1)) := by
        have he := Real.add_one_le_exp Δ
        have hmul := mul_le_mul_of_nonneg_right he (Real.exp_pos (4 - u (k + 1))).le
        rw [add_mul, one_mul, ← Real.exp_add, show Δ + (4 - u (k + 1)) = 4 - u k by linarith] at hmul
        linarith
      have h2 : Real.exp (4 - u k) = Real.exp (4 - u (k + 1)) + (Real.exp (4 - u k) - Real.exp (4 - u (k + 1))) := by ring
      nlinarith
  calc (∑ k ∈ Finset.range M, Δ * hMinus (u k - 1))
      ≤ ∑ k ∈ Finset.range M, (1 + Δ) * (Real.exp (4 - u k) - Real.exp (4 - u (k + 1))) :=
        Finset.sum_le_sum hstep
    _ = (1 + Δ) * (Real.exp (4 - u₀) - Real.exp (4 - u₁)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ Real.exp (4 - u k)), huM, hu0]
    _ ≤ (1 + Δ) * Real.exp (4 - u₀) := by
        have : 0 ≤ Real.exp (4 - u₁) := (Real.exp_pos _).le
        nlinarith

private lemma betaSieve_base_bound {K S₀ D : ℝ} (hK : 1 ≤ K)
    (hdim : ∀ b : ℕ, Nat.IsOneSidedSieveDimension (oddProd b) (fun d ↦ 1 / (d.totient : ℝ)) 1 K)
    (hS₀ : max 140 (2 * (10 * Real.log K + 60)) ≤ S₀)
    (upper : Bool) {b : ℕ} (hb : 2 ≤ b) (hD : 2 ≤ D)
    (hs : S₀ ≤ Real.log D / Real.log (b : ℝ)) :
    |linSum S₀ upper (oddProd b) D - oddDensity b| ≤
      d22_bar * Real.exp (-(Real.log D / Real.log (b : ℝ) - 22) / 2) * oddDensity b := by
  set s := Real.log D / Real.log (b : ℝ)
  have hS₀_140 : 140 ≤ S₀ := (le_max_left _ _).trans hS₀
  have hS₀_K : 2 * (10 * Real.log K + 60) ≤ S₀ := (le_max_right _ _).trans hS₀
  by_cases hb3 : b < 3
  · have hb2 : b = 2 := by omega
    subst hb2
    have hP1 : oddProd 2 = 1 := by
      rw [← Nat.prod_primeFactors_of_squarefree (oddProd_squarefree 2)]
      refine Finset.prod_eq_one fun p hp ↦ ?_
      have := (mem_primeFactors_oddProd.mp hp).2; omega
    have hV1 : oddDensity 2 = 1 := by
      rw [oddDensity_eq_prod_totient, hP1]; simp
    have hL1 : linSum S₀ upper (oddProd 2) D = 1 := by
      rw [linSum_eq_betaSieve (fun p hp ↦ by rw [hP1] at hp; simp at hp), hP1]
      simp [Nat.betaSieveWeight, show (1 : ℝ) < D by linarith]
    rw [hL1, hV1, sub_self, abs_zero]
    unfold d22_bar d4_bar; positivity
  · push Not at hb3
    have hbR : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3
    have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
    have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
    have hbase : ∀ p ∈ (oddProd b).primeFactors, (p : ℝ) ^ S₀ ≤ D := fun p hp ↦ by
      have hp_le : (p : ℝ) ≤ (b : ℝ) := by exact_mod_cast (mem_primeFactors_oddProd.mp hp).2.2
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      rw [← Real.exp_log (Real.rpow_pos_of_pos hp_pos S₀), ← Real.exp_log (by linarith : 0 < D)]
      apply Real.exp_le_exp.mpr
      rw [Real.log_rpow hp_pos]
      have h1 : Real.log (p : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log hp_pos hp_le
      have h2 : S₀ * Real.log (b : ℝ) ≤ Real.log D := (le_div_iff₀ hlogb).mp hs
      nlinarith
    rw [linSum_eq_betaSieve hbase]
    set z := D ^ (1 / (s - 1))
    have hs1 : 0 < s - 1 := by linarith
    have hlogz : Real.log z = Real.log D / (s - 1) := by
      dsimp only [z]; rw [Real.log_rpow (by linarith)]; ring
    have hz_pos : 0 < z := by dsimp only [z]; positivity
    have hb_lt_z : (b : ℝ) < z := by
      rw [← Real.exp_log (by linarith : (0 : ℝ) < b), ← Real.exp_log hz_pos]
      apply Real.exp_lt_exp.mpr
      rw [hlogz, lt_div_iff₀ hs1]
      have hs_eq : s * Real.log (b : ℝ) = Real.log D := div_mul_cancel₀ _ hlogb.ne'
      nlinarith
    have hz2 : 2 ≤ z := by linarith
    have hpz : ∀ p ∈ (oddProd b).primeFactors, (p : ℝ) < z := fun p hp ↦
      lt_of_le_of_lt (by exact_mod_cast (mem_primeFactors_oddProd.mp hp).2.2) hb_lt_z
    have hz_pow : z ^ (s - 1) ≤ D := by
      dsimp only [z]; rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hs1.ne', Real.rpow_one]
    have hbeta := Nat.abs_sum_divisors_betaSieveWeight_mul_sub_prod_le upper (oddProd_squarefree b)
      (hdim b) hz2 hpz (by norm_num; linarith) hz_pow
    have h10 : (9 : ℝ) * 1 + 1 = 10 := by norm_num
    rw [h10, mul_one, ← oddDensity_eq_prod_totient b] at hbeta
    refine hbeta.trans (mul_le_mul_of_nonneg_right ?_ (oddDensity_pos b).le)
    -- Show exp (9 - (s - 1)) * K ^ 10 ≤ d22_bar * exp (-(s - 22) / 2)
    have hexp4 : (500 : ℝ) / 13 ≤ Real.exp 4 := by
      have h5 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 6
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h5
      norm_num at h5 ⊢; linarith
    have hd4_ge : Real.exp (-4) ≤ d4_bar := by
      unfold d4_bar
      rw [Real.exp_neg]
      have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 500 / 13) hexp4
      norm_num at h1 ⊢; linarith
    have hK_pow : K ^ (10 : ℕ) = Real.exp (10 * Real.log K) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]; ring_nf
    rw [hK_pow, ← Real.exp_add]
    unfold d22_bar lam_bar
    have h1 : Real.exp (-4) * Real.exp (-(9 / 4) * 18) * Real.exp (-(s - 22) / 2) ≤
        d4_bar * Real.exp (-(9 / 4) * 18) * Real.exp (-(s - 22) / 2) := by gcongr
    refine le_trans ?_ h1
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith

private lemma intUH_four : intUH 4 = 0 := by
  unfold intUH; norm_num

/-- Bundled parameters and asymptotic hypotheses for the large-`D` inductive step (`D ≥ D₀`, `s < S₀`). -/
private structure LargeDData where
  C_M : ℝ
  K : ℝ
  S₀ : ℝ
  C_main : ℝ
  C_err : ℝ
  D : ℝ
  b : ℕ
  hCM : 0 < C_M
  hMert : ∀ x : ℝ, 3 ≤ x → |oddDensity ⌊x⌋₊ - cOdd / Real.log x| ≤ C_M / (Real.log x) ^ 2
  hK : 1 ≤ K
  hdim : ∀ m : ℕ, Nat.IsOneSidedSieveDimension (oddProd m) (fun d ↦ 1 / (d.totient : ℝ)) 1 K
  hS₀_ge : max 140 (2 * (10 * Real.log K + 60)) ≤ S₀
  hCmain_ge : 100 * (A_bar + 4) * (C_M + 1) * (cOdd + 1) * S₀ ^ 3 / cOdd + 100 ≤ C_main
  hCerr_main : 1000 * C_main / Real.exp (3 - S₀) + 100 ≤ C_err
  hb : 2 ≤ b
  hD : 2 ≤ D
  hL100 : 100 ≤ Real.log D
  hL10S : 10 * S₀ ≤ Real.log D
  hLMert : 4000 * C_M * S₀ ^ 2 / cOdd ≤ Real.log D
  hLR : (100000 * (C_M + 1) * (cOdd + 1) * S₀ ^ 3 / (cOdd * Real.exp (3 - S₀))) ^ 2 ≤ Real.log D
  hs_lt : Real.log D / Real.log (b : ℝ) < S₀

namespace LargeDData

private abbrev L (d : LargeDData) : ℝ := Real.log d.D
private abbrev s (d : LargeDData) : ℝ := Real.log d.D / Real.log (d.b : ℝ)
private abbrev M (d : LargeDData) : ℕ := ⌊(Real.log d.D) ^ (1 / 2 : ℝ)⌋₊

private lemma S₀_140 (d : LargeDData) : 140 ≤ d.S₀ := (le_max_left _ _).trans d.hS₀_ge
private lemma S₀_pos (d : LargeDData) : 0 < d.S₀ := by linarith [d.S₀_140]
private lemma eS_pos (d : LargeDData) : 0 < Real.exp (3 - d.S₀) := Real.exp_pos _
private lemma eS_le1 (d : LargeDData) : Real.exp (3 - d.S₀) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith [d.S₀_140])
private lemma L_pos (d : LargeDData) : 0 < d.L := by linarith [d.hL100]
private lemma logb_pos (d : LargeDData) : 0 < Real.log (d.b : ℝ) := by
  have hb : (2 : ℝ) ≤ d.b := by exact_mod_cast d.hb
  exact Real.log_pos (by linarith)
private lemma L10_pos (d : LargeDData) : 0 < d.L ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos d.L_pos _
private lemma Lsq (d : LargeDData) : (d.L ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = d.L := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul d.L_pos.le]; norm_num
private lemma Lhalf_mul (d : LargeDData) : d.L ^ (1 / 2 : ℝ) * d.L ^ (1 / 2 : ℝ) = d.L := by
  rw [← Real.rpow_add d.L_pos]; norm_num
private lemma Lhalf_le_L (d : LargeDData) : d.L ^ (1 / 2 : ℝ) ≤ d.L := by
  have h1 : 1 ≤ d.L := by linarith [d.hL100]
  have := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rwa [Real.rpow_one] at this
private lemma L10_le_Lhalf (d : LargeDData) : d.L ^ (1 / 10 : ℝ) ≤ d.L ^ (1 / 2 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [d.hL100]) (by norm_num)
private lemma Cmain_pos (d : LargeDData) : 0 < d.C_main := by
  have hc := cOdd_pos; have hCM := d.hCM; have hS := d.S₀_pos
  have hA : 0 < A_bar := by unfold A_bar; norm_num
  have : 0 ≤ 100 * (A_bar + 4) * (d.C_M + 1) * (cOdd + 1) * d.S₀ ^ 3 / cOdd := by positivity
  linarith [d.hCmain_ge]
private lemma Cerr_pos (d : LargeDData) : 0 < d.C_err := by
  have : 0 ≤ 1000 * d.C_main / Real.exp (3 - d.S₀) :=
    div_nonneg (mul_nonneg (by norm_num) d.Cmain_pos.le) d.eS_pos.le
  linarith [d.hCerr_main]

private lemma Lhalf_ge_10 (d : LargeDData) : 10 ≤ d.L ^ (1 / 2 : ℝ) := by
  have hsq : (10 : ℝ) ^ 2 ≤ (d.L ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [d.Lsq]; linarith [d.hL100]
  exact le_of_sq_le_sq hsq (Real.rpow_nonneg d.L_pos.le _)

private lemma Lhalf_ge_R (d : LargeDData) :
    100000 * (d.C_M + 1) * (cOdd + 1) * d.S₀ ^ 3 / (cOdd * Real.exp (3 - d.S₀)) ≤ d.L ^ (1 / 2 : ℝ) := by
  have hsq : (100000 * (d.C_M + 1) * (cOdd + 1) * d.S₀ ^ 3 / (cOdd * Real.exp (3 - d.S₀))) ^ 2 ≤
      (d.L ^ (1 / 2 : ℝ)) ^ 2 := by rw [d.Lsq]; exact d.hLR
  exact le_of_sq_le_sq hsq (Real.rpow_nonneg d.L_pos.le _)

private lemma M_ge1 (d : LargeDData) : 1 ≤ d.M :=
  Nat.le_floor (by norm_num; linarith [d.Lhalf_ge_10])

private lemma M_le (d : LargeDData) : (d.M : ℝ) ≤ d.L ^ (1 / 2 : ℝ) :=
  Nat.floor_le (Real.rpow_nonneg d.L_pos.le _)

private lemma inv_M_le (d : LargeDData) : (1 : ℝ) / (d.M : ℝ) ≤ 2 / d.L ^ (1 / 2 : ℝ) := by
  have h1 := Nat.lt_floor_add_one (d.L ^ (1 / 2 : ℝ))
  have hge : (1 / 2) * d.L ^ (1 / 2 : ℝ) ≤ (d.M : ℝ) := by linarith [d.Lhalf_ge_10]
  have hMpos : (0 : ℝ) < (d.M : ℝ) := by exact_mod_cast (show 0 < d.M by have := d.M_ge1; omega)
  rw [div_le_div_iff₀ hMpos (by linarith [d.Lhalf_ge_10])]; linarith

private lemma R_inv_le (d : LargeDData) :
    1 / d.L ^ (1 / 2 : ℝ) ≤
      cOdd * Real.exp (3 - d.S₀) / (100000 * (d.C_M + 1) * (cOdd + 1) * d.S₀ ^ 3) := by
  have hc := cOdd_pos; have hCM := d.hCM; have hS := d.S₀_pos; have heS := d.eS_pos
  have hden : 0 < 100000 * (d.C_M + 1) * (cOdd + 1) * d.S₀ ^ 3 := by positivity
  rw [div_le_div_iff₀ (by linarith [d.Lhalf_ge_10]) hden, one_mul]
  have h1 := (div_le_iff₀ (mul_pos hc heS)).mp d.Lhalf_ge_R
  linarith

private lemma Du_ge100 (d : LargeDData) {u : ℝ} (hu1 : 1 ≤ u) (huS : u ≤ d.S₀) :
    100 ≤ d.D ^ (1 / u) := by
  rw [Real.rpow_def_of_pos (by linarith [d.hD])]
  have h10 : (10 : ℝ) ≤ Real.log d.D * (1 / u) := by
    rw [mul_one_div, le_div_iff₀ (by linarith)]
    linarith [d.hL10S]
  have hexp10 : (100 : ℝ) ≤ Real.exp 10 := by
    have h4 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h4
    norm_num at h4 ⊢; linarith
  exact hexp10.trans (Real.exp_le_exp.mpr h10)

private lemma mert_tight (d : LargeDData) {u : ℝ} (hu1 : 1 ≤ u) (huS : u ≤ d.S₀) :
    (3999 / 4000) * (cOdd * u / d.L) ≤ oddDensity ⌊d.D ^ (1 / u)⌋₊ ∧
    oddDensity ⌊d.D ^ (1 / u)⌋₊ ≤ (4001 / 4000) * (cOdd * u / d.L) := by
  have hm := oddDensity_mertens_rpow d.hMert (by linarith [d.hD]) (by linarith)
    ((by norm_num : (3 : ℝ) ≤ 100).trans (d.Du_ge100 hu1 huS))
  have herr : d.C_M * u ^ 2 / d.L ^ 2 ≤ (1 / 4000) * (cOdd * u / d.L) := by
    have hc := cOdd_pos
    have h1 : 4000 * d.C_M * d.S₀ ^ 2 ≤ cOdd * d.L := by
      linarith [(div_le_iff₀ hc).mp d.hLMert]
    have hu2 : u ^ 2 ≤ d.S₀ ^ 2 := sq_le_sq' (by linarith [d.S₀_pos]) huS
    have h2a : 4000 * d.C_M * u ^ 2 ≤ cOdd * d.L := by nlinarith only [d.hCM, hu2, h1]
    have h2 : 4000 * d.C_M * u ^ 2 ≤ cOdd * u * d.L := by
      nlinarith only [hu1, h2a, mul_pos hc d.L_pos]
    rw [div_le_iff₀ (sq_pos_of_pos d.L_pos)]
    have heq : (1 / 4000) * (cOdd * u / d.L) * d.L ^ 2 = cOdd * u * d.L / 4000 := by
      field_simp [d.L_pos.ne']
    rw [heq]; linarith
  constructor <;> linarith [(abs_le.mp hm).1, (abs_le.mp hm).2]

private lemma Du_b (d : LargeDData) : d.D ^ (1 / d.s) = (d.b : ℝ) := by
  rw [Real.rpow_def_of_pos (by linarith [d.hD])]
  have hLne : Real.log d.D ≠ 0 := d.L_pos.ne'
  have hlbne : Real.log (d.b : ℝ) ≠ 0 := d.logb_pos.ne'
  have hmul : Real.log d.D * (1 / d.s) = Real.log (d.b : ℝ) := by
    field_simp [hlbne, hLne]
  have hb_pos : (0 : ℝ) < d.b := by exact_mod_cast (show 0 < d.b by have := d.hb; omega)
  rw [hmul, Real.exp_log hb_pos]

private lemma floor_s (d : LargeDData) : ⌊d.D ^ (1 / d.s)⌋₊ = d.b := by
  rw [d.Du_b, Nat.floor_natCast]

private lemma mert_b (d : LargeDData) (hs1 : 1 ≤ d.s) :
    (3999 / 4000) * (cOdd * d.s / d.L) ≤ oddDensity d.b ∧
    oddDensity d.b ≤ (4001 / 4000) * (cOdd * d.s / d.L) := by
  simpa only [d.floor_s] using d.mert_tight hs1 d.hs_lt.le

private lemma Δ_small (d : LargeDData) {u₀ u₁ : ℝ} (hu₀ : 1 ≤ u₀) (hu : u₀ ≤ u₁) (hu₁ : u₁ ≤ d.S₀) :
    (u₁ - u₀) / (d.M : ℝ) ≤ (1 / 50000) * Real.exp (3 - d.S₀) := by
  have hS := d.S₀_pos; have hCM := d.hCM; have hc := cOdd_pos; have heS := d.eS_pos
  have h1 : (u₁ - u₀) / (d.M : ℝ) ≤ d.S₀ * (1 / (d.M : ℝ)) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have h2 : d.S₀ * (1 / (d.M : ℝ)) ≤ d.S₀ * (2 / d.L ^ (1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left d.inv_M_le hS.le
  have h3 : d.S₀ * (2 / d.L ^ (1 / 2 : ℝ)) ≤
      2 * d.S₀ * (cOdd * Real.exp (3 - d.S₀) / (100000 * (d.C_M + 1) * (cOdd + 1) * d.S₀ ^ 3)) := by
    have := mul_le_mul_of_nonneg_left d.R_inv_le (show 0 ≤ 2 * d.S₀ by linarith)
    linarith [show d.S₀ * (2 / d.L ^ (1 / 2 : ℝ)) = 2 * d.S₀ * (1 / d.L ^ (1 / 2 : ℝ)) by ring]
  have h4 : 2 * d.S₀ * (cOdd * Real.exp (3 - d.S₀) / (100000 * (d.C_M + 1) * (cOdd + 1) * d.S₀ ^ 3)) ≤
      (1 / 50000) * Real.exp (3 - d.S₀) := by
    have hS2 : 1 ≤ d.S₀ ^ 2 := by nlinarith only [d.S₀_140]
    have hS3 : d.S₀ ≤ d.S₀ ^ 3 := by nlinarith only [d.S₀_140, hS2]
    have hmul : cOdd ≤ (d.C_M + 1) * (cOdd + 1) := by nlinarith only [hCM, hc]
    have hden : 2 * d.S₀ * cOdd ≤ 2 * (d.C_M + 1) * (cOdd + 1) * d.S₀ ^ 3 := by
      nlinarith only [hS, hc, hS3, hmul]
    have hrew : 2 * d.S₀ * (cOdd * Real.exp (3 - d.S₀) / (100000 * (d.C_M + 1) * (cOdd + 1) * d.S₀ ^ 3)) =
        (2 * d.S₀ * cOdd / (2 * (d.C_M + 1) * (cOdd + 1) * d.S₀ ^ 3)) * ((1 / 50000) * Real.exp (3 - d.S₀)) := by
      field_simp [show d.C_M + 1 ≠ 0 by linarith, show cOdd + 1 ≠ 0 by linarith, hS.ne']; ring
    rw [hrew]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [div_le_one (by positivity)]; exact hden
  exact h1.trans (h2.trans (h3.trans h4))

private lemma bucket_err_le (d : LargeDData) {B : ℝ} (_hB0 : 0 ≤ B) (hB6 : B ≤ 6) :
    (2 * d.C_M * B * (d.M : ℝ) * d.S₀ ^ 2) / d.L ^ 2 ≤
      (1 / 5000) * Real.exp (3 - d.S₀) * (cOdd / d.L) := by
  have hCM := d.hCM; have hS := d.S₀_pos; have hc := cOdd_pos; have heS := d.eS_pos; have hL := d.L_pos
  have hM_mul : (d.M : ℝ) / d.L ^ 2 ≤ 1 / d.L ^ (1 / 2 : ℝ) * (1 / d.L) := by
    rw [div_le_iff₀ (sq_pos_of_pos hL)]
    have hne1 : d.L ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
    have heq : 1 / d.L ^ (1 / 2 : ℝ) * (1 / d.L) * d.L ^ 2 = d.L ^ (1 / 2 : ℝ) := by
      field_simp [hne1, hL.ne']; linarith [d.Lhalf_mul]
    rw [heq]; exact d.M_le
  have hcoeff : 2 * d.C_M * B * d.S₀ ^ 2 ≤ 12 * (d.C_M + 1) * d.S₀ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hCM, _hB0, hB6]) (sq_nonneg d.S₀)
  have h1 : (2 * d.C_M * B * (d.M : ℝ) * d.S₀ ^ 2) / d.L ^ 2 ≤
      (12 * (d.C_M + 1) * d.S₀ ^ 2 / d.L ^ (1 / 2 : ℝ)) * (1 / d.L) := by
    have hstep := mul_le_mul hcoeff hM_mul (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (by positivity)
    linarith [show (2 * d.C_M * B * d.S₀ ^ 2) * ((d.M : ℝ) / d.L ^ 2) =
        (2 * d.C_M * B * (d.M : ℝ) * d.S₀ ^ 2) / d.L ^ 2 by ring,
      show (12 * (d.C_M + 1) * d.S₀ ^ 2) * (1 / d.L ^ (1 / 2 : ℝ) * (1 / d.L)) =
        (12 * (d.C_M + 1) * d.S₀ ^ 2 / d.L ^ (1 / 2 : ℝ)) * (1 / d.L) by ring]
  have h2 : 12 * (d.C_M + 1) * d.S₀ ^ 2 / d.L ^ (1 / 2 : ℝ) ≤ (1 / 5000) * cOdd * Real.exp (3 - d.S₀) := by
    have hstep := mul_le_mul_of_nonneg_left d.R_inv_le (show 0 ≤ 12 * (d.C_M + 1) * d.S₀ ^ 2 by positivity)
    have hrew : 12 * (d.C_M + 1) * d.S₀ ^ 2 *
        (cOdd * Real.exp (3 - d.S₀) / (100000 * (d.C_M + 1) * (cOdd + 1) * d.S₀ ^ 3)) =
        (12 / (20 * (cOdd + 1) * d.S₀)) * ((1 / 5000) * cOdd * Real.exp (3 - d.S₀)) := by
      field_simp [show d.C_M + 1 ≠ 0 by linarith, show cOdd + 1 ≠ 0 by linarith, hS.ne']; ring
    rw [show 12 * (d.C_M + 1) * d.S₀ ^ 2 * (1 / d.L ^ (1 / 2 : ℝ)) =
        12 * (d.C_M + 1) * d.S₀ ^ 2 / d.L ^ (1 / 2 : ℝ) by ring, hrew] at hstep
    refine hstep.trans (mul_le_of_le_one_left (by positivity) ?_)
    rw [div_le_one (by positivity)]; nlinarith only [hc, d.S₀_140]
  refine h1.trans ?_
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1 / d.L by positivity)
  linarith [show (1 / 5000) * cOdd * Real.exp (3 - d.S₀) * (1 / d.L) =
      (1 / 5000) * Real.exp (3 - d.S₀) * (cOdd / d.L) by ring]

private lemma main_absorb (d : LargeDData) :
    d.C_main / d.L ^ (1 / 2 : ℝ) ≤ (1 / 1000) * d.C_err * Real.exp (3 - d.S₀) / d.L ^ (1 / 10 : ℝ) := by
  have h1 : d.C_main ≤ (1 / 1000) * d.C_err * Real.exp (3 - d.S₀) := by
    have := (div_le_iff₀ d.eS_pos).mp (by linarith [d.hCerr_main] : 1000 * d.C_main / Real.exp (3 - d.S₀) ≤ d.C_err)
    linarith
  calc d.C_main / d.L ^ (1 / 2 : ℝ)
      ≤ d.C_main / d.L ^ (1 / 10 : ℝ) :=
        div_le_div_of_nonneg_left d.Cmain_pos.le d.L10_pos d.L10_le_Lhalf
    _ ≤ ((1 / 1000) * d.C_err * Real.exp (3 - d.S₀)) / d.L ^ (1 / 10 : ℝ) :=
        div_le_div_of_nonneg_right h1 d.L10_pos.le
    _ = (1 / 1000) * d.C_err * Real.exp (3 - d.S₀) / d.L ^ (1 / 10 : ℝ) := by ring

private lemma sub_err (d : LargeDData) {u₀ u₁ c_rpow : ℝ}
    (hu₀ : 3 ≤ u₀) (hu : u₀ ≤ u₁) (hu₁ : u₁ ≤ d.S₀) (hc0 : 0 ≤ c_rpow) (hc10 : u₀ / (u₀ - 1) ≤ c_rpow ^ 10) :
    (∑ p ∈ (oddProd ⌊d.D ^ (1 / u₀)⌋₊).primeFactors.filter (fun p ↦ ⌊d.D ^ (1 / u₁)⌋₊ < p),
        (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
          (d.C_err * hMinus (Real.log d.D / Real.log (p : ℝ) - 1) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ))) ≤
      (d.C_err / d.L ^ (1 / 10 : ℝ)) * c_rpow *
        ((cOdd / d.L) * (∑ k ∈ Finset.range d.M,
            ((u₁ - u₀) / (d.M : ℝ)) * hMinus (u₀ + (k : ℝ) * ((u₁ - u₀) / (d.M : ℝ)) - 1)) +
          (1 / 5000) * Real.exp (3 - d.S₀) * (cOdd / d.L)) := by
  have hD := d.hD; have hL := d.L_pos; have hL10 := d.L10_pos; have hCerr := d.Cerr_pos
  have hpt : ∀ p ∈ (oddProd ⌊d.D ^ (1 / u₀)⌋₊).primeFactors.filter (fun p ↦ ⌊d.D ^ (1 / u₁)⌋₊ < p),
      (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
        (d.C_err * hMinus (Real.log d.D / Real.log (p : ℝ) - 1) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ)) ≤
      (d.C_err / d.L ^ (1 / 10 : ℝ)) * c_rpow *
        ((1 / (p.totient : ℝ)) * oddDensity (p - 1) *
          hMinus (Real.log d.D / Real.log (p : ℝ) - 1)) := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpP, _⟩
    rcases mem_primeFactors_oddProd.mp hpP with ⟨_, hp3, hple⟩
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
    have hple_r : (p : ℝ) ≤ d.D ^ (1 / u₀) :=
      (by exact_mod_cast hple : (p : ℝ) ≤ (⌊d.D ^ (1 / u₀)⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
    have hsp_ge : u₀ ≤ Real.log d.D / Real.log (p : ℝ) := by
      have h1 := Real.log_le_log (by linarith) hple_r
      rw [Real.log_rpow (by linarith)] at h1
      rw [le_div_iff₀ hlogp_pos]
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ u₀ by linarith)
      rw [show u₀ * (1 / u₀ * Real.log d.D) = Real.log d.D by field_simp [show u₀ ≠ 0 by linarith]] at this
      linarith
    have hDp_log_pos : 0 < Real.log (d.D / p) := by
      rw [Real.log_div (by linarith) (by linarith)]
      have := (le_div_iff₀ hlogp_pos).mp hsp_ge; nlinarith only [this, hu₀, hlogp_pos]
    have hrat := log_ratio_rpow_le (by linarith) hp_gt1 (by linarith) hsp_ge hc0 hc10
    have hinv : 1 / (Real.log (d.D / p)) ^ (1 / 10 : ℝ) ≤ c_rpow / d.L ^ (1 / 10 : ℝ) := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hDp_log_pos _) hL10, one_mul]
      rw [Real.div_rpow (show 0 ≤ Real.log d.D from hL.le) hDp_log_pos.le] at hrat
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hDp_log_pos _)).mp hrat
    have hcoeff_nn : 0 ≤ (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
        (d.C_err * hMinus (Real.log d.D / Real.log (p : ℝ) - 1)) :=
      mul_nonneg (mul_nonneg (by positivity) (oddDensity_pos _).le)
        (mul_nonneg hCerr.le (hMinus_pos (by linarith)).le)
    have hstep := mul_le_mul_of_nonneg_left hinv hcoeff_nn
    linarith [show (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
        (d.C_err * hMinus (Real.log d.D / Real.log (p : ℝ) - 1) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ)) =
        (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
        (d.C_err * hMinus (Real.log d.D / Real.log (p : ℝ) - 1)) *
        (1 / (Real.log (d.D / p)) ^ (1 / 10 : ℝ)) by ring,
      show (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
        (d.C_err * hMinus (Real.log d.D / Real.log (p : ℝ) - 1)) * (c_rpow / d.L ^ (1 / 10 : ℝ)) =
        (d.C_err / d.L ^ (1 / 10 : ℝ)) * c_rpow *
        ((1 / (p.totient : ℝ)) * oddDensity (p - 1) *
          hMinus (Real.log d.D / Real.log (p : ℝ) - 1)) by ring]
  have hanti : AntitoneOn (fun t ↦ hMinus (t - 1)) (Set.Icc u₀ u₁) :=
    fun x hx y hy hxy ↦ hMinus_antitone (Set.mem_Ici.mpr (by linarith [hx.1]))
      (Set.mem_Ici.mpr (by linarith [hy.1])) (by linarith)
  have hB : ∀ t ∈ Set.Icc u₀ u₁, |hMinus (t - 1)| ≤ 4 := fun t ht ↦ by
    rw [abs_of_pos (hMinus_pos (by linarith [ht.1]))]
    have hm := hMinus_antitone (a := 2) (b := t - 1) (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (by linarith [ht.1])) (by linarith [ht.1])
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
    have hval : hMinus 2 ≤ 4 := by
      unfold hMinus; rw [ite_eq_left (by norm_num)]; norm_num; linarith
    exact hm.trans hval
  have hbkt := bucket_sum_antitone_le d.hMert d.hCM d.M_ge1 (by linarith) (by linarith) hu hu₁
    ((by norm_num : (3 : ℝ) ≤ 100).trans (d.Du_ge100 (by linarith) hu₁)) hanti hB
  have hbe := d.bucket_err_le (B := 4) (by norm_num) (by norm_num)
  have h0 : (∑ p ∈ (oddProd ⌊d.D ^ (1 / u₀)⌋₊).primeFactors.filter (fun p ↦ ⌊d.D ^ (1 / u₁)⌋₊ < p),
      (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
        (d.C_err * hMinus (Real.log d.D / Real.log (p : ℝ) - 1) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ))) ≤
      (d.C_err / d.L ^ (1 / 10 : ℝ)) * c_rpow *
        (∑ p ∈ (oddProd ⌊d.D ^ (1 / u₀)⌋₊).primeFactors.filter (fun p ↦ ⌊d.D ^ (1 / u₁)⌋₊ < p),
          (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
            hMinus (Real.log d.D / Real.log (p : ℝ) - 1)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
  have h1 : (∑ p ∈ (oddProd ⌊d.D ^ (1 / u₀)⌋₊).primeFactors.filter (fun p ↦ ⌊d.D ^ (1 / u₁)⌋₊ < p),
      (1 / (p.totient : ℝ)) * oddDensity (p - 1) * hMinus (Real.log d.D / Real.log (p : ℝ) - 1)) ≤
      (cOdd / d.L) * (∑ k ∈ Finset.range d.M,
          ((u₁ - u₀) / (d.M : ℝ)) * hMinus (u₀ + (k : ℝ) * ((u₁ - u₀) / (d.M : ℝ)) - 1)) +
        (1 / 5000) * Real.exp (3 - d.S₀) * (cOdd / d.L) := by
    have h0_eq : ⌊d.D ^ (1 / (u₀ + (0 : ℕ) * ((u₁ - u₀) / (d.M : ℝ))))⌋₊ = ⌊d.D ^ (1 / u₀)⌋₊ := by simp
    have hMne : (d.M : ℝ) ≠ 0 := by exact_mod_cast (show d.M ≠ 0 by have := d.M_ge1; omega)
    have hM_eq : ⌊d.D ^ (1 / (u₀ + (d.M : ℝ) * ((u₁ - u₀) / (d.M : ℝ))))⌋₊ = ⌊d.D ^ (1 / u₁)⌋₊ := by
      congr 3; field_simp [hMne]; ring
    dsimp only at hbkt
    simp only [h0_eq, hM_eq] at hbkt
    linarith
  exact h0.trans (mul_le_mul_of_nonneg_left h1 (by positivity))

private lemma peel_err_ge3 (d : LargeDData) (hs3 : 3 ≤ d.s) :
    let bS := ⌊d.D ^ (1 / d.S₀)⌋₊
    (∑ p ∈ (oddProd d.b).primeFactors.filter (fun p ↦ bS < p),
        (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
          (d.C_err * hMinus (Real.log d.D / Real.log (p : ℝ) - 1) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ))) ≤
      (97 / 100) * (d.C_err * Real.exp (3 - d.s) / d.L ^ (1 / 10 : ℝ)) * oddDensity d.b := by
  intro bS
  have hc := cOdd_pos; have hL := d.L_pos; have hL10 := d.L10_pos; have hCerr := d.Cerr_pos
  have heS_le1 := d.eS_le1; have heS_pos := d.eS_pos
  have hV_low : (3999 / 4000) * (cOdd * d.s / d.L) ≤ oddDensity d.b := (d.mert_b (by linarith)).1
  by_cases hs4 : 4 ≤ d.s
  · have h1 := d.sub_err hs3 d.hs_lt.le le_rfl (c_rpow := 10295 / 10000) (by norm_num) (by
      have : d.s / (d.s - 1) ≤ 4 / 3 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      exact this.trans (by norm_num))
    rw [d.floor_s] at h1
    have h2 := sum_mul_hMinus_ge4_le d.M_ge1 hs4 d.hs_lt.le
    have hΔ_le : (d.S₀ - d.s) / (d.M : ℝ) ≤ 1 / 50000 :=
      (d.Δ_small (by linarith) d.hs_lt.le le_rfl).trans (by nlinarith only [heS_le1])
    have h_in : (10295 / 10000 : ℝ) * ((1 + (d.S₀ - d.s) / (d.M : ℝ)) * Real.exp (4 - d.s) +
        (1 / 5000) * Real.exp (3 - d.S₀)) ≤
        (97 / 100) * (3999 / 4000) * d.s * Real.exp (3 - d.s) := by
      have hc4 := contraction_ge4 hs4
      have h1a : (10295 / 10000 : ℝ) * (1 + (d.S₀ - d.s) / (d.M : ℝ)) ≤ 103 / 100 := by linarith only [hΔ_le]
      have h1b : (10295 / 10000 : ℝ) * ((1 / 5000) * Real.exp (3 - d.S₀)) ≤
          (1 / 1000) * d.s * Real.exp (3 - d.s) := by
        have he_le : Real.exp (3 - d.S₀) ≤ Real.exp (3 - d.s) := Real.exp_le_exp.mpr (by linarith [d.hs_lt])
        nlinarith only [he_le, hs4, Real.exp_pos (3 - d.s)]
      have h2a := mul_le_mul_of_nonneg_right h1a (Real.exp_pos (4 - d.s)).le
      nlinarith only [hc4, h1b, h2a, hs4, Real.exp_pos (3 - d.s)]
    have h3 : (d.C_err / d.L ^ (1 / 10 : ℝ)) * (10295 / 10000) *
        ((cOdd / d.L) * (∑ k ∈ Finset.range d.M,
            ((d.S₀ - d.s) / (d.M : ℝ)) * hMinus (d.s + (k : ℝ) * ((d.S₀ - d.s) / (d.M : ℝ)) - 1)) +
          (1 / 5000) * Real.exp (3 - d.S₀) * (cOdd / d.L)) ≤
        (d.C_err / d.L ^ (1 / 10 : ℝ)) * (cOdd / d.L) *
          ((97 / 100) * (3999 / 4000) * d.s * Real.exp (3 - d.s)) := by
      have ha : (cOdd / d.L) * (∑ k ∈ Finset.range d.M,
            ((d.S₀ - d.s) / (d.M : ℝ)) * hMinus (d.s + (k : ℝ) * ((d.S₀ - d.s) / (d.M : ℝ)) - 1)) +
          (1 / 5000) * Real.exp (3 - d.S₀) * (cOdd / d.L) ≤
          (cOdd / d.L) * ((1 + (d.S₀ - d.s) / (d.M : ℝ)) * Real.exp (4 - d.s) +
            (1 / 5000) * Real.exp (3 - d.S₀)) := by
        have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ cOdd / d.L by positivity); linarith
      have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ (d.C_err / d.L ^ (1 / 10 : ℝ)) * (10295 / 10000) by positivity)
      have hc' := mul_le_mul_of_nonneg_left h_in (show 0 ≤ (d.C_err / d.L ^ (1 / 10 : ℝ)) * (cOdd / d.L) by positivity)
      linarith
    refine (h1.trans h3).trans ?_
    rw [show (d.C_err / d.L ^ (1 / 10 : ℝ)) * (cOdd / d.L) *
        ((97 / 100) * (3999 / 4000) * d.s * Real.exp (3 - d.s)) =
        (97 / 100) * (d.C_err * Real.exp (3 - d.s) / d.L ^ (1 / 10 : ℝ)) *
          ((3999 / 4000) * (cOdd * d.s / d.L)) by ring]
    exact mul_le_mul_of_nonneg_left hV_low (by positivity)
  · push Not at hs4
    set b₄ := ⌊d.D ^ (1 / 4 : ℝ)⌋₊
    have hbS_le_b4 : bS ≤ b₄ :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith [d.hD])
        (one_div_le_one_div_of_le (by norm_num) (by linarith [d.S₀_140])))
    have hb4_le_b : b₄ ≤ d.b := by
      rw [← d.floor_s]
      exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith [d.hD])
        (one_div_le_one_div_of_le (by linarith) hs4.le))
    have hsplit_f : (oddProd d.b).primeFactors.filter (fun p ↦ bS < p) =
        (oddProd d.b).primeFactors.filter (fun p ↦ b₄ < p) ∪
        (oddProd b₄).primeFactors.filter (fun p ↦ bS < p) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union, mem_primeFactors_oddProd]
      constructor
      · rintro ⟨⟨hpP, hp3, hpb⟩, hpS⟩
        by_cases h4 : b₄ < p
        · exact Or.inl ⟨⟨hpP, hp3, hpb⟩, h4⟩
        · exact Or.inr ⟨⟨hpP, hp3, by omega⟩, hpS⟩
      · rintro (⟨⟨hpP, hp3, hpb⟩, h4⟩ | ⟨⟨hpP, hp3, hp4⟩, hpS⟩)
        · exact ⟨⟨hpP, hp3, hpb⟩, lt_of_le_of_lt hbS_le_b4 h4⟩
        · exact ⟨⟨hpP, hp3, hp4.trans hb4_le_b⟩, hpS⟩
    have hdisj_f : Disjoint ((oddProd d.b).primeFactors.filter (fun p ↦ b₄ < p))
        ((oddProd b₄).primeFactors.filter (fun p ↦ bS < p)) :=
      Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2
        have := (mem_primeFactors_oddProd.mp (Finset.mem_filter.mp h2).1).2.2
        omega
    rw [hsplit_f, Finset.sum_union hdisj_f]
    have hpart1 := d.sub_err hs3 hs4.le (by linarith [d.S₀_140]) (c_rpow := 1042 / 1000) (by norm_num) (by
      have : d.s / (d.s - 1) ≤ 3 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      exact this.trans (by norm_num))
    rw [d.floor_s] at hpart1
    have hpart2 := d.sub_err (u₀ := 4) (u₁ := d.S₀) (c_rpow := 10295 / 10000) (by norm_num)
      (by linarith [d.S₀_140]) le_rfl (by norm_num) (by norm_num)
    have hs1 := sum_mul_hMinus_34_le d.M_ge1 hs3 hs4.le le_rfl
    have hs2 := sum_mul_hMinus_ge4_le d.M_ge1 le_rfl (by linarith [d.S₀_140] : 4 ≤ d.S₀)
    dsimp only at hs1 hs2
    rw [intUH_four, sub_zero] at hs1
    rw [sub_self, Real.exp_zero, mul_one] at hs2
    have hΔ1 : (4 - d.s) / (d.M : ℝ) ≤ 1 / 50000 :=
      (d.Δ_small (by linarith) hs4.le (by linarith [d.S₀_140])).trans (by nlinarith only [heS_le1])
    have hΔ2 : (d.S₀ - 4) / (d.M : ℝ) ≤ 1 / 50000 :=
      (d.Δ_small (by norm_num) (by linarith [d.S₀_140]) le_rfl).trans (by nlinarith only [heS_le1])
    have hc34 := contraction_34 hs3 hs4.le
    have hse_ge1 : (1 : ℝ) ≤ d.s * Real.exp (3 - d.s) := by
      have hexp1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have h1 : 1 / 3 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) hexp1
      have h2 : Real.exp (-1) ≤ Real.exp (3 - d.s) := Real.exp_le_exp.mpr (by linarith only [hs4])
      nlinarith only [h1, h2, hs3]
    have hcomb : (1042 / 1000 : ℝ) * (intUH d.s + 4 * ((4 - d.s) / (d.M : ℝ)) +
        (1 / 5000) * Real.exp (3 - d.S₀)) +
        (10295 / 10000) * ((1 + (d.S₀ - 4) / (d.M : ℝ)) + (1 / 5000) * Real.exp (3 - d.S₀)) ≤
        (97 / 100) * (3999 / 4000) * d.s * Real.exp (3 - d.s) := by
      have hint_nn : 0 ≤ intUH d.s := by
        have := hMinus_interval_le_intUH hs3 hs4.le le_rfl
        rw [intUH_four, sub_zero] at this
        have h1 := (hMinus_pos (by norm_num : (2 : ℝ) ≤ 4 - 1)).le
        nlinarith only [this, h1, hs4]
      nlinarith only [hc34, hse_ge1, hΔ1, hΔ2, heS_le1, heS_pos, hint_nn]
    have hsum_le : (∑ p ∈ (oddProd d.b).primeFactors.filter (fun p ↦ b₄ < p),
        (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
          (d.C_err * hMinus (Real.log d.D / Real.log (p : ℝ) - 1) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ))) +
      (∑ p ∈ (oddProd b₄).primeFactors.filter (fun p ↦ bS < p),
        (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
          (d.C_err * hMinus (Real.log d.D / Real.log (p : ℝ) - 1) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ))) ≤
      (d.C_err / d.L ^ (1 / 10 : ℝ)) * (cOdd / d.L) *
        ((97 / 100) * (3999 / 4000) * d.s * Real.exp (3 - d.s)) := by
      have ha : (cOdd / d.L) * (∑ k ∈ Finset.range d.M,
            ((4 - d.s) / (d.M : ℝ)) * hMinus (d.s + (k : ℝ) * ((4 - d.s) / (d.M : ℝ)) - 1)) +
          (1 / 5000) * Real.exp (3 - d.S₀) * (cOdd / d.L) ≤
          (cOdd / d.L) * (intUH d.s + 4 * ((4 - d.s) / (d.M : ℝ)) + (1 / 5000) * Real.exp (3 - d.S₀)) := by
        have := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ cOdd / d.L by positivity); linarith
      have hb' : (cOdd / d.L) * (∑ k ∈ Finset.range d.M,
            ((d.S₀ - 4) / (d.M : ℝ)) * hMinus (4 + (k : ℝ) * ((d.S₀ - 4) / (d.M : ℝ)) - 1)) +
          (1 / 5000) * Real.exp (3 - d.S₀) * (cOdd / d.L) ≤
          (cOdd / d.L) * ((1 + (d.S₀ - 4) / (d.M : ℝ)) + (1 / 5000) * Real.exp (3 - d.S₀)) := by
        have := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ cOdd / d.L by positivity); linarith
      have h1' := hpart1.trans (mul_le_mul_of_nonneg_left ha (by positivity))
      have h2' := hpart2.trans (mul_le_mul_of_nonneg_left hb' (by positivity))
      have h3' := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ (d.C_err / d.L ^ (1 / 10 : ℝ)) * (cOdd / d.L) by positivity)
      linarith
    refine hsum_le.trans ?_
    rw [show (d.C_err / d.L ^ (1 / 10 : ℝ)) * (cOdd / d.L) *
        ((97 / 100) * (3999 / 4000) * d.s * Real.exp (3 - d.s)) =
        (97 / 100) * (d.C_err * Real.exp (3 - d.s) / d.L ^ (1 / 10 : ℝ)) *
          ((3999 / 4000) * (cOdd * d.s / d.L)) by ring]
    exact mul_le_mul_of_nonneg_left hV_low (by positivity)

private abbrev IHPred (S₀ C_err : ℝ) (b : ℕ) : Prop :=
  ∀ m < b, ∀ D : ℝ, 2 ≤ m → 2 ≤ D →
    (1 ≤ Real.log D / Real.log (m : ℝ) →
      linSum S₀ true (oddProd m) D ≤
        (Fbar (Real.log D / Real.log (m : ℝ)) +
          C_err * hPlus (Real.log D / Real.log (m : ℝ)) / (Real.log D) ^ (1 / 10 : ℝ)) *
          oddDensity m) ∧
    (2 ≤ Real.log D / Real.log (m : ℝ) →
      (fbar (Real.log D / Real.log (m : ℝ)) -
        C_err * hMinus (Real.log D / Real.log (m : ℝ)) / (Real.log D) ^ (1 / 10 : ℝ)) *
        oddDensity m ≤ linSum S₀ false (oddProd m) D)

private lemma rec_upper (d : LargeDData) (ih : IHPred d.S₀ d.C_err d.b)
    {p : ℕ} (hp : p ∈ (oddProd d.b).primeFactors) (hsp2 : 2 ≤ Real.log d.D / Real.log (p : ℝ)) :
    linSum d.S₀ true (oddProd (p - 1)) (d.D / p) ≤
      (Fbar (Real.log d.D / Real.log (p : ℝ) - 1) +
        d.C_err * hPlus (Real.log d.D / Real.log (p : ℝ) - 1) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ)) *
        oddDensity (p - 1) := by
  rcases mem_primeFactors_oddProd.mp hp with ⟨_, hp3, hpb⟩
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1_ge2 : 2 ≤ p - 1 := by omega
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hlogp1_pos : 0 < Real.log ((p - 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < p - 1))
  have hlogp1_lt : Real.log ((p - 1 : ℕ) : ℝ) < Real.log (p : ℝ) :=
    Real.log_lt_log (by exact_mod_cast (by omega : 0 < p - 1))
      (by exact_mod_cast (by omega : p - 1 < p))
  have hDp_ge : (p : ℝ) ≤ d.D / p := by
    rw [le_div_iff₀ hp_pos, ← sq, ← Real.exp_log (by positivity : (0 : ℝ) < (p : ℝ) ^ 2),
      ← Real.exp_log (by linarith [d.hD] : 0 < d.D)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_pow]
    have := (le_div_iff₀ hlogp_pos).mp hsp2; norm_num; linarith
  have hDp_ge2 : 2 ≤ d.D / p :=
    le_trans (by norm_num : (2 : ℝ) ≤ 3) ((by exact_mod_cast hp3 : (3 : ℝ) ≤ p).trans hDp_ge)
  have hs'_ge : Real.log d.D / Real.log (p : ℝ) - 1 ≤
      Real.log (d.D / p) / Real.log ((p - 1 : ℕ) : ℝ) := by
    rw [Real.log_div (by linarith [d.hD]) hp_pos.ne']
    have hnum_nn : 0 ≤ Real.log d.D - Real.log (p : ℝ) := by
      have := (le_div_iff₀ hlogp_pos).mp hsp2; linarith
    have h1 : (Real.log d.D - Real.log (p : ℝ)) / Real.log (p : ℝ) ≤
        (Real.log d.D - Real.log (p : ℝ)) / Real.log ((p - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left hnum_nn hlogp1_pos hlogp1_lt.le
    have h2 : (Real.log d.D - Real.log (p : ℝ)) / Real.log (p : ℝ) =
        Real.log d.D / Real.log (p : ℝ) - 1 := by field_simp [hlogp_pos.ne']
    linarith
  have hs'_ge1 : 1 ≤ Real.log (d.D / p) / Real.log ((p - 1 : ℕ) : ℝ) := by linarith
  have hih_p := (ih (p - 1) (by omega) (d.D / p) hp1_ge2 hDp_ge2).1 hs'_ge1
  have hF_anti := Fbar_antitone (by linarith : 1 ≤ Real.log d.D / Real.log (p : ℝ) - 1) hs'_ge1 hs'_ge
  have hh_anti := hPlus_antitone (by linarith : 1 ≤ Real.log d.D / Real.log (p : ℝ) - 1) hs'_ge1 hs'_ge
  have hDp_log_pos : 0 < (Real.log (d.D / p)) ^ (1 / 10 : ℝ) :=
    Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hCerr := d.Cerr_pos
  have hcomb : Fbar (Real.log (d.D / p) / Real.log ((p - 1 : ℕ) : ℝ)) +
      d.C_err * hPlus (Real.log (d.D / p) / Real.log ((p - 1 : ℕ) : ℝ)) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ) ≤
      Fbar (Real.log d.D / Real.log (p : ℝ) - 1) +
      d.C_err * hPlus (Real.log d.D / Real.log (p : ℝ) - 1) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ) := by
    gcongr
  exact hih_p.trans (mul_le_mul_of_nonneg_right hcomb (oddDensity_pos _).le)

private lemma rec_lower (d : LargeDData) (ih : IHPred d.S₀ d.C_err d.b)
    {p : ℕ} (hp : p ∈ (oddProd d.b).primeFactors) (hsp3 : 3 ≤ Real.log d.D / Real.log (p : ℝ)) :
    (fbar (Real.log d.D / Real.log (p : ℝ) - 1) -
      d.C_err * hMinus (Real.log d.D / Real.log (p : ℝ) - 1) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ)) *
      oddDensity (p - 1) ≤ linSum d.S₀ false (oddProd (p - 1)) (d.D / p) := by
  rcases mem_primeFactors_oddProd.mp hp with ⟨_, hp3, hpb⟩
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1_ge2 : 2 ≤ p - 1 := by omega
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hlogp1_pos : 0 < Real.log ((p - 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < p - 1))
  have hlogp1_lt : Real.log ((p - 1 : ℕ) : ℝ) < Real.log (p : ℝ) :=
    Real.log_lt_log (by exact_mod_cast (by omega : 0 < p - 1))
      (by exact_mod_cast (by omega : p - 1 < p))
  have hDp_ge : (p : ℝ) ≤ d.D / p := by
    rw [le_div_iff₀ hp_pos, ← sq, ← Real.exp_log (by positivity : (0 : ℝ) < (p : ℝ) ^ 2),
      ← Real.exp_log (by linarith [d.hD] : 0 < d.D)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_pow]
    have := (le_div_iff₀ hlogp_pos).mp (by linarith : 2 ≤ Real.log d.D / Real.log (p : ℝ))
    norm_num; linarith
  have hDp_ge2 : 2 ≤ d.D / p :=
    le_trans (by norm_num : (2 : ℝ) ≤ 3) ((by exact_mod_cast hp3 : (3 : ℝ) ≤ p).trans hDp_ge)
  have hs'_ge : Real.log d.D / Real.log (p : ℝ) - 1 ≤
      Real.log (d.D / p) / Real.log ((p - 1 : ℕ) : ℝ) := by
    rw [Real.log_div (by linarith [d.hD]) hp_pos.ne']
    have hnum_nn : 0 ≤ Real.log d.D - Real.log (p : ℝ) := by
      have := (le_div_iff₀ hlogp_pos).mp hsp3; linarith
    have h1 : (Real.log d.D - Real.log (p : ℝ)) / Real.log (p : ℝ) ≤
        (Real.log d.D - Real.log (p : ℝ)) / Real.log ((p - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left hnum_nn hlogp1_pos hlogp1_lt.le
    have h2 : (Real.log d.D - Real.log (p : ℝ)) / Real.log (p : ℝ) =
        Real.log d.D / Real.log (p : ℝ) - 1 := by field_simp [hlogp_pos.ne']
    linarith
  have hs'_ge2 : 2 ≤ Real.log (d.D / p) / Real.log ((p - 1 : ℕ) : ℝ) := by linarith
  have hih_p := (ih (p - 1) (by omega) (d.D / p) hp1_ge2 hDp_ge2).2 hs'_ge2
  have hf_mono := fbar_monotone (by linarith : 2 ≤ Real.log d.D / Real.log (p : ℝ) - 1) hs'_ge2 hs'_ge
  have hh_anti := hMinus_antitone (by linarith : 2 ≤ Real.log d.D / Real.log (p : ℝ) - 1) hs'_ge2 hs'_ge
  have hDp_log_pos : 0 < (Real.log (d.D / p)) ^ (1 / 10 : ℝ) :=
    Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hCerr := d.Cerr_pos
  have hcomb : fbar (Real.log d.D / Real.log (p : ℝ) - 1) -
      d.C_err * hMinus (Real.log d.D / Real.log (p : ℝ) - 1) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ) ≤
      fbar (Real.log (d.D / p) / Real.log ((p - 1 : ℕ) : ℝ)) -
      d.C_err * hMinus (Real.log (d.D / p) / Real.log ((p - 1 : ℕ) : ℝ)) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ) := by
    gcongr
  exact (mul_le_mul_of_nonneg_right hcomb (oddDensity_pos _).le).trans hih_p

private lemma upper_lt3 (d : LargeDData) (ih : IHPred d.S₀ d.C_err d.b) (hs1 : 1 ≤ d.s) (hs3 : d.s < 3) :
    linSum d.S₀ true (oddProd d.b) d.D ≤
      (Fbar d.s + d.C_err * hPlus d.s / d.L ^ (1 / 10 : ℝ)) * oddDensity d.b := by
  have hc := cOdd_pos; have hCM := d.hCM; have hD := d.hD; have hL := d.L_pos; have hL10 := d.L10_pos
  have hCerr := d.Cerr_pos; have hS := d.S₀_pos; have hCmain := d.Cmain_pos
  set b₃ := ⌊d.D ^ (1 / 3 : ℝ)⌋₊
  have hb3_lt : b₃ < d.b := by
    have h1 : d.D ^ (1 / 3 : ℝ) < (d.b : ℝ) := by
      rw [← d.Du_b]
      exact Real.rpow_lt_rpow_of_exponent_lt (by linarith [d.hD])
        (one_div_lt_one_div_of_lt (by linarith) hs3)
    exact (Nat.floor_lt (by positivity)).mpr h1
  have hb3_ge2 : 2 ≤ b₃ := Nat.le_floor ((by norm_num : (2 : ℝ) ≤ 100).trans
    (d.Du_ge100 (u := 3) (by norm_num) (by linarith [d.S₀_140])))
  have hpeel := (linSum_peel_Ioc (S₀ := d.S₀) (D := d.D) (b₀ := b₃) d.b hb3_lt.le fun p _ hgt ↦ by
    have h1 : d.D ^ (1 / 3 : ℝ) < (p : ℝ) := Nat.lt_of_floor_lt hgt
    have h2 : d.D ^ (1 / d.S₀) < (p : ℝ) :=
      lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by linarith [d.hD])
        (one_div_le_one_div_of_le (by norm_num) (by linarith [d.S₀_140]))) h1
    have h3 := Real.rpow_lt_rpow (by positivity) h2 hS
    rwa [← Real.rpow_mul (by linarith [d.hD]), one_div_mul_cancel hS.ne', Real.rpow_one] at h3).1
  have hemp : (oddProd d.b).primeFactors.filter (fun p ↦ b₃ < p ∧ (p : ℝ) ^ 3 < d.D) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨_, hgt, hlt⟩
    have h1 : d.D ^ (1 / 3 : ℝ) < (p : ℝ) := Nat.lt_of_floor_lt hgt
    have h2 : d.D < (p : ℝ) ^ (3 : ℝ) := by
      have := Real.rpow_lt_rpow (by positivity) h1 (by norm_num : (0 : ℝ) < 3)
      rwa [← Real.rpow_mul (by linarith [d.hD]), show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one] at this
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
    linarith
  rw [hemp, Finset.sum_empty, sub_zero] at hpeel
  have hs3_ge : 3 ≤ Real.log d.D / Real.log (b₃ : ℝ) := by
    have hlogb3 : 0 < Real.log (b₃ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b₃))
    rw [le_div_iff₀ hlogb3]
    have hle : (b₃ : ℝ) ≤ d.D ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have hlog := Real.log_le_log (by exact_mod_cast (by omega : 0 < b₃)) hle
    rw [Real.log_rpow (by linarith [d.hD])] at hlog; linarith
  have hih3 := (ih b₃ hb3_lt d.D hb3_ge2 d.hD).1 (by linarith)
  have hF3 : Fbar (Real.log d.D / Real.log (b₃ : ℝ)) ≤ A_bar / 3 := by
    have := Fbar_antitone (Set.mem_Ici.mpr (by norm_num : (1 : ℝ) ≤ 3))
      (Set.mem_Ici.mpr (by linarith)) hs3_ge
    rwa [Fbar_eq_A_bar_div le_rfl] at this
  have hh3 : hPlus (Real.log d.D / Real.log (b₃ : ℝ)) ≤ 1 := by
    have := hPlus_antitone (Set.mem_Ici.mpr (by norm_num : (1 : ℝ) ≤ 3))
      (Set.mem_Ici.mpr (by linarith)) hs3_ge
    have h3 : hPlus 3 = 1 := by unfold hPlus; rw [ite_eq_right (by norm_num), sub_self, Real.exp_zero]
    rwa [h3] at this
  have hbound3 : linSum d.S₀ true (oddProd d.b) d.D ≤
      (A_bar / 3 + d.C_err / d.L ^ (1 / 10 : ℝ)) * oddDensity b₃ := by
    rw [hpeel]
    refine hih3.trans (mul_le_mul_of_nonneg_right ?_ (oddDensity_pos b₃).le)
    have : d.C_err * hPlus (Real.log d.D / Real.log (b₃ : ℝ)) / d.L ^ (1 / 10 : ℝ) ≤
        d.C_err / d.L ^ (1 / 10 : ℝ) := by
      rw [show d.C_err / d.L ^ (1 / 10 : ℝ) = d.C_err * 1 / d.L ^ (1 / 10 : ℝ) by ring]; gcongr
    linarith
  have hV3_hi := (d.mert_tight (u := 3) (by norm_num) (by linarith [d.S₀_140])).2
  have hVb_lo := (d.mert_b hs1).1
  have hV3_ratio : oddDensity b₃ ≤ (3005 / 1000) / d.s * oddDensity d.b := by
    have h1 : (4001 / 4000) * (cOdd * 3 / d.L) ≤ (3005 / 1000) / d.s * ((3999 / 4000) * (cOdd * d.s / d.L)) := by
      have heq : (3005 / 1000) / d.s * ((3999 / 4000) * (cOdd * d.s / d.L)) =
          (3005 / 1000 * 3999 / 4000) * (cOdd / d.L) := by
        field_simp [show d.s ≠ 0 by linarith, d.logb_pos.ne', hL.ne']
      have heq2 : (4001 / 4000) * (cOdd * 3 / d.L) = (12003 / 4000) * (cOdd / d.L) := by ring
      rw [heq, heq2]; nlinarith only [show 0 < cOdd / d.L by positivity]
    exact hV3_hi.trans (h1.trans (mul_le_mul_of_nonneg_left hVb_lo (by positivity)))
  have hmain_err : (A_bar / 3) * oddDensity b₃ ≤
      Fbar d.s * oddDensity d.b + (d.C_main / d.L ^ (1 / 2 : ℝ)) * oddDensity d.b := by
    rw [Fbar_eq_A_bar_div hs3.le]
    have hm3 := oddDensity_mertens_rpow d.hMert (by linarith [d.hD]) (by norm_num : (0 : ℝ) < 3)
      ((by norm_num : (3 : ℝ) ≤ 100).trans (d.Du_ge100 (u := 3) (by norm_num) (by linarith [d.S₀_140])))
    have hmb := oddDensity_mertens_rpow d.hMert (by linarith [d.hD]) (by linarith : 0 < d.s)
      ((by norm_num : (3 : ℝ) ≤ 100).trans (d.Du_ge100 hs1 d.hs_lt.le))
    rw [d.floor_s] at hmb
    have hA : 0 < A_bar := by unfold A_bar; norm_num
    have hdiff : (A_bar / 3) * oddDensity b₃ - (A_bar / d.s) * oddDensity d.b ≤
        (A_bar / 3) * (d.C_M * 9 / d.L ^ 2) + (A_bar / d.s) * (d.C_M * d.s ^ 2 / d.L ^ 2) := by
      have h1 := (abs_le.mp hm3).2; have h2 := (abs_le.mp hmb).1
      have heq : (A_bar / 3) * (cOdd * 3 / d.L) = (A_bar / d.s) * (cOdd * d.s / d.L) := by
        field_simp [show d.s ≠ 0 by linarith, d.logb_pos.ne', hL.ne']
      have ha := mul_le_mul_of_nonneg_left h1 (show 0 ≤ A_bar / 3 by positivity)
      have hb' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ A_bar / d.s by positivity)
      norm_num at ha; linarith
    have hsum_le : (A_bar / 3) * (d.C_M * 9 / d.L ^ 2) + (A_bar / d.s) * (d.C_M * d.s ^ 2 / d.L ^ 2) ≤
        6 * A_bar * d.C_M / d.L ^ 2 := by
      have h1 : (A_bar / d.s) * (d.C_M * d.s ^ 2 / d.L ^ 2) = (A_bar * d.C_M / d.L ^ 2) * d.s := by
        field_simp [show d.s ≠ 0 by linarith, d.logb_pos.ne', hL.ne']
      have h2 : (A_bar / 3) * (d.C_M * 9 / d.L ^ 2) = 3 * (A_bar * d.C_M / d.L ^ 2) := by ring
      have h3 : 6 * A_bar * d.C_M / d.L ^ 2 = 6 * (A_bar * d.C_M / d.L ^ 2) := by ring
      rw [h1, h2, h3]; nlinarith only [hs3, show 0 ≤ A_bar * d.C_M / d.L ^ 2 by positivity]
    have h1 : 6 * A_bar * d.C_M ≤ d.C_main * (3999 / 4000) * cOdd * d.s := by
      have hS2 : 1 ≤ d.S₀ ^ 2 := by nlinarith only [d.S₀_140]
      have hS3 : 1 ≤ d.S₀ ^ 3 := by nlinarith only [d.S₀_140, hS2]
      have hc1 : 1 ≤ cOdd + 1 := by linarith only [hc]
      have hnum : 100 * A_bar * d.C_M ≤ 100 * (A_bar + 4) * (d.C_M + 1) * (cOdd + 1) * d.S₀ ^ 3 := by
        have ha : 100 * A_bar * d.C_M ≤ 100 * (A_bar + 4) * (d.C_M + 1) := by nlinarith only [hA, hCM]
        have hb' : 1 ≤ (cOdd + 1) * d.S₀ ^ 3 := by nlinarith only [hc1, hS3]
        have hmul := le_mul_of_one_le_right (show 0 ≤ 100 * (A_bar + 4) * (d.C_M + 1) by positivity) hb'
        linarith only [ha, hmul, show 100 * (A_bar + 4) * (d.C_M + 1) * ((cOdd + 1) * d.S₀ ^ 3) =
          100 * (A_bar + 4) * (d.C_M + 1) * (cOdd + 1) * d.S₀ ^ 3 by ring]
      have hCm_ge : 100 * A_bar * d.C_M / cOdd ≤ d.C_main :=
        (div_le_div_of_nonneg_right hnum hc.le).trans (by linarith [d.hCmain_ge])
      have h2 := mul_le_mul_of_nonneg_right hCm_ge hc.le
      rw [div_mul_cancel₀ _ hc.ne'] at h2
      have h3 : 0 ≤ d.C_main * cOdd := by positivity
      nlinarith only [h2, hA, hCM, hs1, h3]
    have hL_le : 6 * A_bar * d.C_M / d.L ^ 2 ≤
        (d.C_main / d.L ^ (1 / 2 : ℝ)) * ((3999 / 4000) * (cOdd * d.s / d.L)) := by
      have h3 : (6 * A_bar * d.C_M) / d.L ^ 2 ≤
          (d.C_main * (3999 / 4000) * cOdd * d.s) / (d.L ^ (1 / 2 : ℝ) * d.L) :=
        div_le_div₀ (by positivity) h1 (by positivity)
          (by nlinarith only [d.Lhalf_le_L, hL])
      linarith [show (d.C_main / d.L ^ (1 / 2 : ℝ)) * ((3999 / 4000) * (cOdd * d.s / d.L)) =
        (d.C_main * (3999 / 4000) * cOdd * d.s) / (d.L ^ (1 / 2 : ℝ) * d.L) by ring]
    have hC_step := hsum_le.trans (hL_le.trans (mul_le_mul_of_nonneg_left hVb_lo (by positivity)))
    linarith
  have hslack : (d.C_err / d.L ^ (1 / 10 : ℝ)) * oddDensity b₃ + (d.C_main / d.L ^ (1 / 2 : ℝ)) * oddDensity d.b ≤
      (d.C_err * hPlus d.s / d.L ^ (1 / 10 : ℝ)) * oddDensity d.b := by
    have hh_eq : hPlus d.s = 305 / (100 * d.s) := by unfold hPlus; exact ite_eq_left hs3
    rw [hh_eq]
    have h1 := mul_le_mul_of_nonneg_left hV3_ratio (show 0 ≤ d.C_err / d.L ^ (1 / 10 : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right d.main_absorb (oddDensity_pos d.b).le
    have h3 : (1 / 1000) * d.C_err * Real.exp (3 - d.S₀) / d.L ^ (1 / 10 : ℝ) ≤
        (45 / 1000) * (d.C_err / (d.s * d.L ^ (1 / 10 : ℝ))) := by
      have ha : (1 / 1000) * Real.exp (3 - d.S₀) ≤ (45 / 1000) / d.s := by
        rw [le_div_iff₀ (by linarith)]; nlinarith only [d.eS_pos, d.eS_le1, hs3]
      have h4 := mul_le_mul_of_nonneg_left ha (show 0 ≤ d.C_err / d.L ^ (1 / 10 : ℝ) by positivity)
      linarith [show d.C_err / d.L ^ (1 / 10 : ℝ) * ((1 / 1000) * Real.exp (3 - d.S₀)) =
        (1 / 1000) * d.C_err * Real.exp (3 - d.S₀) / d.L ^ (1 / 10 : ℝ) by ring,
        show d.C_err / d.L ^ (1 / 10 : ℝ) * ((45 / 1000) / d.s) =
        (45 / 1000) * (d.C_err / (d.s * d.L ^ (1 / 10 : ℝ))) by ring]
    have h3' := mul_le_mul_of_nonneg_right h3 (oddDensity_pos d.b).le
    have hrew1 : (d.C_err / d.L ^ (1 / 10 : ℝ)) * ((3005 / 1000) / d.s * oddDensity d.b) =
        (3005 / 1000) * (d.C_err / (d.s * d.L ^ (1 / 10 : ℝ))) * oddDensity d.b := by
      field_simp [show d.s ≠ 0 by linarith, d.logb_pos.ne', hL.ne', hL10.ne']
    have hrew2 : (d.C_err * (305 / (100 * d.s)) / d.L ^ (1 / 10 : ℝ)) * oddDensity d.b =
        (3050 / 1000) * (d.C_err / (d.s * d.L ^ (1 / 10 : ℝ))) * oddDensity d.b := by
      field_simp [show d.s ≠ 0 by linarith, d.logb_pos.ne', hL.ne', hL10.ne']; ring
    linarith [hrew1, hrew2]
  linarith

private lemma upper_ge3 (d : LargeDData) (ih : IHPred d.S₀ d.C_err d.b) (hs3 : 3 ≤ d.s) :
    linSum d.S₀ true (oddProd d.b) d.D ≤
      (Fbar d.s + d.C_err * hPlus d.s / d.L ^ (1 / 10 : ℝ)) * oddDensity d.b := by
  have hc := cOdd_pos; have hCM := d.hCM; have hD := d.hD; have hL := d.L_pos; have hL10 := d.L10_pos
  have hCerr := d.Cerr_pos; have hS := d.S₀_pos; have hCmain := d.Cmain_pos
  set bS := ⌊d.D ^ (1 / d.S₀)⌋₊
  have hbS_le : bS ≤ d.b := by
    rw [← d.floor_s]
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith [d.hD])
      (one_div_le_one_div_of_le (by linarith) d.hs_lt.le))
  have hbS_ge2 : 2 ≤ bS := Nat.le_floor ((by norm_num : (2 : ℝ) ≤ 100).trans
    (d.Du_ge100 (by linarith [d.S₀_140]) le_rfl))
  have hpeel := (linSum_peel_Ioc (S₀ := d.S₀) (D := d.D) (b₀ := bS) d.b hbS_le fun p _ hgt ↦ by
    have h1 : d.D ^ (1 / d.S₀) < (p : ℝ) := Nat.lt_of_floor_lt hgt
    have h2 := Real.rpow_lt_rpow (by positivity) h1 hS
    rwa [← Real.rpow_mul (by linarith [d.hD]), one_div_mul_cancel hS.ne', Real.rpow_one] at h2).1
  have hsS_ge : d.S₀ ≤ Real.log d.D / Real.log (bS : ℝ) := by
    have hlogbS : 0 < Real.log (bS : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < bS))
    rw [le_div_iff₀ hlogbS]
    have hle : (bS : ℝ) ≤ d.D ^ (1 / d.S₀) := Nat.floor_le (by positivity)
    have hlog := Real.log_le_log (by exact_mod_cast (by omega : 0 < bS)) hle
    rw [Real.log_rpow (by linarith [d.hD])] at hlog
    have := mul_le_mul_of_nonneg_left hlog hS.le
    rwa [show d.S₀ * (1 / d.S₀ * Real.log d.D) = Real.log d.D by field_simp [hS.ne']] at this
  have hbase_S : linSum d.S₀ true (oddProd bS) d.D ≤ Fbar d.S₀ * oddDensity bS := by
    have hb1 := (abs_le.mp (betaSieve_base_bound d.hK d.hdim d.hS₀_ge true hbS_ge2 d.hD hsS_ge)).2
    have hF_anti := Fbar_antitone (Set.mem_Ici.mpr (by linarith [d.S₀_140] : 1 ≤ d.S₀))
      (Set.mem_Ici.mpr (by linarith [d.S₀_140])) hsS_ge
    rw [Fbar_tail (by linarith [d.S₀_140] : 22 ≤ Real.log d.D / Real.log (bS : ℝ))] at hF_anti
    nlinarith only [hb1, hF_anti, oddDensity_pos bS]
  set F := (oddProd d.b).primeFactors.filter (fun p ↦ bS < p)
  set F3 := (oddProd d.b).primeFactors.filter (fun p ↦ bS < p ∧ (p : ℝ) ^ 3 < d.D)
  have hF3_sub : F3 ⊆ F := fun p hp ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
  have hpeel_lb : (∑ p ∈ F3, (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
      fbar (Real.log d.D / Real.log (p : ℝ) - 1)) -
    (∑ p ∈ F, (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
      (d.C_err * hMinus (Real.log d.D / Real.log (p : ℝ) - 1) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ))) ≤
    ∑ p ∈ F3, (1 / (p.totient : ℝ)) * linSum d.S₀ false (oddProd (p - 1)) (d.D / p) := by
    have h1 : (∑ p ∈ F3, (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
          (fbar (Real.log d.D / Real.log (p : ℝ) - 1) -
            d.C_err * hMinus (Real.log d.D / Real.log (p : ℝ) - 1) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ))) ≤
        ∑ p ∈ F3, (1 / (p.totient : ℝ)) * linSum d.S₀ false (oddProd (p - 1)) (d.D / p) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hpP := (Finset.mem_filter.mp hp).1
      have hpb := (mem_primeFactors_oddProd.mp hpP).2.2
      have hp3 := (mem_primeFactors_oddProd.mp hpP).2.1
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
      have hsp3 : 3 ≤ Real.log d.D / Real.log (p : ℝ) :=
        hs3.trans (div_le_div_of_nonneg_left hL.le hlogp
          (Real.log_le_log (by positivity) (by exact_mod_cast hpb)))
      have hrl := d.rec_lower ih hpP hsp3
      have hstep := mul_le_mul_of_nonneg_left hrl (show 0 ≤ 1 / (p.totient : ℝ) by positivity)
      linarith
    have h2 : (∑ p ∈ F3, (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
          (d.C_err * hMinus (Real.log d.D / Real.log (p : ℝ) - 1) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ))) ≤
        ∑ p ∈ F, (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
          (d.C_err * hMinus (Real.log d.D / Real.log (p : ℝ) - 1) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hF3_sub fun p hp _ ↦ ?_
      have hpP := (Finset.mem_filter.mp hp).1
      have hpb := (mem_primeFactors_oddProd.mp hpP).2.2
      have hp3 := (mem_primeFactors_oddProd.mp hpP).2.1
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
      have hsp3 : 3 ≤ Real.log d.D / Real.log (p : ℝ) :=
        hs3.trans (div_le_div_of_nonneg_left hL.le hlogp
          (Real.log_le_log (by positivity) (by exact_mod_cast hpb)))
      have hDp_log : 0 < Real.log (d.D / p) := by
        rw [Real.log_div (by linarith [d.hD]) (by positivity)]
        have := (le_div_iff₀ hlogp).mp hsp3; nlinarith only [this, hlogp]
      exact mul_nonneg (mul_nonneg (by positivity) (oddDensity_pos _).le)
        (div_nonneg (mul_nonneg hCerr.le (hMinus_pos (by linarith)).le)
          (Real.rpow_pos_of_pos hDp_log _).le)
    have hsplit : (∑ p ∈ F3, (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
          (fbar (Real.log d.D / Real.log (p : ℝ) - 1) -
            d.C_err * hMinus (Real.log d.D / Real.log (p : ℝ) - 1) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ))) =
        (∑ p ∈ F3, (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
          fbar (Real.log d.D / Real.log (p : ℝ) - 1)) -
        (∑ p ∈ F3, (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
          (d.C_err * hMinus (Real.log d.D / Real.log (p : ℝ) - 1) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ))) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hF_diff : (∑ p ∈ F, (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
        fbar (Real.log d.D / Real.log (p : ℝ) - 1)) -
      (∑ p ∈ F3, (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
        fbar (Real.log d.D / Real.log (p : ℝ) - 1)) ≤ (4 / d.L) * oddDensity d.b := by
    rw [← Finset.sum_sdiff hF3_sub, add_sub_cancel_right]
    have hsub_b : F \ F3 ⊆ {d.b} := fun p hp ↦ by
      rw [Finset.mem_singleton]
      rcases Finset.mem_sdiff.mp hp with ⟨hpF, hpN3⟩
      rcases Finset.mem_filter.mp hpF with ⟨hpP, hpS⟩
      have hpb := (mem_primeFactors_oddProd.mp hpP).2.2
      by_contra hne
      have hlt : (p : ℝ) < (d.b : ℝ) := by exact_mod_cast (by omega : p < d.b)
      have hb3_le : (d.b : ℝ) ^ 3 ≤ d.D := by
        have hb_pos : (0 : ℝ) < d.b := by exact_mod_cast (show 0 < d.b by have := d.hb; omega)
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (d.b : ℝ) ^ 3),
          ← Real.exp_log (by linarith [d.hD] : 0 < d.D)]
        apply Real.exp_le_exp.mpr
        rw [Real.log_pow]
        have := (le_div_iff₀ d.logb_pos).mp hs3; norm_num; linarith
      have hp3_lt : (p : ℝ) ^ 3 < d.D :=
        lt_of_lt_of_le (pow_lt_pow_left₀ hlt (Nat.cast_nonneg p) (by norm_num)) hb3_le
      exact hpN3 (Finset.mem_filter.mpr ⟨hpP, hpS, hp3_lt⟩)
    have hb100 : (100 : ℝ) ≤ (d.b : ℝ) := by rw [← d.Du_b]; exact d.Du_ge100 (by linarith) d.hs_lt.le
    have hb_ge3 : 3 ≤ d.b := by exact_mod_cast (show (3 : ℝ) ≤ d.b by linarith)
    rcases (F \ F3).eq_empty_or_nonempty with hem | ⟨p, hp⟩
    · rw [hem, Finset.sum_empty]; exact mul_nonneg (by positivity) (oddDensity_pos d.b).le
    · have hp_eq : p = d.b := Finset.mem_singleton.mp (hsub_b hp)
      have heq_s : F \ F3 = {d.b} :=
        Finset.Subset.antisymm hsub_b (Finset.singleton_subset_iff.mpr (hp_eq ▸ hp))
      rw [heq_s, Finset.sum_singleton]
      have hb_mem := hp_eq ▸ hp
      have hpP := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb_mem).1).1
      have hbP := Nat.prime_of_mem_primeFactors hpP
      have htot_ge : d.L / 2 ≤ (d.b.totient : ℝ) := by
        rw [Nat.totient_prime hbP, Nat.cast_sub hbP.one_le, Nat.cast_one]
        have hnot3 : ¬ ((d.b : ℝ) ^ 3 < d.D) := fun h ↦
          (Finset.mem_sdiff.mp hb_mem).2
            (Finset.mem_filter.mpr ⟨hpP, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb_mem).1).2, h⟩)
        have hL_le3 : d.L ≤ 3 * Real.log (d.b : ℝ) := by
          have := Real.log_le_log (by linarith [d.hD]) (not_lt.mp hnot3)
          rw [Real.log_pow] at this; norm_num at this; exact this
        have h2 := Real.log_le_sub_one_of_pos (show 0 < (d.b : ℝ) / 10 by linarith)
        rw [Real.log_div (by linarith) (by norm_num)] at h2
        have hlog10 : Real.log 10 ≤ 9 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        linarith
      have hinv : 1 / (d.b.totient : ℝ) ≤ 2 / d.L := by
        rw [div_le_div_iff₀ (by linarith) hL]; linarith
      have hf1 : fbar (Real.log d.D / Real.log (d.b : ℝ) - 1) ≤ 1 := (fbar_bounds (by linarith [hs3])).2
      have hV2 : oddDensity (d.b - 1) ≤ 2 * oddDensity d.b := oddDensity_pred_le_two_mul hb_ge3
      have hstep1 : (1 / (d.b.totient : ℝ)) * oddDensity (d.b - 1) *
          fbar (Real.log d.D / Real.log (d.b : ℝ) - 1) ≤ (1 / (d.b.totient : ℝ)) * oddDensity (d.b - 1) := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hf1 (mul_nonneg (by positivity) (oddDensity_pos (d.b - 1)).le)
      have hstep2 : (1 / (d.b.totient : ℝ)) * oddDensity (d.b - 1) ≤ (2 / d.L) * (2 * oddDensity d.b) :=
        mul_le_mul hinv hV2 (oddDensity_pos (d.b - 1)).le (by positivity)
      calc (1 / (d.b.totient : ℝ)) * oddDensity (d.b - 1) * fbar (Real.log d.D / Real.log (d.b : ℝ) - 1)
          ≤ (1 / (d.b.totient : ℝ)) * oddDensity (d.b - 1) := hstep1
        _ ≤ (2 / d.L) * (2 * oddDensity d.b) := hstep2
        _ = (4 / d.L) * oddDensity d.b := by ring
  have hmono_f : MonotoneOn (fun t ↦ fbar (t - 1)) (Set.Icc d.s d.S₀) :=
    fun x hx y hy hxy ↦ fbar_monotone (Set.mem_Ici.mpr (by linarith [hx.1]))
      (Set.mem_Ici.mpr (by linarith [hy.1])) (by linarith)
  have hB_f : ∀ t ∈ Set.Icc d.s d.S₀, |fbar (t - 1)| ≤ 2 := fun t ht ↦ by
    have ⟨hlo, hhi⟩ := fbar_bounds (by linarith [ht.1] : 2 ≤ t - 1)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hbkt_f := bucket_sum_monotone_ge d.hMert hCM d.M_ge1 (by linarith [d.hD]) (by linarith) d.hs_lt.le le_rfl
    ((by norm_num : (3 : ℝ) ≤ 100).trans (d.Du_ge100 (by linarith [d.S₀_140]) le_rfl)) hmono_f hB_f
  have h0_eq : ⌊d.D ^ (1 / (d.s + (0 : ℕ) * ((d.S₀ - d.s) / (d.M : ℝ))))⌋₊ = d.b := by
    rw [Nat.cast_zero, zero_mul, add_zero, d.floor_s]
  have hMne : (d.M : ℝ) ≠ 0 := by exact_mod_cast (show d.M ≠ 0 by have := d.M_ge1; omega)
  have hM_eq : ⌊d.D ^ (1 / (d.s + (d.M : ℝ) * ((d.S₀ - d.s) / (d.M : ℝ))))⌋₊ = bS := by
    dsimp only [bS]; congr 3; field_simp [hMne]; ring
  dsimp only at hbkt_f
  simp only [h0_eq, hM_eq] at hbkt_f
  have htel_f := sum_mul_fbar_ge d.M_ge1 hs3 d.hs_lt.le
  have hΔ_le : (d.S₀ - d.s) / (d.M : ℝ) ≤ 2 * d.S₀ / d.L ^ (1 / 2 : ℝ) := by
    have := mul_le_mul_of_nonneg_left d.inv_M_le (show 0 ≤ d.S₀ - d.s by linarith [d.hs_lt])
    have h1 : (d.S₀ - d.s) * (2 / d.L ^ (1 / 2 : ℝ)) ≤ d.S₀ * (2 / d.L ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [show (d.S₀ - d.s) * (1 / (d.M : ℝ)) = (d.S₀ - d.s) / (d.M : ℝ) by ring,
      show d.S₀ * (2 / d.L ^ (1 / 2 : ℝ)) = 2 * d.S₀ / d.L ^ (1 / 2 : ℝ) by ring]
  have hmS := oddDensity_mertens_rpow d.hMert (by linarith [d.hD]) hS
    ((by norm_num : (3 : ℝ) ≤ 100).trans (d.Du_ge100 (by linarith [d.S₀_140]) le_rfl))
  have hmb := oddDensity_mertens_rpow d.hMert (by linarith [d.hD]) (by linarith : 0 < d.s)
    ((by norm_num : (3 : ℝ) ≤ 100).trans (d.Du_ge100 (by linarith) d.hs_lt.le))
  rw [d.floor_s] at hmb
  have hFS_bounds := Fbar_bounds (by linarith [d.S₀_140] : 1 ≤ d.S₀)
  have hFs_bounds := Fbar_bounds (by linarith : 1 ≤ d.s)
  have hVb_lo := (d.mert_b (by linarith)).1
  have hmain_comb : Fbar d.S₀ * oddDensity bS -
      ((cOdd / d.L) * (d.S₀ * Fbar d.S₀ - d.s * Fbar d.s - 3 * ((d.S₀ - d.s) / (d.M : ℝ))) -
        (2 * d.C_M * 2 * (d.M : ℝ) * d.S₀ ^ 2) / d.L ^ 2) + (4 / d.L) * oddDensity d.b ≤
      Fbar d.s * oddDensity d.b + (d.C_main / d.L ^ (1 / 2 : ℝ)) * oddDensity d.b := by
    have hA : 0 < A_bar := by unfold A_bar; norm_num
    have h1 : Fbar d.S₀ * oddDensity bS - (cOdd / d.L) * (d.S₀ * Fbar d.S₀ - d.s * Fbar d.s) -
        Fbar d.s * oddDensity d.b ≤ A_bar * (d.C_M * d.S₀ ^ 2 / d.L ^ 2) + A_bar * (d.C_M * d.s ^ 2 / d.L ^ 2) := by
      have ha := mul_le_mul_of_nonneg_left (abs_le.mp hmS).2 (by linarith : 0 ≤ Fbar d.S₀)
      have hb' := mul_le_mul_of_nonneg_left (abs_le.mp hmb).1 (by linarith : 0 ≤ Fbar d.s)
      have hF1 := mul_le_mul_of_nonneg_right hFS_bounds.2 (show 0 ≤ d.C_M * d.S₀ ^ 2 / d.L ^ 2 by positivity)
      have hF2 := mul_le_mul_of_nonneg_right hFs_bounds.2 (show 0 ≤ d.C_M * d.s ^ 2 / d.L ^ 2 by positivity)
      linarith [show (cOdd / Real.log d.D) * (d.S₀ * Fbar d.S₀ - d.s * Fbar d.s) =
        Fbar d.S₀ * (cOdd * d.S₀ / Real.log d.D) - Fbar d.s * (cOdd * d.s / Real.log d.D) by ring]
    have h2 : A_bar * (d.C_M * d.S₀ ^ 2 / d.L ^ 2) + A_bar * (d.C_M * d.s ^ 2 / d.L ^ 2) ≤
        2 * A_bar * d.C_M * d.S₀ ^ 2 / d.L ^ 2 := by
      have hs2 : d.s ^ 2 ≤ d.S₀ ^ 2 := sq_le_sq' (by linarith [d.S₀_pos]) d.hs_lt.le
      have : A_bar * (d.C_M * d.s ^ 2 / d.L ^ 2) ≤ A_bar * (d.C_M * d.S₀ ^ 2 / d.L ^ 2) := by gcongr
      linarith [show A_bar * (d.C_M * d.S₀ ^ 2 / d.L ^ 2) + A_bar * (d.C_M * d.S₀ ^ 2 / d.L ^ 2) =
        2 * A_bar * d.C_M * d.S₀ ^ 2 / d.L ^ 2 by ring]
    have h3 : (2 * d.C_M * 2 * (d.M : ℝ) * d.S₀ ^ 2) / d.L ^ 2 ≤ 4 * d.C_M * d.S₀ ^ 2 / (d.L ^ (1 / 2 : ℝ) * d.L) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hML : (d.M : ℝ) * d.L ^ (1 / 2 : ℝ) ≤ d.L := by
        have := mul_le_mul_of_nonneg_right d.M_le (Real.rpow_nonneg hL.le (1 / 2 : ℝ))
        rwa [d.Lhalf_mul] at this
      have hstep := mul_le_mul_of_nonneg_left hML (show 0 ≤ 4 * d.C_M * d.S₀ ^ 2 * d.L by positivity)
      linarith only [hstep, show 2 * d.C_M * 2 * (d.M : ℝ) * d.S₀ ^ 2 * (d.L ^ (1 / 2 : ℝ) * d.L) =
        4 * d.C_M * d.S₀ ^ 2 * d.L * ((d.M : ℝ) * d.L ^ (1 / 2 : ℝ)) by ring,
        show 4 * d.C_M * d.S₀ ^ 2 * d.L * d.L = 4 * d.C_M * d.S₀ ^ 2 * d.L ^ 2 by ring]
    have h4 : (cOdd / d.L) * (3 * ((d.S₀ - d.s) / (d.M : ℝ))) ≤ 6 * cOdd * d.S₀ / (d.L ^ (1 / 2 : ℝ) * d.L) := by
      have := mul_le_mul_of_nonneg_left hΔ_le (show 0 ≤ 3 * (cOdd / d.L) by positivity)
      linarith [show 3 * (cOdd / d.L) * (2 * d.S₀ / d.L ^ (1 / 2 : ℝ)) =
        6 * cOdd * d.S₀ / (d.L ^ (1 / 2 : ℝ) * d.L) by ring]
    have h5 : 2 * A_bar * d.C_M * d.S₀ ^ 2 / d.L ^ 2 ≤
        2 * A_bar * d.C_M * d.S₀ ^ 2 / (d.L ^ (1 / 2 : ℝ) * d.L) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [d.Lhalf_le_L, hL])
    have h6 : 4 / d.L ≤ 4 / d.L ^ (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith [d.Lhalf_ge_10]) d.Lhalf_le_L
    have h7 : (2 * A_bar * d.C_M * d.S₀ ^ 2 + 4 * d.C_M * d.S₀ ^ 2 + 6 * cOdd * d.S₀) / (d.L ^ (1 / 2 : ℝ) * d.L) ≤
        ((d.C_main - 4) / d.L ^ (1 / 2 : ℝ)) * oddDensity d.b := by
      have hnum : 2 * A_bar * d.C_M * d.S₀ ^ 2 + 4 * d.C_M * d.S₀ ^ 2 + 6 * cOdd * d.S₀ ≤
          (d.C_main - 4) * ((3999 / 4000) * cOdd * d.s) := by
        have hC_ge : 100 * (A_bar + 4) * (d.C_M + 1) * (cOdd + 1) * d.S₀ ^ 3 / cOdd ≤ d.C_main - 4 := by
          linarith [d.hCmain_ge]
        have h1' := mul_le_mul_of_nonneg_right hC_ge hc.le
        rw [div_mul_cancel₀ _ hc.ne'] at h1'
        have hS1 : 1 ≤ d.S₀ ^ 2 := by nlinarith only [d.S₀_140]
        have hS2 : d.S₀ ^ 2 ≤ d.S₀ ^ 3 := by nlinarith only [d.S₀_140, hS1]
        have hS1' : d.S₀ ≤ d.S₀ ^ 3 := by nlinarith only [d.S₀_140, hS1]
        have hprod1 : 2 * A_bar * d.C_M * d.S₀ ^ 2 + 4 * d.C_M * d.S₀ ^ 2 ≤
            50 * (A_bar + 4) * (d.C_M + 1) * d.S₀ ^ 3 := by
          have hc1 : 2 * A_bar * d.C_M + 4 * d.C_M ≤ 50 * (A_bar + 4) * (d.C_M + 1) := by
            nlinarith only [hA, hCM]
          have hstep := (mul_le_mul_of_nonneg_right hc1 (sq_nonneg d.S₀)).trans
            (mul_le_mul_of_nonneg_left hS2 (by positivity))
          linarith only [hstep, show (2 * A_bar * d.C_M + 4 * d.C_M) * d.S₀ ^ 2 =
            2 * A_bar * d.C_M * d.S₀ ^ 2 + 4 * d.C_M * d.S₀ ^ 2 by ring]
        have hprod2 : 6 * cOdd * d.S₀ ≤ 50 * (A_bar + 4) * (d.C_M + 1) * cOdd * d.S₀ ^ 3 := by
          have hc2 : 6 ≤ 50 * (A_bar + 4) * (d.C_M + 1) := by nlinarith only [hA, hCM]
          have hstep : 6 * d.S₀ ≤ 50 * (A_bar + 4) * (d.C_M + 1) * d.S₀ ^ 3 :=
            (mul_le_mul_of_nonneg_right hc2 hS.le).trans (mul_le_mul_of_nonneg_left hS1' (by positivity))
          have hstep2 := mul_le_mul_of_nonneg_right hstep hc.le
          linarith only [hstep2, show 6 * d.S₀ * cOdd = 6 * cOdd * d.S₀ by ring,
            show 50 * (A_bar + 4) * (d.C_M + 1) * d.S₀ ^ 3 * cOdd =
              50 * (A_bar + 4) * (d.C_M + 1) * cOdd * d.S₀ ^ 3 by ring]
        have hprod : 2 * A_bar * d.C_M * d.S₀ ^ 2 + 4 * d.C_M * d.S₀ ^ 2 + 6 * cOdd * d.S₀ ≤
            50 * (A_bar + 4) * (d.C_M + 1) * (cOdd + 1) * d.S₀ ^ 3 := by linarith only [hprod1, hprod2]
        have hC_pos : 0 ≤ (d.C_main - 4) * cOdd := by
          have : 0 ≤ 100 * (A_bar + 4) * (d.C_M + 1) * (cOdd + 1) * d.S₀ ^ 3 := by positivity
          linarith only [h1', this]
        nlinarith only [h1', hprod, hC_pos, hs3]
      have hstep := div_le_div_of_nonneg_right hnum (show 0 ≤ d.L ^ (1 / 2 : ℝ) * d.L by positivity)
      rw [show ((d.C_main - 4) * ((3999 / 4000) * cOdd * d.s)) / (d.L ^ (1 / 2 : ℝ) * d.L) =
          ((d.C_main - 4) / d.L ^ (1 / 2 : ℝ)) * ((3999 / 4000) * (cOdd * d.s / d.L)) by ring] at hstep
      have hCm4 : 0 ≤ d.C_main - 4 := by
        have : 0 ≤ 100 * (A_bar + 4) * (d.C_M + 1) * (cOdd + 1) * d.S₀ ^ 3 / cOdd := by positivity
        linarith only [d.hCmain_ge, this]
      exact hstep.trans (mul_le_mul_of_nonneg_left hVb_lo (div_nonneg hCm4 (by linarith [d.Lhalf_ge_10])))
    have h6' := mul_le_mul_of_nonneg_right h6 (oddDensity_pos d.b).le
    linarith [show (2 * A_bar * d.C_M * d.S₀ ^ 2 + 4 * d.C_M * d.S₀ ^ 2 + 6 * cOdd * d.S₀) / (d.L ^ (1 / 2 : ℝ) * d.L) =
      2 * A_bar * d.C_M * d.S₀ ^ 2 / (d.L ^ (1 / 2 : ℝ) * d.L) +
      4 * d.C_M * d.S₀ ^ 2 / (d.L ^ (1 / 2 : ℝ) * d.L) +
      6 * cOdd * d.S₀ / (d.L ^ (1 / 2 : ℝ) * d.L) by ring,
      show ((d.C_main - 4) / d.L ^ (1 / 2 : ℝ)) * oddDensity d.b + (4 / d.L ^ (1 / 2 : ℝ)) * oddDensity d.b =
      (d.C_main / d.L ^ (1 / 2 : ℝ)) * oddDensity d.b by ring]
  have herr := d.peel_err_ge3 hs3
  have hh_eq : hPlus d.s = Real.exp (3 - d.s) := by unfold hPlus; exact ite_eq_right (not_lt.mpr hs3)
  rw [hh_eq]
  have habs_s : d.C_main / d.L ^ (1 / 2 : ℝ) ≤ (3 / 100) * (d.C_err * Real.exp (3 - d.s) / d.L ^ (1 / 10 : ℝ)) := by
    have he_le : Real.exp (3 - d.S₀) ≤ Real.exp (3 - d.s) := Real.exp_le_exp.mpr (by linarith [d.hs_lt])
    have h1 : (1 / 1000) * d.C_err * Real.exp (3 - d.S₀) / d.L ^ (1 / 10 : ℝ) ≤
        (3 / 100) * (d.C_err * Real.exp (3 - d.s) / d.L ^ (1 / 10 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left he_le (show 0 ≤ d.C_err / d.L ^ (1 / 10 : ℝ) by positivity)
      have hpos : 0 ≤ d.C_err * Real.exp (3 - d.s) / d.L ^ (1 / 10 : ℝ) := by positivity
      linarith [hpos, show d.C_err / d.L ^ (1 / 10 : ℝ) * Real.exp (3 - d.S₀) =
        d.C_err * Real.exp (3 - d.S₀) / d.L ^ (1 / 10 : ℝ) by ring,
        show d.C_err / d.L ^ (1 / 10 : ℝ) * Real.exp (3 - d.s) =
        d.C_err * Real.exp (3 - d.s) / d.L ^ (1 / 10 : ℝ) by ring,
        show (1 / 1000) * d.C_err * Real.exp (3 - d.S₀) / d.L ^ (1 / 10 : ℝ) =
        (1 / 1000) * (d.C_err * Real.exp (3 - d.S₀) / d.L ^ (1 / 10 : ℝ)) by ring]
    exact d.main_absorb.trans h1
  have habs_s' := mul_le_mul_of_nonneg_right habs_s (oddDensity_pos d.b).le
  have htel_mul := mul_le_mul_of_nonneg_left htel_f (show 0 ≤ cOdd / d.L by positivity)
  linarith

private lemma lower_lt3_err (d : LargeDData) (hs2 : 2 ≤ d.s) (hs3 : d.s < 3) :
    let b₃ := ⌊d.D ^ (1 / 3 : ℝ)⌋₊
    (d.C_err / d.L ^ (1 / 10 : ℝ)) * oddDensity b₃ +
      (d.C_err / d.L ^ (1 / 10 : ℝ)) * (1072 / 1000) *
        ((cOdd / d.L) * ((1 + (3 - d.s) / (d.M : ℝ)) * (305 / 100) * Real.log (2 / (d.s - 1))) +
          (1 / 5000) * Real.exp (3 - d.S₀) * (cOdd / d.L)) +
      (d.C_main / d.L ^ (1 / 2 : ℝ)) * oddDensity d.b ≤
      (d.C_err * hMinus d.s / d.L ^ (1 / 10 : ℝ)) * oddDensity d.b := by
  intro b₃
  have hc := cOdd_pos; have hL := d.L_pos; have hL10 := d.L10_pos; have hCerr := d.Cerr_pos
  have heS_le1 := d.eS_le1; have heS_pos := d.eS_pos
  have hV3_hi := (d.mert_tight (u := 3) (by norm_num) (by linarith [d.S₀_140])).2
  have hVb_lo := (d.mert_b (by linarith)).1
  have hΔ23 : (3 - d.s) / (d.M : ℝ) ≤ 1 / 50000 :=
    (d.Δ_small (by linarith) hs3.le (by linarith [d.S₀_140])).trans (by nlinarith only [heS_le1])
  have hlog_nn : 0 ≤ Real.log (2 / (d.s - 1)) :=
    Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
  have hh_eq : hMinus d.s = (305 / 100 + (345 / 100) * Real.log (2 / (d.s - 1))) / d.s := by
    unfold hMinus; exact ite_eq_left hs3
  rw [hh_eq]
  have h1 : oddDensity b₃ +
      (1072 / 1000) * ((cOdd / d.L) * ((1 + (3 - d.s) / (d.M : ℝ)) * (305 / 100) * Real.log (2 / (d.s - 1))) +
        (1 / 5000) * Real.exp (3 - d.S₀) * (cOdd / d.L)) ≤
      ((302 / 100 + (345 / 100) * Real.log (2 / (d.s - 1))) / d.s) * oddDensity d.b := by
    have ha : (4001 / 4000) * (cOdd * 3 / d.L) +
        (1072 / 1000) * ((cOdd / d.L) * ((1 + 1 / 50000) * (305 / 100) * Real.log (2 / (d.s - 1))) +
          (1 / 5000) * 1 * (cOdd / d.L)) ≤
        ((302 / 100 + (345 / 100) * Real.log (2 / (d.s - 1))) / d.s) * ((3999 / 4000) * (cOdd * d.s / d.L)) := by
      have hrew : ((302 / 100 + (345 / 100) * Real.log (2 / (d.s - 1))) / d.s) * ((3999 / 4000) * (cOdd * d.s / d.L)) =
          (3999 / 4000) * (302 / 100 + (345 / 100) * Real.log (2 / (d.s - 1))) * (cOdd / d.L) := by
        field_simp [show d.s ≠ 0 by linarith, d.logb_pos.ne', hL.ne']
      have hrew2 : (4001 / 4000) * (cOdd * 3 / d.L) = (12003 / 4000) * (cOdd / d.L) := by ring
      rw [hrew, hrew2]; nlinarith only [hlog_nn, show 0 < cOdd / d.L by positivity]
    have hb' : (1072 / 1000) * ((cOdd / d.L) * ((1 + (3 - d.s) / (d.M : ℝ)) * (305 / 100) * Real.log (2 / (d.s - 1))) +
          (1 / 5000) * Real.exp (3 - d.S₀) * (cOdd / d.L)) ≤
        (1072 / 1000) * ((cOdd / d.L) * ((1 + 1 / 50000) * (305 / 100) * Real.log (2 / (d.s - 1))) +
          (1 / 5000) * 1 * (cOdd / d.L)) := by
      have hc1 := mul_le_mul_of_nonneg_right hΔ23 (show 0 ≤ (305 / 100) * Real.log (2 / (d.s - 1)) by positivity)
      have hc2 : (1 / 5000) * Real.exp (3 - d.S₀) * (cOdd / d.L) ≤ (1 / 5000) * 1 * (cOdd / d.L) := by
        nlinarith only [heS_le1, show 0 < cOdd / d.L by positivity]
      nlinarith only [hc1, hc2, show 0 < cOdd / d.L by positivity]
    have hc' := mul_le_mul_of_nonneg_left hVb_lo
      (show 0 ≤ (302 / 100 + (345 / 100) * Real.log (2 / (d.s - 1))) / d.s by positivity)
    linarith
  have h1' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ d.C_err / d.L ^ (1 / 10 : ℝ) by positivity)
  have h2 : d.C_main / d.L ^ (1 / 2 : ℝ) ≤ (3 / 100) / d.s * (d.C_err / d.L ^ (1 / 10 : ℝ)) := by
    have ha : (1 / 1000) * Real.exp (3 - d.S₀) ≤ (3 / 100) / d.s := by
      rw [le_div_iff₀ (by linarith)]; nlinarith only [heS_pos, heS_le1, hs3]
    have hb' := mul_le_mul_of_nonneg_left ha (show 0 ≤ d.C_err / d.L ^ (1 / 10 : ℝ) by positivity)
    exact d.main_absorb.trans (by linarith [show d.C_err / d.L ^ (1 / 10 : ℝ) * ((1 / 1000) * Real.exp (3 - d.S₀)) =
      (1 / 1000) * d.C_err * Real.exp (3 - d.S₀) / d.L ^ (1 / 10 : ℝ) by ring,
      show d.C_err / d.L ^ (1 / 10 : ℝ) * ((3 / 100) / d.s) = (3 / 100) / d.s * (d.C_err / d.L ^ (1 / 10 : ℝ)) by ring])
  have h2' := mul_le_mul_of_nonneg_right h2 (oddDensity_pos d.b).le
  linarith [show (d.C_err / d.L ^ (1 / 10 : ℝ)) *
      (((302 / 100 + (345 / 100) * Real.log (2 / (d.s - 1))) / d.s) * oddDensity d.b) +
      (3 / 100) / d.s * (d.C_err / d.L ^ (1 / 10 : ℝ)) * oddDensity d.b =
      (d.C_err * ((305 / 100 + (345 / 100) * Real.log (2 / (d.s - 1))) / d.s) / d.L ^ (1 / 10 : ℝ)) * oddDensity d.b by ring]

private lemma lower_lt3_main (d : LargeDData) (hs2 : 2 ≤ d.s) (hs3 : d.s < 3) :
    fbar d.s * oddDensity d.b - (d.C_main / d.L ^ (1 / 2 : ℝ)) * oddDensity d.b ≤
      fbar 3 * oddDensity ⌊d.D ^ (1 / 3 : ℝ)⌋₊ -
        ((cOdd / d.L) * (3 * fbar 3 - d.s * fbar d.s + A_bar * ((3 - d.s) / (d.M : ℝ))) +
          (2 * d.C_M * A_bar * (d.M : ℝ) * d.S₀ ^ 2) / d.L ^ 2) := by
  have hc := cOdd_pos; have hCM := d.hCM; have hD := d.hD; have hL := d.L_pos
  have hS := d.S₀_pos; have hCmain := d.Cmain_pos
  have hΔ23_L : (3 - d.s) / (d.M : ℝ) ≤ 2 * d.S₀ / d.L ^ (1 / 2 : ℝ) := by
    have := mul_le_mul_of_nonneg_left d.inv_M_le (show 0 ≤ 3 - d.s by linarith)
    have h1 : (3 - d.s) * (2 / d.L ^ (1 / 2 : ℝ)) ≤ d.S₀ * (2 / d.L ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [d.S₀_140]) (by positivity)
    linarith [show (3 - d.s) * (1 / (d.M : ℝ)) = (3 - d.s) / (d.M : ℝ) by ring,
      show d.S₀ * (2 / d.L ^ (1 / 2 : ℝ)) = 2 * d.S₀ / d.L ^ (1 / 2 : ℝ) by ring]
  have hm3 := oddDensity_mertens_rpow d.hMert (by linarith [d.hD]) (by norm_num : (0 : ℝ) < 3)
    ((by norm_num : (3 : ℝ) ≤ 100).trans (d.Du_ge100 (u := 3) (by norm_num) (by linarith [d.S₀_140])))
  have hmb := oddDensity_mertens_rpow d.hMert (by linarith [d.hD]) (by linarith : 0 < d.s)
    ((by norm_num : (3 : ℝ) ≤ 100).trans (d.Du_ge100 (by linarith) d.hs_lt.le))
  rw [d.floor_s] at hmb
  have hVb_lo := (d.mert_b (by linarith)).1
  have hA : 0 < A_bar := by unfold A_bar; norm_num
  have hf3_abs : |fbar 3| ≤ 2 := by
    have ⟨hlo, hhi⟩ := fbar_bounds (by norm_num : (2 : ℝ) ≤ 3); exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hfs_abs : |fbar d.s| ≤ 2 := by
    have ⟨hlo, hhi⟩ := fbar_bounds hs2; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 : fbar d.s * oddDensity d.b - fbar 3 * oddDensity ⌊d.D ^ (1 / 3 : ℝ)⌋₊ +
      (cOdd / d.L) * (3 * fbar 3 - d.s * fbar d.s) ≤ 2 * (d.C_M * 9 / d.L ^ 2) + 2 * (d.C_M * d.s ^ 2 / d.L ^ 2) := by
    have hrew : fbar d.s * oddDensity d.b - fbar 3 * oddDensity ⌊d.D ^ (1 / 3 : ℝ)⌋₊ +
        (cOdd / d.L) * (3 * fbar 3 - d.s * fbar d.s) =
        fbar d.s * (oddDensity d.b - cOdd * d.s / d.L) - fbar 3 * (oddDensity ⌊d.D ^ (1 / 3 : ℝ)⌋₊ - cOdd * 3 / d.L) := by ring
    rw [hrew]
    have ha : fbar d.s * (oddDensity d.b - cOdd * d.s / d.L) ≤ 2 * (d.C_M * d.s ^ 2 / d.L ^ 2) := by
      refine (le_abs_self _).trans ?_; rw [abs_mul]
      exact mul_le_mul hfs_abs hmb (abs_nonneg _) (by norm_num)
    have hb' : -(fbar 3 * (oddDensity ⌊d.D ^ (1 / 3 : ℝ)⌋₊ - cOdd * 3 / d.L)) ≤ 2 * (d.C_M * 9 / d.L ^ 2) := by
      refine (neg_le_abs _).trans ?_; rw [abs_mul]
      exact mul_le_mul hf3_abs (by norm_num at hm3; exact hm3) (abs_nonneg _) (by norm_num)
    linarith
  have h2 : 2 * (d.C_M * 9 / d.L ^ 2) + 2 * (d.C_M * d.s ^ 2 / d.L ^ 2) ≤
      36 * d.C_M / (d.L ^ (1 / 2 : ℝ) * d.L) := by
    have ha : 2 * (d.C_M * 9 / d.L ^ 2) + 2 * (d.C_M * d.s ^ 2 / d.L ^ 2) ≤ 36 * d.C_M / d.L ^ 2 := by
      have : d.s ^ 2 ≤ 9 := by nlinarith only [hs2, hs3]
      have : 2 * (d.C_M * d.s ^ 2 / d.L ^ 2) ≤ 2 * (d.C_M * 9 / d.L ^ 2) := by gcongr
      linarith [show 2 * (d.C_M * 9 / d.L ^ 2) + 2 * (d.C_M * 9 / d.L ^ 2) = 36 * d.C_M / d.L ^ 2 by ring]
    exact ha.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith only [d.Lhalf_le_L, hL]))
  have h3 : (2 * d.C_M * A_bar * (d.M : ℝ) * d.S₀ ^ 2) / d.L ^ 2 ≤
      2 * A_bar * d.C_M * d.S₀ ^ 2 / (d.L ^ (1 / 2 : ℝ) * d.L) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hML : (d.M : ℝ) * d.L ^ (1 / 2 : ℝ) ≤ d.L := by
      have := mul_le_mul_of_nonneg_right d.M_le (Real.rpow_nonneg hL.le (1 / 2 : ℝ))
      rwa [d.Lhalf_mul] at this
    have hstep := mul_le_mul_of_nonneg_left hML (show 0 ≤ 2 * A_bar * d.C_M * d.S₀ ^ 2 * d.L by positivity)
    linarith only [hstep, show 2 * d.C_M * A_bar * (d.M : ℝ) * d.S₀ ^ 2 * (d.L ^ (1 / 2 : ℝ) * d.L) =
      2 * A_bar * d.C_M * d.S₀ ^ 2 * d.L * ((d.M : ℝ) * d.L ^ (1 / 2 : ℝ)) by ring,
      show 2 * A_bar * d.C_M * d.S₀ ^ 2 * d.L * d.L = 2 * A_bar * d.C_M * d.S₀ ^ 2 * d.L ^ 2 by ring]
  have h4 : (cOdd / d.L) * (A_bar * ((3 - d.s) / (d.M : ℝ))) ≤
      2 * A_bar * cOdd * d.S₀ / (d.L ^ (1 / 2 : ℝ) * d.L) := by
    have := mul_le_mul_of_nonneg_left hΔ23_L (show 0 ≤ A_bar * (cOdd / d.L) by positivity)
    linarith [show A_bar * (cOdd / d.L) * (2 * d.S₀ / d.L ^ (1 / 2 : ℝ)) =
      2 * A_bar * cOdd * d.S₀ / (d.L ^ (1 / 2 : ℝ) * d.L) by ring]
  have h5 : (36 * d.C_M + 2 * A_bar * d.C_M * d.S₀ ^ 2 + 2 * A_bar * cOdd * d.S₀) / (d.L ^ (1 / 2 : ℝ) * d.L) ≤
      (d.C_main / d.L ^ (1 / 2 : ℝ)) * oddDensity d.b := by
    have hnum : 36 * d.C_M + 2 * A_bar * d.C_M * d.S₀ ^ 2 + 2 * A_bar * cOdd * d.S₀ ≤
        d.C_main * ((3999 / 4000) * cOdd * d.s) := by
      have hC_ge : 100 * (A_bar + 4) * (d.C_M + 1) * (cOdd + 1) * d.S₀ ^ 3 / cOdd ≤ d.C_main := by
        linarith [d.hCmain_ge]
      have h1' := mul_le_mul_of_nonneg_right hC_ge hc.le
      rw [div_mul_cancel₀ _ hc.ne'] at h1'
      have hS0 : 1 ≤ d.S₀ ^ 2 := by nlinarith only [d.S₀_140]
      have hS2 : d.S₀ ^ 2 ≤ d.S₀ ^ 3 := by nlinarith only [d.S₀_140, hS0]
      have hS1 : d.S₀ ≤ d.S₀ ^ 3 := by nlinarith only [d.S₀_140, hS0]
      have hC_pos : 0 ≤ d.C_main * cOdd := by nlinarith only [hCmain, hc]
      have h2a : 36 * d.C_M + 2 * A_bar * d.C_M * d.S₀ ^ 2 ≤ 50 * (A_bar + 4) * (d.C_M + 1) * d.S₀ ^ 3 := by
        have hc1 : 36 * d.C_M + 2 * A_bar * d.C_M ≤ 50 * (A_bar + 4) * (d.C_M + 1) := by
          nlinarith only [hA, hCM]
        have h36 : 36 * d.C_M ≤ 36 * d.C_M * d.S₀ ^ 2 :=
          le_mul_of_one_le_right (by positivity) hS0
        have hstep := (mul_le_mul_of_nonneg_right hc1 (sq_nonneg d.S₀)).trans
          (mul_le_mul_of_nonneg_left hS2 (by positivity))
        linarith only [h36, hstep, show (36 * d.C_M + 2 * A_bar * d.C_M) * d.S₀ ^ 2 =
          36 * d.C_M * d.S₀ ^ 2 + 2 * A_bar * d.C_M * d.S₀ ^ 2 by ring]
      have h2b : 2 * A_bar * cOdd * d.S₀ ≤ 50 * (A_bar + 4) * (d.C_M + 1) * cOdd * d.S₀ ^ 3 := by
        have hc2 : 2 * A_bar ≤ 50 * (A_bar + 4) * (d.C_M + 1) := by nlinarith only [hA, hCM]
        have hstep : 2 * A_bar * d.S₀ ≤ 50 * (A_bar + 4) * (d.C_M + 1) * d.S₀ ^ 3 :=
          (mul_le_mul_of_nonneg_right hc2 hS.le).trans (mul_le_mul_of_nonneg_left hS1 (by positivity))
        have hstep2 := mul_le_mul_of_nonneg_right hstep hc.le
        linarith only [hstep2, show 2 * A_bar * d.S₀ * cOdd = 2 * A_bar * cOdd * d.S₀ by ring,
          show 50 * (A_bar + 4) * (d.C_M + 1) * d.S₀ ^ 3 * cOdd =
            50 * (A_bar + 4) * (d.C_M + 1) * cOdd * d.S₀ ^ 3 by ring]
      have h2c : 36 * d.C_M + 2 * A_bar * d.C_M * d.S₀ ^ 2 + 2 * A_bar * cOdd * d.S₀ ≤
          50 * (A_bar + 4) * (d.C_M + 1) * (cOdd + 1) * d.S₀ ^ 3 := by linarith only [h2a, h2b]
      nlinarith only [h1', h2c, hC_pos, hs2]
    have hstep := div_le_div_of_nonneg_right hnum (show 0 ≤ d.L ^ (1 / 2 : ℝ) * d.L by positivity)
    rw [show (d.C_main * ((3999 / 4000) * cOdd * d.s)) / (d.L ^ (1 / 2 : ℝ) * d.L) =
        (d.C_main / d.L ^ (1 / 2 : ℝ)) * ((3999 / 4000) * (cOdd * d.s / d.L)) by ring] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left hVb_lo (by positivity))
  linarith [show (36 * d.C_M + 2 * A_bar * d.C_M * d.S₀ ^ 2 + 2 * A_bar * cOdd * d.S₀) / (d.L ^ (1 / 2 : ℝ) * d.L) =
    36 * d.C_M / (d.L ^ (1 / 2 : ℝ) * d.L) +
    2 * A_bar * d.C_M * d.S₀ ^ 2 / (d.L ^ (1 / 2 : ℝ) * d.L) +
    2 * A_bar * cOdd * d.S₀ / (d.L ^ (1 / 2 : ℝ) * d.L) by ring]

private lemma lower_lt3 (d : LargeDData) (ih : IHPred d.S₀ d.C_err d.b) (hs2 : 2 ≤ d.s) (hs3 : d.s < 3) :
    (fbar d.s - d.C_err * hMinus d.s / d.L ^ (1 / 10 : ℝ)) * oddDensity d.b ≤
      linSum d.S₀ false (oddProd d.b) d.D := by
  have hc := cOdd_pos; have hCM := d.hCM; have hD := d.hD; have hL := d.L_pos; have hL10 := d.L10_pos
  have hCerr := d.Cerr_pos; have hS := d.S₀_pos; have hCmain := d.Cmain_pos; have heS_le1 := d.eS_le1
  set b₃ := ⌊d.D ^ (1 / 3 : ℝ)⌋₊
  have hb3_lt : b₃ < d.b := by
    have h1 : d.D ^ (1 / 3 : ℝ) < (d.b : ℝ) := by
      rw [← d.Du_b]
      exact Real.rpow_lt_rpow_of_exponent_lt (by linarith [d.hD])
        (one_div_lt_one_div_of_lt (by linarith) hs3)
    exact (Nat.floor_lt (by positivity)).mpr h1
  have hb3_ge2 : 2 ≤ b₃ := Nat.le_floor ((by norm_num : (2 : ℝ) ≤ 100).trans
    (d.Du_ge100 (u := 3) (by norm_num) (by linarith [d.S₀_140])))
  have hpeel := (linSum_peel_Ioc (S₀ := d.S₀) (D := d.D) (b₀ := b₃) d.b hb3_lt.le fun p _ hgt ↦ by
    have h1 : d.D ^ (1 / 3 : ℝ) < (p : ℝ) := Nat.lt_of_floor_lt hgt
    have h2 : d.D ^ (1 / d.S₀) < (p : ℝ) :=
      lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by linarith [d.hD])
        (one_div_le_one_div_of_le (by norm_num) (by linarith [d.S₀_140]))) h1
    have h3 := Real.rpow_lt_rpow (by positivity) h2 hS
    rwa [← Real.rpow_mul (by linarith [d.hD]), one_div_mul_cancel hS.ne', Real.rpow_one] at h3).2
  have hs3_ge : 3 ≤ Real.log d.D / Real.log (b₃ : ℝ) := by
    have hlogb3 : 0 < Real.log (b₃ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b₃))
    rw [le_div_iff₀ hlogb3]
    have hle : (b₃ : ℝ) ≤ d.D ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have hlog := Real.log_le_log (by exact_mod_cast (by omega : 0 < b₃)) hle
    rw [Real.log_rpow (by linarith [d.hD])] at hlog; linarith
  have hih3 := (ih b₃ hb3_lt d.D hb3_ge2 d.hD).2 (by linarith)
  have hf3 : fbar 3 ≤ fbar (Real.log d.D / Real.log (b₃ : ℝ)) :=
    fbar_monotone (Set.mem_Ici.mpr (by norm_num : (2 : ℝ) ≤ 3)) (Set.mem_Ici.mpr (by linarith)) hs3_ge
  have hh3 : hMinus (Real.log d.D / Real.log (b₃ : ℝ)) ≤ 1 := by
    have := hMinus_antitone (Set.mem_Ici.mpr (by norm_num : (2 : ℝ) ≤ 3))
      (Set.mem_Ici.mpr (by linarith)) hs3_ge
    have h3 : hMinus 3 = 1 := by unfold hMinus; rw [ite_eq_right (by norm_num), sub_self, Real.exp_zero]
    rwa [h3] at this
  have hbase3 : (fbar 3 - d.C_err / d.L ^ (1 / 10 : ℝ)) * oddDensity b₃ ≤
      linSum d.S₀ false (oddProd b₃) d.D := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (oddDensity_pos b₃).le) hih3
    have : d.C_err * hMinus (Real.log d.D / Real.log (b₃ : ℝ)) / d.L ^ (1 / 10 : ℝ) ≤
        d.C_err / d.L ^ (1 / 10 : ℝ) := by
      rw [show d.C_err / d.L ^ (1 / 10 : ℝ) = d.C_err * 1 / d.L ^ (1 / 10 : ℝ) by ring]; gcongr
    linarith
  set F23 := (oddProd d.b).primeFactors.filter (fun p ↦ b₃ < p)
  have hpeel_ub : (∑ p ∈ F23, (1 / (p.totient : ℝ)) * linSum d.S₀ true (oddProd (p - 1)) (d.D / p)) ≤
      (∑ p ∈ F23, (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
        Fbar (Real.log d.D / Real.log (p : ℝ) - 1)) +
      (d.C_err / d.L ^ (1 / 10 : ℝ)) * (1072 / 1000) *
        (∑ p ∈ F23, (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
          hPlus (Real.log d.D / Real.log (p : ℝ) - 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hpP := (Finset.mem_filter.mp hp).1
    rcases mem_primeFactors_oddProd.mp hpP with ⟨_, hp3, hpb⟩
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
    have hsp2 : 2 ≤ Real.log d.D / Real.log (p : ℝ) :=
      hs2.trans (div_le_div_of_nonneg_left hL.le hlogp
        (Real.log_le_log (by positivity) (by exact_mod_cast hpb)))
    have hru := d.rec_upper ih hpP hsp2
    have hDp_log : 0 < Real.log (d.D / p) := by
      rw [Real.log_div (by linarith [d.hD]) (by linarith)]
      have := (le_div_iff₀ hlogp).mp hsp2; nlinarith only [this, hlogp]
    have hrat := log_ratio_rpow_le (by linarith [d.hD]) hp_gt1 (by norm_num : (1 : ℝ) < 2) hsp2
      (by norm_num : (0 : ℝ) ≤ 1072 / 1000) (by norm_num)
    have hinv : 1 / (Real.log (d.D / p)) ^ (1 / 10 : ℝ) ≤ (1072 / 1000) / d.L ^ (1 / 10 : ℝ) := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hDp_log _) hL10, one_mul]
      rw [Real.div_rpow (show 0 ≤ Real.log d.D from hL.le) hDp_log.le] at hrat
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hDp_log _)).mp hrat
    have hstep1 := mul_le_mul_of_nonneg_left hru (show 0 ≤ 1 / (p.totient : ℝ) by positivity)
    have hnn : 0 ≤ (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
        (d.C_err * hPlus (Real.log d.D / Real.log (p : ℝ) - 1)) :=
      mul_nonneg (mul_nonneg (by positivity) (oddDensity_pos _).le)
        (mul_nonneg hCerr.le (hPlus_pos (by linarith)).le)
    have hstep2 := mul_le_mul_of_nonneg_left hinv hnn
    linarith [show 1 / (p.totient : ℝ) *
        ((Fbar (Real.log d.D / Real.log (p : ℝ) - 1) +
          d.C_err * hPlus (Real.log d.D / Real.log (p : ℝ) - 1) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ)) *
          oddDensity (p - 1)) =
        1 / (p.totient : ℝ) * oddDensity (p - 1) * Fbar (Real.log d.D / Real.log (p : ℝ) - 1) +
        1 / (p.totient : ℝ) * oddDensity (p - 1) *
          (d.C_err * hPlus (Real.log d.D / Real.log (p : ℝ) - 1)) *
          (1 / (Real.log (d.D / p)) ^ (1 / 10 : ℝ)) by ring,
      show 1 / (p.totient : ℝ) * oddDensity (p - 1) *
        (d.C_err * hPlus (Real.log d.D / Real.log (p : ℝ) - 1)) * ((1072 / 1000) / d.L ^ (1 / 10 : ℝ)) =
        d.C_err / d.L ^ (1 / 10 : ℝ) * (1072 / 1000) *
          (1 / (p.totient : ℝ) * oddDensity (p - 1) * hPlus (Real.log d.D / Real.log (p : ℝ) - 1)) by ring]
  have hanti_F : AntitoneOn (fun t ↦ Fbar (t - 1)) (Set.Icc d.s 3) :=
    fun x hx y hy hxy ↦ Fbar_antitone (Set.mem_Ici.mpr (by linarith [hx.1]))
      (Set.mem_Ici.mpr (by linarith [hy.1])) (by linarith)
  have hB_F : ∀ t ∈ Set.Icc d.s 3, |Fbar (t - 1)| ≤ A_bar := fun t ht ↦ by
    have ⟨hlo, hhi⟩ := Fbar_bounds (by linarith [ht.1] : 1 ≤ t - 1)
    rw [abs_of_nonneg (by linarith)]; exact hhi
  have hbkt_F := bucket_sum_antitone_le (S₀ := d.S₀) d.hMert hCM d.M_ge1 (by linarith [d.hD]) (by linarith) hs3.le
    (by linarith [d.S₀_140]) ((by norm_num : (3 : ℝ) ≤ 100).trans (d.Du_ge100 (u := 3) (by norm_num) (by linarith [d.S₀_140])))
    hanti_F hB_F
  have hanti_h : AntitoneOn (fun t ↦ hPlus (t - 1)) (Set.Icc d.s 3) :=
    fun x hx y hy hxy ↦ hPlus_antitone (Set.mem_Ici.mpr (by linarith [hx.1]))
      (Set.mem_Ici.mpr (by linarith [hy.1])) (by linarith)
  have hB_h : ∀ t ∈ Set.Icc d.s 3, |hPlus (t - 1)| ≤ 4 := fun t ht ↦ by
    rw [abs_of_pos (hPlus_pos (by linarith [ht.1]))]
    have hm := hPlus_antitone (a := 1) (b := t - 1) (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (by linarith [ht.1])) (by linarith [ht.1])
    have h1 : hPlus 1 = 305 / 100 := by unfold hPlus; rw [ite_eq_left (by norm_num)]; norm_num
    linarith [hm, h1]
  have hbkt_h := bucket_sum_antitone_le (S₀ := d.S₀) d.hMert hCM d.M_ge1 (by linarith [d.hD]) (by linarith) hs3.le
    (by linarith [d.S₀_140]) ((by norm_num : (3 : ℝ) ≤ 100).trans (d.Du_ge100 (u := 3) (by norm_num) (by linarith [d.S₀_140])))
    hanti_h hB_h
  have h0_eq : ⌊d.D ^ (1 / (d.s + (0 : ℕ) * ((3 - d.s) / (d.M : ℝ))))⌋₊ = d.b := by
    rw [Nat.cast_zero, zero_mul, add_zero, d.floor_s]
  have hMne : (d.M : ℝ) ≠ 0 := by exact_mod_cast (show d.M ≠ 0 by have := d.M_ge1; omega)
  have hM_eq : ⌊d.D ^ (1 / (d.s + (d.M : ℝ) * ((3 - d.s) / (d.M : ℝ))))⌋₊ = b₃ := by
    dsimp only [b₃]; congr 3; field_simp [hMne]; ring
  dsimp only at hbkt_F hbkt_h
  simp only [h0_eq, hM_eq] at hbkt_F hbkt_h
  have htel_F := sum_mul_Fbar_le d.M_ge1 hs2 hs3.le
  have htel_h := sum_mul_hPlus_23_le d.M_ge1 hs2 hs3.le le_rfl
  have hmain2 := d.lower_lt3_main hs2 hs3
  have hbe_h := d.bucket_err_le (B := 4) (by norm_num) (by norm_num)
  have hlog_eq : Real.log (3 - 1) - Real.log (d.s - 1) = Real.log (2 / (d.s - 1)) := by
    rw [show (3 : ℝ) - 1 = 2 by norm_num]
    exact (Real.log_div two_ne_zero (by linarith)).symm
  have herr2 := d.lower_lt3_err hs2 hs3
  have htel_F_mul := mul_le_mul_of_nonneg_left htel_F (show 0 ≤ cOdd / d.L by positivity)
  have htel_h_mul := mul_le_mul_of_nonneg_left (hlog_eq ▸ htel_h) (show 0 ≤ cOdd / d.L by positivity)
  have hbkt_h' := mul_le_mul_of_nonneg_left (show (∑ p ∈ F23, (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
      hPlus (Real.log d.D / Real.log (p : ℝ) - 1)) ≤
      (cOdd / d.L) * ((1 + (3 - d.s) / (d.M : ℝ)) * (305 / 100) * Real.log (2 / (d.s - 1))) +
        (1 / 5000) * Real.exp (3 - d.S₀) * (cOdd / d.L) by linarith)
    (show 0 ≤ (d.C_err / d.L ^ (1 / 10 : ℝ)) * (1072 / 1000) by positivity)
  linarith

private lemma lower_ge3 (d : LargeDData) (ih : IHPred d.S₀ d.C_err d.b) (hs3 : 3 ≤ d.s) :
    (fbar d.s - d.C_err * hMinus d.s / d.L ^ (1 / 10 : ℝ)) * oddDensity d.b ≤
      linSum d.S₀ false (oddProd d.b) d.D := by
  have hc := cOdd_pos; have hCM := d.hCM; have hD := d.hD; have hL := d.L_pos; have hL10 := d.L10_pos
  have hCerr := d.Cerr_pos; have hS := d.S₀_pos; have hCmain := d.Cmain_pos
  have hs2 : 2 ≤ d.s := by linarith
  set bS := ⌊d.D ^ (1 / d.S₀)⌋₊
  have hbS_le : bS ≤ d.b := by
    rw [← d.floor_s]
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith [d.hD])
      (one_div_le_one_div_of_le (by linarith) d.hs_lt.le))
  have hbS_ge2 : 2 ≤ bS := Nat.le_floor ((by norm_num : (2 : ℝ) ≤ 100).trans
    (d.Du_ge100 (by linarith [d.S₀_140]) le_rfl))
  have hpeel := (linSum_peel_Ioc (S₀ := d.S₀) (D := d.D) (b₀ := bS) d.b hbS_le fun p _ hgt ↦ by
    have h1 : d.D ^ (1 / d.S₀) < (p : ℝ) := Nat.lt_of_floor_lt hgt
    have h2 := Real.rpow_lt_rpow (by positivity) h1 hS
    rwa [← Real.rpow_mul (by linarith [d.hD]), one_div_mul_cancel hS.ne', Real.rpow_one] at h2).2
  have hsS_ge : d.S₀ ≤ Real.log d.D / Real.log (bS : ℝ) := by
    have hlogbS : 0 < Real.log (bS : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < bS))
    rw [le_div_iff₀ hlogbS]
    have hle : (bS : ℝ) ≤ d.D ^ (1 / d.S₀) := Nat.floor_le (by positivity)
    have hlog := Real.log_le_log (by exact_mod_cast (by omega : 0 < bS)) hle
    rw [Real.log_rpow (by linarith [d.hD])] at hlog
    have := mul_le_mul_of_nonneg_left hlog hS.le
    rwa [show d.S₀ * (1 / d.S₀ * Real.log d.D) = Real.log d.D by field_simp [hS.ne']] at this
  have hbase_S : fbar d.S₀ * oddDensity bS ≤ linSum d.S₀ false (oddProd bS) d.D := by
    have hb1 := (abs_le.mp (betaSieve_base_bound d.hK d.hdim d.hS₀_ge false hbS_ge2 d.hD hsS_ge)).1
    have hf_mono := fbar_monotone (Set.mem_Ici.mpr (by linarith [d.S₀_140] : 2 ≤ d.S₀))
      (Set.mem_Ici.mpr (by linarith [d.S₀_140])) hsS_ge
    rw [fbar_tail (by linarith [d.S₀_140] : 22 ≤ Real.log d.D / Real.log (bS : ℝ))] at hf_mono
    nlinarith only [hb1, hf_mono, oddDensity_pos bS]
  set F := (oddProd d.b).primeFactors.filter (fun p ↦ bS < p)
  have hpeel_ub : (∑ p ∈ F, (1 / (p.totient : ℝ)) * linSum d.S₀ true (oddProd (p - 1)) (d.D / p)) ≤
      (∑ p ∈ F, (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
        Fbar (Real.log d.D / Real.log (p : ℝ) - 1)) +
      (∑ p ∈ F, (1 / (p.totient : ℝ)) * oddDensity (p - 1) *
        (d.C_err * hMinus (Real.log d.D / Real.log (p : ℝ) - 1) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hpP := (Finset.mem_filter.mp hp).1
    rcases mem_primeFactors_oddProd.mp hpP with ⟨_, hp3, hpb⟩
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have hsp3 : 3 ≤ Real.log d.D / Real.log (p : ℝ) :=
      hs3.trans (div_le_div_of_nonneg_left hL.le hlogp
        (Real.log_le_log (by positivity) (by exact_mod_cast hpb)))
    have hru := d.rec_upper ih hpP (by linarith)
    have hDp_log : 0 < Real.log (d.D / p) := by
      rw [Real.log_div (by linarith [d.hD]) (by positivity)]
      have := (le_div_iff₀ hlogp).mp hsp3; nlinarith only [this, hlogp]
    have hpm := hPlus_le_hMinus (by linarith : 2 ≤ Real.log d.D / Real.log (p : ℝ) - 1)
    have hstep1 := mul_le_mul_of_nonneg_left hru (show 0 ≤ 1 / (p.totient : ℝ) by positivity)
    have hstep2 : d.C_err * hPlus (Real.log d.D / Real.log (p : ℝ) - 1) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ) ≤
        d.C_err * hMinus (Real.log d.D / Real.log (p : ℝ) - 1) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ) := by
      have := Real.rpow_pos_of_pos hDp_log (1 / 10 : ℝ); gcongr
    have hstep3 := mul_le_mul_of_nonneg_left hstep2
      (mul_nonneg (show 0 ≤ 1 / (p.totient : ℝ) by positivity) (oddDensity_pos (p - 1)).le)
    linarith [show 1 / (p.totient : ℝ) *
        ((Fbar (Real.log d.D / Real.log (p : ℝ) - 1) +
          d.C_err * hPlus (Real.log d.D / Real.log (p : ℝ) - 1) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ)) *
          oddDensity (p - 1)) =
        1 / (p.totient : ℝ) * oddDensity (p - 1) * Fbar (Real.log d.D / Real.log (p : ℝ) - 1) +
        1 / (p.totient : ℝ) * oddDensity (p - 1) *
          (d.C_err * hPlus (Real.log d.D / Real.log (p : ℝ) - 1) / (Real.log (d.D / p)) ^ (1 / 10 : ℝ)) by ring]
  have hanti_F : AntitoneOn (fun t ↦ Fbar (t - 1)) (Set.Icc d.s d.S₀) :=
    fun x hx y hy hxy ↦ Fbar_antitone (Set.mem_Ici.mpr (by linarith [hx.1]))
      (Set.mem_Ici.mpr (by linarith [hy.1])) (by linarith)
  have hB_F : ∀ t ∈ Set.Icc d.s d.S₀, |Fbar (t - 1)| ≤ A_bar := fun t ht ↦ by
    have ⟨hlo, hhi⟩ := Fbar_bounds (by linarith [ht.1] : 1 ≤ t - 1)
    rw [abs_of_nonneg (by linarith)]; exact hhi
  have hbkt_F := bucket_sum_antitone_le d.hMert hCM d.M_ge1 (by linarith [d.hD]) (by linarith) d.hs_lt.le le_rfl
    ((by norm_num : (3 : ℝ) ≤ 100).trans (d.Du_ge100 (by linarith [d.S₀_140]) le_rfl)) hanti_F hB_F
  have h0_eq : ⌊d.D ^ (1 / (d.s + (0 : ℕ) * ((d.S₀ - d.s) / (d.M : ℝ))))⌋₊ = d.b := by
    rw [Nat.cast_zero, zero_mul, add_zero, d.floor_s]
  have hMne : (d.M : ℝ) ≠ 0 := by exact_mod_cast (show d.M ≠ 0 by have := d.M_ge1; omega)
  have hM_eq : ⌊d.D ^ (1 / (d.s + (d.M : ℝ) * ((d.S₀ - d.s) / (d.M : ℝ))))⌋₊ = bS := by
    dsimp only [bS]; congr 3; field_simp [hMne]; ring
  dsimp only at hbkt_F
  simp only [h0_eq, hM_eq] at hbkt_F
  have htel_F := sum_mul_Fbar_le d.M_ge1 hs2 d.hs_lt.le
  have hΔ_le : (d.S₀ - d.s) / (d.M : ℝ) ≤ 2 * d.S₀ / d.L ^ (1 / 2 : ℝ) := by
    have := mul_le_mul_of_nonneg_left d.inv_M_le (show 0 ≤ d.S₀ - d.s by linarith [d.hs_lt])
    have h1 : (d.S₀ - d.s) * (2 / d.L ^ (1 / 2 : ℝ)) ≤ d.S₀ * (2 / d.L ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [show (d.S₀ - d.s) * (1 / (d.M : ℝ)) = (d.S₀ - d.s) / (d.M : ℝ) by ring,
      show d.S₀ * (2 / d.L ^ (1 / 2 : ℝ)) = 2 * d.S₀ / d.L ^ (1 / 2 : ℝ) by ring]
  have hmS := oddDensity_mertens_rpow d.hMert (by linarith [d.hD]) hS
    ((by norm_num : (3 : ℝ) ≤ 100).trans (d.Du_ge100 (by linarith [d.S₀_140]) le_rfl))
  have hmb := oddDensity_mertens_rpow d.hMert (by linarith [d.hD]) (by linarith : 0 < d.s)
    ((by norm_num : (3 : ℝ) ≤ 100).trans (d.Du_ge100 (by linarith) d.hs_lt.le))
  rw [d.floor_s] at hmb
  have hVb_lo := (d.mert_b (by linarith)).1
  have hmain4 : fbar d.s * oddDensity d.b - (d.C_main / d.L ^ (1 / 2 : ℝ)) * oddDensity d.b ≤
      fbar d.S₀ * oddDensity bS -
        ((cOdd / d.L) * (d.S₀ * fbar d.S₀ - d.s * fbar d.s + A_bar * ((d.S₀ - d.s) / (d.M : ℝ))) +
          (2 * d.C_M * A_bar * (d.M : ℝ) * d.S₀ ^ 2) / d.L ^ 2) := by
    have hA : 0 < A_bar := by unfold A_bar; norm_num
    have hfS_abs : |fbar d.S₀| ≤ 2 := by
      have ⟨hlo, hhi⟩ := fbar_bounds (by linarith [d.S₀_140] : 2 ≤ d.S₀); exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hfs_abs : |fbar d.s| ≤ 2 := by
      have ⟨hlo, hhi⟩ := fbar_bounds hs2; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h1 : fbar d.s * oddDensity d.b - fbar d.S₀ * oddDensity bS +
        (cOdd / d.L) * (d.S₀ * fbar d.S₀ - d.s * fbar d.s) ≤
        2 * (d.C_M * d.S₀ ^ 2 / d.L ^ 2) + 2 * (d.C_M * d.s ^ 2 / d.L ^ 2) := by
      have hrew : fbar d.s * oddDensity d.b - fbar d.S₀ * oddDensity bS +
          (cOdd / d.L) * (d.S₀ * fbar d.S₀ - d.s * fbar d.s) =
          fbar d.s * (oddDensity d.b - cOdd * d.s / d.L) - fbar d.S₀ * (oddDensity bS - cOdd * d.S₀ / d.L) := by ring
      rw [hrew]
      have ha : fbar d.s * (oddDensity d.b - cOdd * d.s / d.L) ≤ 2 * (d.C_M * d.s ^ 2 / d.L ^ 2) := by
        refine (le_abs_self _).trans ?_; rw [abs_mul]
        exact mul_le_mul hfs_abs hmb (abs_nonneg _) (by norm_num)
      have hb' : -(fbar d.S₀ * (oddDensity bS - cOdd * d.S₀ / d.L)) ≤ 2 * (d.C_M * d.S₀ ^ 2 / d.L ^ 2) := by
        refine (neg_le_abs _).trans ?_; rw [abs_mul]
        exact mul_le_mul hfS_abs hmS (abs_nonneg _) (by norm_num)
      linarith
    have h2 : 2 * (d.C_M * d.S₀ ^ 2 / d.L ^ 2) + 2 * (d.C_M * d.s ^ 2 / d.L ^ 2) ≤
        4 * d.C_M * d.S₀ ^ 2 / (d.L ^ (1 / 2 : ℝ) * d.L) := by
      have hs2' : d.s ^ 2 ≤ d.S₀ ^ 2 := sq_le_sq' (by linarith [d.S₀_pos]) d.hs_lt.le
      have ha : 2 * (d.C_M * d.S₀ ^ 2 / d.L ^ 2) + 2 * (d.C_M * d.s ^ 2 / d.L ^ 2) ≤ 4 * d.C_M * d.S₀ ^ 2 / d.L ^ 2 := by
        have : 2 * (d.C_M * d.s ^ 2 / d.L ^ 2) ≤ 2 * (d.C_M * d.S₀ ^ 2 / d.L ^ 2) := by gcongr
        linarith [show 2 * (d.C_M * d.S₀ ^ 2 / d.L ^ 2) + 2 * (d.C_M * d.S₀ ^ 2 / d.L ^ 2) =
          4 * d.C_M * d.S₀ ^ 2 / d.L ^ 2 by ring]
      exact ha.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith only [d.Lhalf_le_L, hL]))
    have h3 : (2 * d.C_M * A_bar * (d.M : ℝ) * d.S₀ ^ 2) / d.L ^ 2 ≤
        2 * A_bar * d.C_M * d.S₀ ^ 2 / (d.L ^ (1 / 2 : ℝ) * d.L) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hML : (d.M : ℝ) * d.L ^ (1 / 2 : ℝ) ≤ d.L := by
        have := mul_le_mul_of_nonneg_right d.M_le (Real.rpow_nonneg hL.le (1 / 2 : ℝ))
        rwa [d.Lhalf_mul] at this
      have hstep := mul_le_mul_of_nonneg_left hML (show 0 ≤ 2 * A_bar * d.C_M * d.S₀ ^ 2 * d.L by positivity)
      linarith only [hstep, show 2 * d.C_M * A_bar * (d.M : ℝ) * d.S₀ ^ 2 * (d.L ^ (1 / 2 : ℝ) * d.L) =
        2 * A_bar * d.C_M * d.S₀ ^ 2 * d.L * ((d.M : ℝ) * d.L ^ (1 / 2 : ℝ)) by ring,
        show 2 * A_bar * d.C_M * d.S₀ ^ 2 * d.L * d.L = 2 * A_bar * d.C_M * d.S₀ ^ 2 * d.L ^ 2 by ring]
    have h4 : (cOdd / d.L) * (A_bar * ((d.S₀ - d.s) / (d.M : ℝ))) ≤
        2 * A_bar * cOdd * d.S₀ / (d.L ^ (1 / 2 : ℝ) * d.L) := by
      have := mul_le_mul_of_nonneg_left hΔ_le (show 0 ≤ A_bar * (cOdd / d.L) by positivity)
      linarith [show A_bar * (cOdd / d.L) * (2 * d.S₀ / d.L ^ (1 / 2 : ℝ)) =
        2 * A_bar * cOdd * d.S₀ / (d.L ^ (1 / 2 : ℝ) * d.L) by ring]
    have h5 : (4 * d.C_M * d.S₀ ^ 2 + 2 * A_bar * d.C_M * d.S₀ ^ 2 + 2 * A_bar * cOdd * d.S₀) / (d.L ^ (1 / 2 : ℝ) * d.L) ≤
        (d.C_main / d.L ^ (1 / 2 : ℝ)) * oddDensity d.b := by
      have hnum : 4 * d.C_M * d.S₀ ^ 2 + 2 * A_bar * d.C_M * d.S₀ ^ 2 + 2 * A_bar * cOdd * d.S₀ ≤
          d.C_main * ((3999 / 4000) * cOdd * d.s) := by
        have hC_ge : 100 * (A_bar + 4) * (d.C_M + 1) * (cOdd + 1) * d.S₀ ^ 3 / cOdd ≤ d.C_main := by
          linarith [d.hCmain_ge]
        have h1' := mul_le_mul_of_nonneg_right hC_ge hc.le
        rw [div_mul_cancel₀ _ hc.ne'] at h1'
        have hS0 : 1 ≤ d.S₀ ^ 2 := by nlinarith only [d.S₀_140]
        have hS2 : d.S₀ ^ 2 ≤ d.S₀ ^ 3 := by nlinarith only [d.S₀_140, hS0]
        have hS1 : d.S₀ ≤ d.S₀ ^ 3 := by nlinarith only [d.S₀_140, hS0]
        have hC_pos : 0 ≤ d.C_main * cOdd := by nlinarith only [hCmain, hc]
        have h2a : 4 * d.C_M * d.S₀ ^ 2 + 2 * A_bar * d.C_M * d.S₀ ^ 2 ≤
            50 * (A_bar + 4) * (d.C_M + 1) * d.S₀ ^ 3 := by
          have hc1 : 4 * d.C_M + 2 * A_bar * d.C_M ≤ 50 * (A_bar + 4) * (d.C_M + 1) := by
            nlinarith only [hA, hCM]
          have hstep := (mul_le_mul_of_nonneg_right hc1 (sq_nonneg d.S₀)).trans
            (mul_le_mul_of_nonneg_left hS2 (by positivity))
          linarith only [hstep, show (4 * d.C_M + 2 * A_bar * d.C_M) * d.S₀ ^ 2 =
            4 * d.C_M * d.S₀ ^ 2 + 2 * A_bar * d.C_M * d.S₀ ^ 2 by ring]
        have h2b : 2 * A_bar * cOdd * d.S₀ ≤ 50 * (A_bar + 4) * (d.C_M + 1) * cOdd * d.S₀ ^ 3 := by
          have hc2 : 2 * A_bar ≤ 50 * (A_bar + 4) * (d.C_M + 1) := by nlinarith only [hA, hCM]
          have hstep : 2 * A_bar * d.S₀ ≤ 50 * (A_bar + 4) * (d.C_M + 1) * d.S₀ ^ 3 :=
            (mul_le_mul_of_nonneg_right hc2 hS.le).trans (mul_le_mul_of_nonneg_left hS1 (by positivity))
          have hstep2 := mul_le_mul_of_nonneg_right hstep hc.le
          linarith only [hstep2, show 2 * A_bar * d.S₀ * cOdd = 2 * A_bar * cOdd * d.S₀ by ring,
            show 50 * (A_bar + 4) * (d.C_M + 1) * d.S₀ ^ 3 * cOdd =
              50 * (A_bar + 4) * (d.C_M + 1) * cOdd * d.S₀ ^ 3 by ring]
        have h2c : 4 * d.C_M * d.S₀ ^ 2 + 2 * A_bar * d.C_M * d.S₀ ^ 2 + 2 * A_bar * cOdd * d.S₀ ≤
            50 * (A_bar + 4) * (d.C_M + 1) * (cOdd + 1) * d.S₀ ^ 3 := by linarith only [h2a, h2b]
        nlinarith only [h1', h2c, hC_pos, hs2]
      have hstep := div_le_div_of_nonneg_right hnum (show 0 ≤ d.L ^ (1 / 2 : ℝ) * d.L by positivity)
      rw [show (d.C_main * ((3999 / 4000) * cOdd * d.s)) / (d.L ^ (1 / 2 : ℝ) * d.L) =
          (d.C_main / d.L ^ (1 / 2 : ℝ)) * ((3999 / 4000) * (cOdd * d.s / d.L)) by ring] at hstep
      exact hstep.trans (mul_le_mul_of_nonneg_left hVb_lo (by positivity))
    linarith [show (4 * d.C_M * d.S₀ ^ 2 + 2 * A_bar * d.C_M * d.S₀ ^ 2 + 2 * A_bar * cOdd * d.S₀) / (d.L ^ (1 / 2 : ℝ) * d.L) =
      4 * d.C_M * d.S₀ ^ 2 / (d.L ^ (1 / 2 : ℝ) * d.L) +
      2 * A_bar * d.C_M * d.S₀ ^ 2 / (d.L ^ (1 / 2 : ℝ) * d.L) +
      2 * A_bar * cOdd * d.S₀ / (d.L ^ (1 / 2 : ℝ) * d.L) by ring]
  have herr := d.peel_err_ge3 hs3
  have hh_eq : hMinus d.s = Real.exp (3 - d.s) := by unfold hMinus; exact ite_eq_right (not_lt.mpr hs3)
  rw [hh_eq]
  have habs_s : d.C_main / d.L ^ (1 / 2 : ℝ) ≤ (3 / 100) * (d.C_err * Real.exp (3 - d.s) / d.L ^ (1 / 10 : ℝ)) := by
    have he_le : Real.exp (3 - d.S₀) ≤ Real.exp (3 - d.s) := Real.exp_le_exp.mpr (by linarith [d.hs_lt])
    have h1 : (1 / 1000) * d.C_err * Real.exp (3 - d.S₀) / d.L ^ (1 / 10 : ℝ) ≤
        (3 / 100) * (d.C_err * Real.exp (3 - d.s) / d.L ^ (1 / 10 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left he_le (show 0 ≤ d.C_err / d.L ^ (1 / 10 : ℝ) by positivity)
      have hpos : 0 ≤ d.C_err * Real.exp (3 - d.s) / d.L ^ (1 / 10 : ℝ) := by positivity
      linarith [hpos, show d.C_err / d.L ^ (1 / 10 : ℝ) * Real.exp (3 - d.S₀) =
        d.C_err * Real.exp (3 - d.S₀) / d.L ^ (1 / 10 : ℝ) by ring,
        show d.C_err / d.L ^ (1 / 10 : ℝ) * Real.exp (3 - d.s) =
        d.C_err * Real.exp (3 - d.s) / d.L ^ (1 / 10 : ℝ) by ring,
        show (1 / 1000) * d.C_err * Real.exp (3 - d.S₀) / d.L ^ (1 / 10 : ℝ) =
        (1 / 1000) * (d.C_err * Real.exp (3 - d.S₀) / d.L ^ (1 / 10 : ℝ)) by ring]
    exact d.main_absorb.trans h1
  have habs_s' := mul_le_mul_of_nonneg_right habs_s (oddDensity_pos d.b).le
  have htel_F_mul := mul_le_mul_of_nonneg_left htel_F (show 0 ≤ cOdd / d.L by positivity)
  linarith

end LargeDData

/-- Master inductive theorem establishing the Rosser--Iwaniec linear-sieve upper and lower bounds
for `linSum S₀ upper (oddProd b) D` simultaneously on all `D ≥ 2`, `b ≥ 2`. -/
private theorem exists_linSum_bounds :
    ∃ S₀ C_err : ℝ, 140 ≤ S₀ ∧ 0 < C_err ∧
      ∀ (b : ℕ) (D : ℝ), 2 ≤ b → 2 ≤ D →
        (1 ≤ Real.log D / Real.log (b : ℝ) →
          linSum S₀ true (oddProd b) D ≤
            (Fbar (Real.log D / Real.log (b : ℝ)) +
              C_err * hPlus (Real.log D / Real.log (b : ℝ)) / (Real.log D) ^ (1 / 10 : ℝ)) *
              oddDensity b) ∧
        (2 ≤ Real.log D / Real.log (b : ℝ) →
          (fbar (Real.log D / Real.log (b : ℝ)) -
            C_err * hMinus (Real.log D / Real.log (b : ℝ)) / (Real.log D) ^ (1 / 10 : ℝ)) *
            oddDensity b ≤ linSum S₀ false (oddProd b) D) := by
  obtain ⟨C_M, hCM, hMert⟩ := exists_oddDensity_mertens
  obtain ⟨K, hK, hdim0⟩ := Goldfeld.exists_isOneSidedSieveDimension_inv_totient
  have hdim : ∀ b : ℕ, Nat.IsOneSidedSieveDimension (oddProd b) (fun d ↦ 1 / (d.totient : ℝ)) 1 K :=
    fun b ↦ hdim0 2 b dvd_rfl
  obtain ⟨S₀, hS₀_def⟩ : ∃ x : ℝ, x = max 140 (2 * (10 * Real.log K + 60)) := ⟨_, rfl⟩
  have hS₀_ge : max 140 (2 * (10 * Real.log K + 60)) ≤ S₀ := hS₀_def.ge
  have hS₀_140 : 140 ≤ S₀ := (le_max_left _ _).trans hS₀_ge
  have heS_pos : 0 < Real.exp (3 - S₀) := Real.exp_pos _
  obtain ⟨R_err, hR_def⟩ : ∃ x : ℝ,
      x = 100000 * (C_M + 1) * (cOdd + 1) * S₀ ^ 3 / (cOdd * Real.exp (3 - S₀)) := ⟨_, rfl⟩
  obtain ⟨L₀, hL₀_def⟩ : ∃ x : ℝ,
      x = max 100 (max (10 * S₀) (max (4000 * C_M * S₀ ^ 2 / cOdd) (R_err ^ 2))) := ⟨_, rfl⟩
  have hL₀_100 : 100 ≤ L₀ := hL₀_def ▸ le_max_left _ _
  have hL₀_10S : 10 * S₀ ≤ L₀ := hL₀_def ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hL₀_Mert : 4000 * C_M * S₀ ^ 2 / cOdd ≤ L₀ :=
    hL₀_def ▸ (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hL₀_R : R_err ^ 2 ≤ L₀ :=
    hL₀_def ▸ (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨D₀, hD₀_def⟩ : ∃ x : ℝ, x = Real.exp L₀ := ⟨_, rfl⟩
  have hD₀_gt2 : 2 < D₀ := by rw [hD₀_def]; linarith [Real.add_one_le_exp L₀]
  have hlog_D₀ : Real.log D₀ = L₀ := by rw [hD₀_def, Real.log_exp]
  obtain ⟨C_triv, hCtriv_def⟩ : ∃ x : ℝ,
      x = ((oddProd ⌊D₀⌋₊ : ℝ) / oddDensity ⌊D₀⌋₊ + A_bar + 2) *
        (Real.log D₀) ^ (1 / 10 : ℝ) / Real.exp (3 - S₀) + 100 := ⟨_, rfl⟩
  obtain ⟨C_main, hCmain_def⟩ : ∃ x : ℝ,
      x = 100 * (A_bar + 4) * (C_M + 1) * (cOdd + 1) * S₀ ^ 3 / cOdd + 100 := ⟨_, rfl⟩
  have hCmain_ge : 100 * (A_bar + 4) * (C_M + 1) * (cOdd + 1) * S₀ ^ 3 / cOdd + 100 ≤ C_main :=
    hCmain_def.ge
  obtain ⟨C_err, hCerr_def⟩ : ∃ x : ℝ,
      x = max C_triv (1000 * C_main / Real.exp (3 - S₀) + 100) := ⟨_, rfl⟩
  have hCerr_triv : C_triv ≤ C_err := hCerr_def ▸ le_max_left _ _
  have hCerr_main : 1000 * C_main / Real.exp (3 - S₀) + 100 ≤ C_err := hCerr_def ▸ le_max_right _ _
  have hCmain_pos : 0 < C_main := by
    have hc := cOdd_pos; unfold A_bar at hCmain_ge
    have : 0 ≤ 100 * (1801 / 500 + 4) * (C_M + 1) * (cOdd + 1) * S₀ ^ 3 / cOdd := by positivity
    linarith
  have hCerr_pos : 0 < C_err := lt_of_lt_of_le (by positivity) hCerr_main
  clear hS₀_def hL₀_def hCmain_def hCerr_def
  refine ⟨S₀, C_err, hS₀_140, hCerr_pos, ?_⟩
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro D hb hD
    set s := Real.log D / Real.log (b : ℝ)
    have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
    have hlogD_pos : 0 < Real.log D := Real.log_pos (by linarith)
    have hL10_pos : 0 < (Real.log D) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hlogD_pos _
    by_cases hs_big : S₀ ≤ s
    · have hbase_t := betaSieve_base_bound hK hdim hS₀_ge true hb hD hs_big
      have hbase_f := betaSieve_base_bound hK hdim hS₀_ge false hb hD hs_big
      have hs22 : 22 ≤ s := by linarith
      constructor
      · intro hs1
        have h1 := (abs_le.mp hbase_t).2; rw [Fbar_tail hs22]
        have herr_nn : 0 ≤ C_err * hPlus s / (Real.log D) ^ (1 / 10 : ℝ) * oddDensity b :=
          mul_nonneg (div_nonneg (mul_nonneg hCerr_pos.le (hPlus_pos hs1).le) hL10_pos.le) (oddDensity_pos b).le
        linarith
      · intro hs2
        have h1 := (abs_le.mp hbase_f).1; rw [fbar_tail hs22]
        have herr_nn : 0 ≤ C_err * hMinus s / (Real.log D) ^ (1 / 10 : ℝ) * oddDensity b :=
          mul_nonneg (div_nonneg (mul_nonneg hCerr_pos.le (hMinus_pos hs2).le) hL10_pos.le) (oddDensity_pos b).le
        linarith
    push Not at hs_big
    by_cases hD_small : D < D₀
    · constructor
      · intro hs1
        have hb_le_D : (b : ℝ) ≤ D := by
          rw [← Real.exp_log (by linarith : (0 : ℝ) < b), ← Real.exp_log (by linarith : 0 < D)]
          apply Real.exp_le_exp.mpr; have := (le_div_iff₀ hlogb_pos).mp hs1; linarith
        have hb_le_D0 : b ≤ ⌊D₀⌋₊ := Nat.le_floor (hb_le_D.trans hD_small.le)
        have hV_ge : oddDensity ⌊D₀⌋₊ ≤ oddDensity b := oddDensity_antitone hb_le_D0
        have hL_le : |linSum S₀ true (oddProd b) D| ≤ (oddProd ⌊D₀⌋₊ : ℝ) :=
          (abs_linSum_le_oddProd S₀ true b D).trans (by exact_mod_cast oddProd_mono hb_le_D0)
        have hh_ge : Real.exp (3 - S₀) ≤ hPlus s := by
          have := hPlus_antitone hs1 (by linarith : (1 : ℝ) ≤ S₀) hs_big.le
          unfold hPlus at this; rwa [ite_eq_right (by linarith)] at this
        have hL10_le : (Real.log D) ^ (1 / 10 : ℝ) ≤ (Real.log D₀) ^ (1 / 10 : ℝ) :=
          Real.rpow_le_rpow hlogD_pos.le (Real.log_le_log (by linarith) hD_small.le) (by norm_num)
        have hrat : (oddProd ⌊D₀⌋₊ : ℝ) / oddDensity ⌊D₀⌋₊ ≤
            C_err * hPlus s / (Real.log D) ^ (1 / 10 : ℝ) := by
          have h1 : (oddProd ⌊D₀⌋₊ : ℝ) / oddDensity ⌊D₀⌋₊ * (Real.log D₀) ^ (1 / 10 : ℝ) /
              Real.exp (3 - S₀) ≤ C_err := by
            have hA : 0 ≤ A_bar := by unfold A_bar; norm_num
            have hpos : 0 ≤ (A_bar + 2) * (Real.log D₀) ^ (1 / 10 : ℝ) / Real.exp (3 - S₀) := by
              have : 0 < Real.log D₀ := Real.log_pos (by linarith); positivity
            have hC_ge := hCerr_triv; rw [hCtriv_def] at hC_ge
            linarith [show ((oddProd ⌊D₀⌋₊ : ℝ) / oddDensity ⌊D₀⌋₊ + A_bar + 2) *
                (Real.log D₀) ^ (1 / 10 : ℝ) / Real.exp (3 - S₀) =
                (oddProd ⌊D₀⌋₊ : ℝ) / oddDensity ⌊D₀⌋₊ * (Real.log D₀) ^ (1 / 10 : ℝ) / Real.exp (3 - S₀) +
                (A_bar + 2) * (Real.log D₀) ^ (1 / 10 : ℝ) / Real.exp (3 - S₀) by ring]
          have h2 : (oddProd ⌊D₀⌋₊ : ℝ) / oddDensity ⌊D₀⌋₊ * (Real.log D) ^ (1 / 10 : ℝ) ≤
              C_err * hPlus s := by
            have h_a := mul_le_mul_of_nonneg_left hL10_le
              (div_nonneg (Nat.cast_nonneg (oddProd ⌊D₀⌋₊)) (oddDensity_pos ⌊D₀⌋₊).le)
            have h_b : (oddProd ⌊D₀⌋₊ : ℝ) / oddDensity ⌊D₀⌋₊ * (Real.log D₀) ^ (1 / 10 : ℝ) ≤
                C_err * Real.exp (3 - S₀) := (div_le_iff₀ heS_pos).mp h1
            exact h_a.trans (h_b.trans (mul_le_mul_of_nonneg_left hh_ge hCerr_pos.le))
          exact (le_div_iff₀ hL10_pos).mpr h2
        have hF_nn : 0 ≤ Fbar s := by linarith [(Fbar_bounds hs1).1]
        have hstep1 : (oddProd ⌊D₀⌋₊ : ℝ) ≤
            (C_err * hPlus s / (Real.log D) ^ (1 / 10 : ℝ)) * oddDensity b := by
          have := mul_le_mul_of_nonneg_right hrat (oddDensity_pos ⌊D₀⌋₊).le
          rw [div_mul_cancel₀ _ (oddDensity_pos ⌊D₀⌋₊).ne'] at this
          exact this.trans (mul_le_mul_of_nonneg_left hV_ge
            (div_nonneg (mul_nonneg hCerr_pos.le (hPlus_pos hs1).le) hL10_pos.le))
        linarith [(abs_le.mp hL_le).2, mul_nonneg hF_nn (oddDensity_pos b).le]
      · intro hs2
        have hb_le_D : (b : ℝ) ≤ D := by
          rw [← Real.exp_log (by linarith : (0 : ℝ) < b), ← Real.exp_log (by linarith : 0 < D)]
          apply Real.exp_le_exp.mpr; have := (le_div_iff₀ hlogb_pos).mp (by linarith : 1 ≤ s); linarith
        have hb_le_D0 : b ≤ ⌊D₀⌋₊ := Nat.le_floor (hb_le_D.trans hD_small.le)
        have hV_ge : oddDensity ⌊D₀⌋₊ ≤ oddDensity b := oddDensity_antitone hb_le_D0
        have hL_le : |linSum S₀ false (oddProd b) D| ≤ (oddProd ⌊D₀⌋₊ : ℝ) :=
          (abs_linSum_le_oddProd S₀ false b D).trans (by exact_mod_cast oddProd_mono hb_le_D0)
        have hh_ge : Real.exp (3 - S₀) ≤ hMinus s := by
          have := hMinus_antitone hs2 (by linarith : (2 : ℝ) ≤ S₀) hs_big.le
          unfold hMinus at this; rwa [ite_eq_right (by linarith)] at this
        have hL10_le : (Real.log D) ^ (1 / 10 : ℝ) ≤ (Real.log D₀) ^ (1 / 10 : ℝ) :=
          Real.rpow_le_rpow hlogD_pos.le (Real.log_le_log (by linarith) hD_small.le) (by norm_num)
        have hrat : (oddProd ⌊D₀⌋₊ : ℝ) / oddDensity ⌊D₀⌋₊ + 1 ≤
            C_err * hMinus s / (Real.log D) ^ (1 / 10 : ℝ) := by
          have h1 : ((oddProd ⌊D₀⌋₊ : ℝ) / oddDensity ⌊D₀⌋₊ + 1) * (Real.log D₀) ^ (1 / 10 : ℝ) /
              Real.exp (3 - S₀) ≤ C_err := by
            have hA : 0 ≤ A_bar := by unfold A_bar; norm_num
            have hpos : 0 ≤ (A_bar + 1) * (Real.log D₀) ^ (1 / 10 : ℝ) / Real.exp (3 - S₀) := by
              have : 0 < Real.log D₀ := Real.log_pos (by linarith); positivity
            have hC_ge := hCerr_triv; rw [hCtriv_def] at hC_ge
            linarith [show ((oddProd ⌊D₀⌋₊ : ℝ) / oddDensity ⌊D₀⌋₊ + A_bar + 2) *
                (Real.log D₀) ^ (1 / 10 : ℝ) / Real.exp (3 - S₀) =
                ((oddProd ⌊D₀⌋₊ : ℝ) / oddDensity ⌊D₀⌋₊ + 1) * (Real.log D₀) ^ (1 / 10 : ℝ) / Real.exp (3 - S₀) +
                (A_bar + 1) * (Real.log D₀) ^ (1 / 10 : ℝ) / Real.exp (3 - S₀) by ring]
          have h2 : ((oddProd ⌊D₀⌋₊ : ℝ) / oddDensity ⌊D₀⌋₊ + 1) * (Real.log D) ^ (1 / 10 : ℝ) ≤
              C_err * hMinus s := by
            have hV0_pos := oddDensity_pos ⌊D₀⌋₊
            have h_a := mul_le_mul_of_nonneg_left hL10_le
              (show 0 ≤ (oddProd ⌊D₀⌋₊ : ℝ) / oddDensity ⌊D₀⌋₊ + 1 by positivity)
            have h_b : ((oddProd ⌊D₀⌋₊ : ℝ) / oddDensity ⌊D₀⌋₊ + 1) * (Real.log D₀) ^ (1 / 10 : ℝ) ≤
                C_err * Real.exp (3 - S₀) := (div_le_iff₀ heS_pos).mp h1
            exact h_a.trans (h_b.trans (mul_le_mul_of_nonneg_left hh_ge hCerr_pos.le))
          exact (le_div_iff₀ hL10_pos).mpr h2
        have hf_le1 : fbar s ≤ 1 := (fbar_bounds hs2).2
        have hstep1 : (oddProd ⌊D₀⌋₊ : ℝ) + oddDensity b ≤
            (C_err * hMinus s / (Real.log D) ^ (1 / 10 : ℝ)) * oddDensity b := by
          have h_a : (oddProd ⌊D₀⌋₊ : ℝ) / oddDensity ⌊D₀⌋₊ * oddDensity b + oddDensity b ≤
              (C_err * hMinus s / (Real.log D) ^ (1 / 10 : ℝ)) * oddDensity b := by
            have := mul_le_mul_of_nonneg_right hrat (oddDensity_pos b).le; linarith
          have h_b : (oddProd ⌊D₀⌋₊ : ℝ) ≤ (oddProd ⌊D₀⌋₊ : ℝ) / oddDensity ⌊D₀⌋₊ * oddDensity b := by
            have := mul_le_mul_of_nonneg_left hV_ge
              (div_nonneg (Nat.cast_nonneg (oddProd ⌊D₀⌋₊)) (oddDensity_pos ⌊D₀⌋₊).le)
            rwa [div_mul_cancel₀ _ (oddDensity_pos ⌊D₀⌋₊).ne'] at this
          linarith
        linarith [(abs_le.mp hL_le).1, mul_le_mul_of_nonneg_right hf_le1 (oddDensity_pos b).le]
    push Not at hD_small
    have hL_ge : L₀ ≤ Real.log D := by
      have := Real.log_le_log (by linarith) hD_small; rwa [hlog_D₀] at this
    let d : LargeDData :=
      { C_M := C_M, K := K, S₀ := S₀, C_main := C_main, C_err := C_err, D := D, b := b
        hCM := hCM, hMert := hMert, hK := hK, hdim := hdim, hS₀_ge := hS₀_ge
        hCmain_ge := hCmain_ge, hCerr_main := hCerr_main, hb := hb, hD := hD
        hL100 := hL₀_100.trans hL_ge, hL10S := hL₀_10S.trans hL_ge
        hLMert := hL₀_Mert.trans hL_ge, hLR := hR_def ▸ (hL₀_R.trans hL_ge), hs_lt := hs_big }
    constructor
    · intro hs1
      by_cases hs3 : s < 3
      · exact d.upper_lt3 ih hs1 hs3
      · exact d.upper_ge3 ih (not_lt.mp hs3)
    · intro hs2
      by_cases hs3 : s < 3
      · exact d.lower_lt3 ih hs2 hs3
      · exact d.lower_ge3 ih (not_lt.mp hs3)

/-! ### 4. Public Linear-Sieve Upper and Lower Weight Theorems -/

/-- Elementary Rosser--Iwaniec linear-sieve upper-bound weights for `oddProd b` and `g(d) = 1 / φ(d)`:
produces a universal constant `C_err > 0` such that for all `b ≥ 2` and `D ≥ 2` with
`s = log D / log b ≥ 1`, there exist upper-sieve weights `w : ℕ → ℝ` supported on divisors
`d ∣ oddProd b` with `d < D`, bounded by `|w d| ≤ 1`, majorizing the coprimality indicator, and
satisfying `∑ d ∣ oddProd b, w d / φ(d) ≤ (Fbar s + C_err * hPlus s / (log D)^(1/10)) * oddDensity b`. -/
theorem exists_linear_sieve_upper :
    ∃ C_err : ℝ, 0 < C_err ∧
      ∀ (b : ℕ) (D : ℝ), 2 ≤ b → 2 ≤ D → 1 ≤ Real.log D / Real.log (b : ℝ) →
        ∃ w : ℕ → ℝ,
          (∀ d : ℕ, |w d| ≤ 1) ∧
          (∀ d : ℕ, ¬ d ∣ oddProd b → w d = 0) ∧
          (∀ d : ℕ, D ≤ (d : ℝ) → w d = 0) ∧
          (∀ m : ℕ, (if Nat.Coprime m (oddProd b) then (1 : ℝ) else 0) ≤
            ∑ d ∈ (Nat.gcd m (oddProd b)).divisors, w d) ∧
          (∑ d ∈ (oddProd b).divisors, w d * (1 / (d.totient : ℝ))) ≤
            (Fbar (Real.log D / Real.log (b : ℝ)) +
              C_err * hPlus (Real.log D / Real.log (b : ℝ)) / (Real.log D) ^ (1 / 10 : ℝ)) *
              oddDensity b := by
  obtain ⟨S₀, C_err, _, hCerr, hmain⟩ := exists_linSum_bounds
  refine ⟨C_err, hCerr, fun b D hb hD hs1 ↦
    ⟨linWeight S₀ true (oddProd b) D,
      fun d ↦ abs_linWeight_le_one S₀ _ true (oddProd b) D d rfl,
      fun d hnd ↦ linWeight_eq_zero_of_not_dvd S₀ _ true (oddProd b) D d rfl (oddProd_squarefree b) hnd,
      fun d hDd ↦ linWeight_eq_zero_of_le S₀ _ true (oddProd b) D d rfl (oddProd_squarefree b)
        (by linarith) (fun h ↦ Bool.noConfusion h) hDd,
      fun m ↦ (linWeight_moebius S₀ _ (oddProd b) D m rfl (oddProd_squarefree b)).1,
      (hmain b D hb hD).1 hs1⟩⟩

/-- Elementary Rosser--Iwaniec linear-sieve lower-bound weights for `oddProd b` and `g(d) = 1 / φ(d)`:
produces a universal constant `C_err > 0` such that for all `b ≥ 2` and `D ≥ 2` with
`s = log D / log b ≥ 2`, there exist lower-sieve weights `w : ℕ → ℝ` supported on divisors
`d ∣ oddProd b` with `d < D`, bounded by `|w d| ≤ 1`, minorizing the coprimality indicator, and
satisfying `(fbar s - C_err * hMinus s / (log D)^(1/10)) * oddDensity b ≤ ∑ d ∣ oddProd b, w d / φ(d)`. -/
theorem exists_linear_sieve_lower :
    ∃ C_err : ℝ, 0 < C_err ∧
      ∀ (b : ℕ) (D : ℝ), 2 ≤ b → 2 ≤ D → 2 ≤ Real.log D / Real.log (b : ℝ) →
        ∃ w : ℕ → ℝ,
          (∀ d : ℕ, |w d| ≤ 1) ∧
          (∀ d : ℕ, ¬ d ∣ oddProd b → w d = 0) ∧
          (∀ d : ℕ, D ≤ (d : ℝ) → w d = 0) ∧
          (∀ m : ℕ, (∑ d ∈ (Nat.gcd m (oddProd b)).divisors, w d) ≤
            if Nat.Coprime m (oddProd b) then (1 : ℝ) else 0) ∧
          (fbar (Real.log D / Real.log (b : ℝ)) -
            C_err * hMinus (Real.log D / Real.log (b : ℝ)) / (Real.log D) ^ (1 / 10 : ℝ)) *
            oddDensity b ≤
            ∑ d ∈ (oddProd b).divisors, w d * (1 / (d.totient : ℝ)) := by
  obtain ⟨S₀, C_err, _, hCerr, hmain⟩ := exists_linSum_bounds
  refine ⟨C_err, hCerr, fun b D hb hD hs2 ↦
    ⟨linWeight S₀ false (oddProd b) D,
      fun d ↦ abs_linWeight_le_one S₀ _ false (oddProd b) D d rfl,
      fun d hnd ↦ linWeight_eq_zero_of_not_dvd S₀ _ false (oddProd b) D d rfl (oddProd_squarefree b) hnd,
      fun d hDd ↦ linWeight_eq_zero_of_le S₀ _ false (oddProd b) D d rfl (oddProd_squarefree b)
        (by linarith) (fun _ q hq ↦ by
          have hqb : (q : ℝ) ≤ (b : ℝ) := by exact_mod_cast (mem_primeFactors_oddProd.mp hq).2.2
          have hq_pos : (0 : ℝ) < q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
          have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
          rw [← Real.exp_log (by positivity : (0 : ℝ) < (q : ℝ) ^ 2),
            ← Real.exp_log (by linarith : 0 < D)]
          apply Real.exp_le_exp.mpr
          rw [Real.log_pow]
          have h1 := Real.log_le_log hq_pos hqb
          have h2 := (le_div_iff₀ hlogb).mp hs2
          norm_num; linarith) hDd,
      fun m ↦ (linWeight_moebius S₀ _ (oddProd b) D m rfl (oddProd_squarefree b)).2,
      (hmain b D hb hD).2 hs2⟩⟩

end MersennePrimes.LinearSieve
