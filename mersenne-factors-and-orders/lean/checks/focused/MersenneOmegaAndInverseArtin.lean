module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import PaperLib.NumberTheory.Cyclotomic.Evaluation
import Mathlib.Tactic

/-!
# Mersenne Factor-Count Factorial Bound (`ω(M_p) ≤ (1/2 + o(1)) p / log₂ p`) &
# Zero-Exception Inverse-Artin Theorems (`NarrowStripPrimeOrder`, `InverseArtinFermat`)

This module proves three clean unconditional theorems from Round 16A and Round 16B
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`mersenne_omega_factorial_bound` (Round 16B Theorem 2B(1)):**
   For every prime `p ≥ 3`, writing `k = (2 ^ p - 1).primeFactors.card`,
   `(2 * p) ^ k * k.factorial < 2 ^ p`.
   By Stirling's formula this unconditionally halves the trivial bound `ω(M_p) ≤ p / log₂ p`
   to `ω(M_p) ≤ (1/2 + o(1)) * p / log₂ p`.
2. **`narrow_strip_prime_order` (Round 16A Theorem 16A-3(a), zero exceptions):**
   For EVERY odd prime `q`, if `orderOf (2 : ZMod q) ≤ Real.logb 2 q + Real.sqrt (Real.logb 2 q)`,
   then `orderOf (2 : ZMod q)` is **prime**.
3. **`inverse_artin_fermat_iff` (Round 16A Theorem 16A-3(b), zero exceptions for even order):**
   For EVERY odd prime `q` with even `d = orderOf (2 : ZMod q)`,
   `(d : ℝ) < 2 * Real.logb 2 q ↔ q = 2 ^ (d / 2) + 1`.
-/

public section

open scoped BigOperators
open Finset Real

namespace MersennePrimes.Round16Struct

/-! ### 1. Round 16B Theorem 2B(1): Factorial Bound on `ω(M_p)` -/

/-- Every prime divisor `q` of `2 ^ p - 1` (`p` odd prime) satisfies `2 * p ∣ q - 1`. -/
private lemma two_mul_prime_dvd_factor_sub_one {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q.Prime) (hdvd : q ∣ 2 ^ p - 1) :
    2 * p ∣ q - 1 := by
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by omega)
  have hq_odd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | hodd
    · have : (2 ^ p - 1) % 2 = 1 := by
        have h2p : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
        omega
      omega
    · exact hodd
  have : Fact q.Prime := ⟨hq⟩
  have h2p : (2 : ZMod q) ^ p = 1 := by
    have h0 : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hord_dvd : orderOf (2 : ZMod q) ∣ p := orderOf_dvd_of_pow_eq_one h2p
  have hord_ne1 : orderOf (2 : ZMod q) ≠ 1 := by
    intro h1'
    have h2eq1 : (2 : ZMod q) = 1 := by simpa [h1'] using pow_orderOf_eq_one (2 : ZMod q)
    have h10 : (1 : ZMod q) = 0 := by linear_combination h2eq1
    exact one_ne_zero h10
  have hord_eq : orderOf (2 : ZMod q) = p := (hp.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have h2ne : (2 : ZMod q) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp h0); omega
  have hp_dvd : p ∣ q - 1 := hord_eq ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)
  have h2_dvd : 2 ∣ q - 1 := ⟨(q - 1) / 2, by omega⟩
  have hcop : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h ↦ by
    have := ((Nat.dvd_prime hp).mp h).resolve_left (by decide); omega
  exact hcop.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd

/-- For any finite set `S` of positive integers, `S.card.factorial ≤ ∏ x ∈ S, x`. -/
private lemma factorial_le_prod_pos (S : Finset ℕ) (hpos : ∀ x ∈ S, 1 ≤ x) :
    S.card.factorial ≤ ∏ x ∈ S, x := by
  induction hn : S.card generalizing S with
  | zero =>
    rw [Finset.card_eq_zero.mp hn]; simp
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set m := S.max' hne
    have hm_mem : m ∈ S := Finset.max'_mem S hne
    have hsub : S ⊆ Finset.Icc 1 m := fun x hx ↦
      Finset.mem_Icc.mpr ⟨hpos x hx, Finset.le_max' S x hx⟩
    have hm_ge : k + 1 ≤ m := by
      have h1 := Finset.card_le_card hsub
      simp only [Nat.card_Icc] at h1
      omega
    have herase_card : (S.erase m).card = k := by
      rw [Finset.card_erase_of_mem hm_mem, hn]; omega
    have ih' : k.factorial ≤ ∏ x ∈ S.erase m, x :=
      ih (S.erase m) (fun x hx ↦ hpos x (Finset.mem_of_mem_erase hx)) herase_card
    rw [Nat.factorial_succ, ← Finset.mul_prod_erase S (fun x ↦ x) hm_mem]
    exact Nat.mul_le_mul hm_ge ih'

/-- **Round 16B Theorem 2B(1) (`mersenne_omega_factorial_bound`):**
For every prime `p ≥ 3`, letting `k = (2 ^ p - 1).primeFactors.card`,
`(2 * p) ^ k * k.factorial < 2 ^ p`. -/
theorem mersenne_omega_factorial_bound {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (2 * p) ^ (2 ^ p - 1).primeFactors.card * (2 ^ p - 1).primeFactors.card.factorial < 2 ^ p := by
  set S := (2 ^ p - 1).primeFactors
  have hMp_pos : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := le_self_pow₀ (by omega) hp.ne_zero
    omega
  have hprod_dvd : (∏ q ∈ S, q) ∣ 2 ^ p - 1 := Nat.prod_primeFactors_dvd (2 ^ p - 1)
  have hprod_le : ∏ q ∈ S, q ≤ 2 ^ p - 1 := Nat.le_of_dvd hMp_pos hprod_dvd
  -- Map each `q ∈ S` injectively to `j(q) = (q - 1) / (2 * p) ≥ 1`, with `q = 2 * p * j(q) + 1 > 2 * p * j(q)`!
  let j : ℕ → ℕ := fun q ↦ (q - 1) / (2 * p)
  have hj_eq : ∀ q ∈ S, q = 2 * p * j q + 1 := fun q hq ↦ by
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hdvd : q ∣ 2 ^ p - 1 := Nat.dvd_of_mem_primeFactors hq
    have h2p := two_mul_prime_dvd_factor_sub_one hp hp3 hqP hdvd
    have hmul : 2 * p * j q = q - 1 := Nat.mul_div_cancel' h2p
    have hq1 : 1 ≤ q := hqP.one_lt.le
    omega
  have hj_pos : ∀ q ∈ S, 1 ≤ j q := fun q hq ↦ by
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
    have heq := hj_eq q hq
    have : 2 ≤ q := hqP.two_le
    by_contra h0; have : j q = 0 := by omega
    rw [this] at heq; omega
  have hj_inj : Set.InjOn j (S : Set ℕ) := fun a ha b hb hab ↦ by
    have ha' := hj_eq a (Finset.mem_coe.mp ha)
    have hb' := hj_eq b (Finset.mem_coe.mp hb)
    rw [ha', hb', hab]
  have hJ_card : (S.image j).card = S.card := Finset.card_image_of_injOn hj_inj
  have hJ_fac : S.card.factorial ≤ ∏ x ∈ S.image j, x := by
    rw [← hJ_card]
    refine factorial_le_prod_pos (S.image j) fun x hx ↦ ?_
    rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
    exact hj_pos q hq
  have hprod_ge : (2 * p) ^ S.card * S.card.factorial ≤ ∏ q ∈ S, q := by
    calc (2 * p) ^ S.card * S.card.factorial
        ≤ (2 * p) ^ S.card * ∏ x ∈ S.image j, x := Nat.mul_le_mul_left _ hJ_fac
      _ = (2 * p) ^ S.card * ∏ q ∈ S, j q := by rw [Finset.prod_image hj_inj]
      _ = (∏ _q ∈ S, (2 * p)) * ∏ q ∈ S, j q := by rw [Finset.prod_const]
      _ = ∏ q ∈ S, (2 * p * j q) := (Finset.prod_mul_distrib).symm
      _ ≤ ∏ q ∈ S, q := by
          gcongr with q hq
          have := hj_eq q hq; omega
  omega

/-! ### 2. Round 16A Theorem 16A-3: Zero-Exception `NarrowStripPrimeOrder` & `InverseArtinFermat` -/

/-- Exact divisibility: for any proper divisor `b ∣ d` (`b < d`),
`(2 ^ b - 1) * Nat.cyclotomicEval d 2 ∣ 2 ^ d - 1`. -/
private lemma mul_cyclotomicEval_dvd_pow_sub_one {d b : ℕ} (hd : 0 < d) (hb : b ∣ d) (hblt : b < d) :
    (2 ^ b - 1) * Nat.cyclotomicEval d 2 ∣ 2 ^ d - 1 := by
  have h1 : ∏ m ∈ b.divisors, Nat.cyclotomicEval m 2 = 2 ^ b - 1 := by
    have := Nat.prod_cyclotomicEval_eq_pow_sub_one (Nat.pos_of_dvd_of_pos hb hd) (by omega : 1 ≤ 2)
    simpa using this
  have h2 : ∏ m ∈ d.divisors, Nat.cyclotomicEval m 2 = 2 ^ d - 1 := by
    have := Nat.prod_cyclotomicEval_eq_pow_sub_one hd (by omega : 1 ≤ 2)
    simpa using this
  have hsub : insert d b.divisors ⊆ d.divisors := by
    intro m hm
    rw [Finset.mem_insert] at hm
    rcases hm with rfl | hmb
    · exact Nat.mem_divisors.mpr ⟨dvd_refl m, hd.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hmb) hb, hd.ne'⟩
  have hdnmem : d ∉ b.divisors := fun hdmem ↦ by
    have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hb hd) (Nat.dvd_of_mem_divisors hdmem)
    omega
  have hdvd_prod := Finset.prod_dvd_prod_of_subset (insert d b.divisors) d.divisors
    (fun m ↦ Nat.cyclotomicEval m 2) hsub
  rw [Finset.prod_insert hdnmem, h1, h2, mul_comm] at hdvd_prod
  exact hdvd_prod

/-- For every odd prime `q`, `q ∣ Nat.cyclotomicEval (orderOf (2 : ZMod q)) 2`. -/
private lemma prime_dvd_cyclotomicEval_orderOf {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) :
    q ∣ Nat.cyclotomicEval (orderOf (2 : ZMod q)) 2 := by
  have : Fact q.Prime := ⟨hq⟩
  set d := orderOf (2 : ZMod q)
  have hd_pos : 0 < d := by
    have h2ne : (2 : ZMod q) ≠ 0 := fun h0 ↦ by
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp h0); omega
    exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨q - 1, by omega, ZMod.pow_card_sub_one_eq_one h2ne⟩)
  have hq_dvd_pow : q ∣ 2 ^ d - 1 := by
    have hpow : (2 : ZMod q) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod q)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow d 2 (by omega)),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow, sub_self]
  rw [← Nat.prod_cyclotomicEval_eq_pow_sub_one hd_pos (by omega : 1 ≤ 2)] at hq_dvd_pow
  have hfin : ∀ s : Finset ℕ, q ∣ ∏ m ∈ s, Nat.cyclotomicEval m 2 →
      ∃ m ∈ s, q ∣ Nat.cyclotomicEval m 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro h; simp at h; omega
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      intro h
      rcases hq.dvd_mul.mp h with hqa | hqs
      · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
      · rcases ih hqs with ⟨m, hm, hqm⟩
        exact ⟨m, Finset.mem_insert_of_mem hm, hqm⟩
  obtain ⟨m, hm_div, hq_dvd_m⟩ := hfin d.divisors hq_dvd_pow
  have hm_dvd_d : m ∣ d := Nat.dvd_of_mem_divisors hm_div
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd_d hd_pos
  have hq_dvd_m_pow : q ∣ 2 ^ m - 1 := by
    have hdiv_pow : Nat.cyclotomicEval m 2 ∣ 2 ^ m - 1 := by
      rw [← Nat.prod_cyclotomicEval_eq_pow_sub_one hm_pos (by omega : 1 ≤ 2)]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl m, hm_pos.ne'⟩)
    exact dvd_trans hq_dvd_m hdiv_pow
  have hpow_m : (2 : ZMod q) ^ m = 1 := by
    have h0 : ((2 ^ m - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hq_dvd_m_pow
    rw [Nat.cast_sub (Nat.one_le_pow m 2 (by omega)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hd_dvd_m : d ∣ m := orderOf_dvd_of_pow_eq_one hpow_m
  have hmd : m = d := Nat.dvd_antisymm hm_dvd_d hd_dvd_m
  exact hmd ▸ hq_dvd_m

/-- **Round 16A Theorem 16A-3(a) (`narrow_strip_prime_order`, zero exceptions):**
For EVERY odd prime `q`, if `orderOf (2 : ZMod q) ≤ Real.logb 2 q + Real.sqrt (Real.logb 2 q)`,
then `orderOf (2 : ZMod q)` is **prime**. -/
theorem narrow_strip_prime_order {q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hstrip : (orderOf (2 : ZMod q) : ℝ) ≤ Real.logb 2 (q : ℝ) + Real.sqrt (Real.logb 2 (q : ℝ))) :
    (orderOf (2 : ZMod q)).Prime := by
  have : Fact q.Prime := ⟨hq⟩
  set d := orderOf (2 : ZMod q)
  have hd_pos : 0 < d := by
    have h2ne : (2 : ZMod q) ≠ 0 := fun h0 ↦ by
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp h0); omega
    exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨q - 1, by omega, ZMod.pow_card_sub_one_eq_one h2ne⟩)
  have hd_gt1 : 1 < d := by
    by_contra hle
    have hd1 : d = 1 := by omega
    have h2eq1 : (2 : ZMod q) = 1 := by
      have h := pow_orderOf_eq_one (2 : ZMod q)
      rwa [show orderOf (2 : ZMod q) = 1 from hd1, pow_one] at h
    have h10 : (1 : ZMod q) = 0 := by linear_combination h2eq1
    exact one_ne_zero h10
  by_contra hnotP
  -- Let `a = d.minFac` (`2 ≤ a`, `a^2 ≤ d`) and `b = d / a` (`a ≤ b`, `b < d`, `b ∣ d`, `d = a * b ≤ b ^ 2`).
  set a := d.minFac
  set b := d / a
  have haP : a.Prime := Nat.minFac_prime hd_gt1.ne'
  have ha_sq : a ^ 2 ≤ d := by
    have := Nat.minFac_sq_le_self hd_pos hnotP
    simpa [sq] using this
  have hab : a * b = d := Nat.mul_div_cancel' (Nat.minFac_dvd d)
  have ha_le_b : a ≤ b := by nlinarith
  have hb_ge2 : 2 ≤ b := le_trans haP.two_le ha_le_b
  have hb_lt_d : b < d := by nlinarith [haP.two_le]
  have hd_le_bsq : d ≤ b ^ 2 := by nlinarith
  have hb_dvd : b ∣ d := ⟨a, by linarith⟩
  -- Key divisibility: `q * (2^b - 1) ≤ (2^b - 1) * Φ_d(2) ≤ 2^d - 1 < 2^d`!
  have hq_dvd_cyc : q ∣ Nat.cyclotomicEval d 2 := prime_dvd_cyclotomicEval_orderOf hq hq2
  have hprod_dvd : (2 ^ b - 1) * q ∣ 2 ^ d - 1 :=
    dvd_trans (mul_dvd_mul_left _ hq_dvd_cyc) (mul_cyclotomicEval_dvd_pow_sub_one hd_pos hb_dvd hb_lt_d)
  have hprod_lt : (2 ^ b - 1) * q < 2 ^ d := by
    have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
    have hle := Nat.le_of_dvd (by
      have : 2 ≤ 2 ^ d := le_self_pow₀ (by omega) hd_pos.ne'
      omega) hprod_dvd
    omega
  have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hlog_pos : 0 < Real.logb 2 (q : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast hq.one_lt)
  by_cases hb2 : b = 2
  · -- Only case: `a = 2, b = 2, d = 4`, so `3 * q < 16` → `q ∈ {3, 5}`, and `q ∣ Φ_4(2) = 5` → `q = 5`!
    have ha2 : a = 2 := by have := haP.two_le; omega
    have hd4 : d = 4 := by nlinarith
    have hq_le5 : q ≤ 5 := by rw [hb2, hd4] at hprod_lt; omega
    -- Check `logb 2 q < 7 / 3` (since `q^3 ≤ 125 < 128 = 2^7`) → `logb 2 q + √(logb 2 q) < 7/3 + 8/5 < 4 = d`!
    have hq3 : ((q : ℝ)) ^ 3 < (2 : ℝ) ^ (7 : ℕ) := by
      have hnat : q ^ 3 < 2 ^ 7 := calc
        q ^ 3 ≤ 5 ^ 3 := Nat.pow_le_pow_left hq_le5 3
        _ < 2 ^ 7 := by decide
      exact_mod_cast hnat
    have hlog_lt : Real.logb 2 (q : ℝ) < 7 / 3 := by
      have h1 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (pow_pos hq_posR 3) hq3
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h1
      norm_num at h1; linarith
    have hsqrt_lt : Real.sqrt (Real.logb 2 (q : ℝ)) < 8 / 5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    rw [hd4] at hstrip
    norm_num at hstrip
    linarith
  · -- General case `b ≥ 3`: `(2^b - 1)^4 > 2^(4*b - 1)`, so `q^4 < 2^(4*d - 4*b + 1)`, hence `logb 2 q < d - b + 1/4`!
    have hb3 : 3 ≤ b := by omega
    have hpow4 : 2 ^ (4 * b - 1) < (2 ^ b - 1) ^ 4 := by
      -- Since `b ≥ 3`, `8 ≤ 2^b`, so `7 * 2^b ≤ 8 * (2^b - 1)`, hence `2401 * 2^(4b) ≤ 4096 * (2^b - 1)^4`,
      -- and `2048 < 2401` gives `2^(4b - 1) * 4096 = 2048 * 2^(4b) < 2401 * 2^(4b) ≤ 4096 * (2^b - 1)^4`!
      have h8 : 8 ≤ 2 ^ b := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb3
      have hlin : 7 * 2 ^ b ≤ 8 * (2 ^ b - 1) := by omega
      have hp4 : (7 * 2 ^ b) ^ 4 ≤ (8 * (2 ^ b - 1)) ^ 4 := Nat.pow_le_pow_left hlin 4
      have hlhs : (7 * 2 ^ b) ^ 4 = 2401 * 2 ^ (4 * b) := by
        rw [mul_pow, ← pow_mul, mul_comm b 4]; norm_num
      have hrhs : (8 * (2 ^ b - 1)) ^ 4 = 4096 * (2 ^ b - 1) ^ 4 := by rw [mul_pow]; norm_num
      have hhalf : 2 * 2 ^ (4 * b - 1) = 2 ^ (4 * b) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
      have hpos : 0 < 2 ^ (4 * b - 1) := Nat.pos_of_ne_zero (by positivity)
      omega
    have hq4_lt : q ^ 4 < 2 ^ (4 * d - 4 * b + 1) := by
      have h1 : (2 ^ b - 1) ^ 4 * q ^ 4 < (2 ^ d) ^ 4 := by
        rw [← mul_pow]; exact Nat.pow_lt_pow_left hprod_lt (by decide)
      have h2 : 2 ^ (4 * b - 1) * q ^ 4 < 2 ^ (4 * d) := by
        have hlt := Nat.mul_lt_mul_of_pos_right hpow4 (pow_pos hq.pos 4)
        have h4d : (2 ^ d) ^ 4 = 2 ^ (4 * d) := by rw [← pow_mul, mul_comm d 4]
        omega
      have hsplit : 2 ^ (4 * d) = 2 ^ (4 * b - 1) * 2 ^ (4 * d - 4 * b + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit] at h2
      exact Nat.lt_of_mul_lt_mul_left h2
    have hq4_ltR : (q : ℝ) ^ 4 < (2 : ℝ) ^ (4 * d - 4 * b + 1 : ℕ) := by exact_mod_cast hq4_lt
    have hlog_lt : Real.logb 2 (q : ℝ) < (d : ℝ) - (b : ℝ) + 1 / 4 := by
      have h1 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (pow_pos hq_posR 4) hq4_ltR
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h1
      have hcast : ((4 * d - 4 * b + 1 : ℕ) : ℝ) = 4 * (d : ℝ) - 4 * (b : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast] at h1
      norm_num at h1; linarith
    -- Now `d - logb 2 q > b - 1/4 > 0`, AND `(b - 1/4)^2 > d - b + 1/4 > logb 2 q` (since `d ≤ b^2` and `b ≥ 3`)!
    have hsqrt_lt : Real.sqrt (Real.logb 2 (q : ℝ)) < (b : ℝ) - 1 / 4 := by
      have hbR : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3
      have hdR : (d : ℝ) ≤ (b : ℝ) ^ 2 := by exact_mod_cast hd_le_bsq
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    linarith

/-- **Round 16A Theorem 16A-3(b) (`inverse_artin_fermat_iff`, zero exceptions for even order):**
For EVERY odd prime `q` whose multiplicative order `d = orderOf (2 : ZMod q)` is even,
`(d : ℝ) < 2 * Real.logb 2 q ↔ q = 2 ^ (d / 2) + 1`. -/
theorem inverse_artin_fermat_iff {q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (heven : 2 ∣ orderOf (2 : ZMod q)) :
    (orderOf (2 : ZMod q) : ℝ) < 2 * Real.logb 2 (q : ℝ) ↔ q = 2 ^ (orderOf (2 : ZMod q) / 2) + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  set d := orderOf (2 : ZMod q)
  set h := d / 2
  have hd_eq : d = 2 * h := (Nat.mul_div_cancel' heven).symm
  have hd_pos : 0 < d := by
    have h2ne : (2 : ZMod q) ≠ 0 := fun h0 ↦ by
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp h0); omega
    exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨q - 1, by omega, ZMod.pow_card_sub_one_eq_one h2ne⟩)
  have hh_pos : 1 ≤ h := by omega
  have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  -- First show `q ∣ 2 ^ h + 1`!
  have hq_dvd_add : q ∣ 2 ^ h + 1 := by
    have hpow2 : (2 : ZMod q) ^ (2 * h) = 1 := hd_eq ▸ pow_orderOf_eq_one (2 : ZMod q)
    have hsq : ((2 : ZMod q) ^ h - 1) * ((2 : ZMod q) ^ h + 1) = 0 := by
      have : (2 : ZMod q) ^ h * (2 : ZMod q) ^ h = 1 := by
        rw [← pow_add, show h + h = 2 * h by omega, hpow2]
      linear_combination this
    rcases mul_eq_zero.mp hsq with hminus | hplus
    · exfalso
      have hpow_h : (2 : ZMod q) ^ h = 1 := sub_eq_zero.mp hminus
      have hdvd : d ∣ h := orderOf_dvd_of_pow_eq_one hpow_h
      have := Nat.le_of_dvd hh_pos hdvd
      omega
    · rw [← ZMod.natCast_eq_zero_iff]; simpa using hplus
  constructor
  · intro hlt
    by_contra hne
    obtain ⟨c, hc⟩ := hq_dvd_add
    have hc_ne0 : c ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hc; exact Nat.succ_ne_zero _ hc
    have hc_ne1 : c ≠ 1 := fun h1 ↦ hne (by rw [h1, mul_one] at hc; exact hc.symm)
    have hc_ge2 : 2 ≤ c := by omega
    have hq_lt_2h : q < 2 ^ h := by nlinarith
    have hq_ltR : (q : ℝ) < (2 : ℝ) ^ h := by exact_mod_cast hq_lt_2h
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hq_posR hq_ltR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
    have hdR : (d : ℝ) = 2 * (h : ℝ) := by exact_mod_cast hd_eq
    linarith
  · intro hqeq
    have h2h_lt : (2 : ℝ) ^ h < (q : ℝ) := by
      have hqeq' : q = 2 ^ h + 1 := hqeq
      have : 2 ^ h < q := by omega
      exact_mod_cast this
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity : (0 : ℝ) < (2 : ℝ) ^ h) h2h_lt
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
    have hdR : (d : ℝ) = 2 * (h : ℝ) := by exact_mod_cast hd_eq
    linarith

end MersennePrimes.Round16Struct
