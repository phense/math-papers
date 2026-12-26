module

public import Mathlib.Data.Nat.Factors
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

public section
noncomputable section

namespace MersennePrimes.TwoSamplesBridge

open Finset Real
open scoped Classical

/-- Elementary exponential growth bound: `2 * m^2 + 1 < 2^m - 1` for all `m ≥ 7`. -/
private lemma two_mul_sq_add_one_lt_pow_two {m : ℕ} (hm : 7 ≤ m) :
    2 * m ^ 2 + 1 < 2 ^ m - 1 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have hsq : 2 * (k + 1) ^ 2 + 1 = 2 * k ^ 2 + 4 * k + 3 := by ring
    have h4 : 4 * k + 3 < 2 * k ^ 2 + 2 := by nlinarith
    omega

/-- If `2^d - 1` is prime then `d` is prime. -/
private lemma prime_of_mersenne_prime {d : ℕ} (h : (2 ^ d - 1).Prime) : d.Prime := by
  have hd2 : 2 ≤ d := by
    by_contra! hd
    interval_cases d <;> norm_num at h
  rw [Nat.prime_def_lt]
  refine ⟨hd2, fun m hm_lt hm ↦ ?_⟩
  rcases eq_or_ne m 1 with rfl | hm1
  · rfl
  · exfalso
    have hm2 : 2 ≤ m := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at hm; omega
      · omega
    obtain ⟨t, ht⟩ := hm
    have hdvd : 2 ^ m - 1 ∣ 2 ^ d - 1 := by
      rw [ht, pow_mul]
      exact Nat.sub_one_dvd_pow_sub_one (2 ^ m) t
    have hgt1 : 1 < 2 ^ m - 1 := by
      have : 4 ≤ 2 ^ m := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hm2)
      omega
    have hlt : 2 ^ m - 1 < 2 ^ d - 1 := by
      have h1 : 2 ^ m < 2 ^ d := Nat.pow_lt_pow_right (by decide) hm_lt
      have h2 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
      omega
    rcases (Nat.dvd_prime h).mp hdvd with h1 | h2 <;> omega

/-- Pure integer core of `InverseArtinSpectralGap`: for EVERY odd prime `q > 73`, setting
`d = orderOf (2 : ZMod q)`, we have `2 ^ d ≤ 2 * d * q` if and only if `q = 2 ^ d - 1`. -/
theorem inverse_artin_spectral_gap_nat {q : ℕ} (hq : q.Prime) (hq73 : 73 < q) :
    2 ^ orderOf (2 : ZMod q) ≤ 2 * orderOf (2 : ZMod q) * q ↔
      q = 2 ^ orderOf (2 : ZMod q) - 1 := by
  set d := orderOf (2 : ZMod q)
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hd_pos : 0 < d :=
    Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (by omega : q - 1 ≠ 0)
      (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)))
  have hd_ge2 : 2 ≤ d := by
    by_contra! hd1
    have hd_eq : d = 1 := by omega
    have hpow : (2 : ZMod q) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod q)
    rw [hd_eq, pow_one] at hpow
    have h10 : (1 : ZMod q) = 0 := by linear_combination hpow
    exact one_ne_zero h10
  have hqdvd : q ∣ 2 ^ d - 1 := by
    have hpow : ((2 ^ d : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      push_cast; exact pow_orderOf_eq_one (2 : ZMod q)
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, hpow, Nat.cast_one, sub_self]
  constructor
  · intro hle
    by_contra hne
    -- Show 2 * d * q < 2 ^ d in both cases (d prime vs d composite), contradicting hle
    suffices hstrict : 2 * d * q < 2 ^ d by omega
    by_cases hd_prime : d.Prime
    · -- Case 1: d is prime and q properly divides 2^d - 1
      have hd_odd : Odd d := by
        rcases hd_prime.eq_two_or_odd with hd2 | hodd
        · rw [hd2] at hqdvd
          have : q ≤ 3 := Nat.le_of_dvd (by decide) hqdvd
          omega
        · exact Nat.odd_iff.mpr hodd
      have hqlt : q < 2 ^ d - 1 :=
        lt_of_le_of_ne (Nat.le_of_dvd (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hd_ge2; omega) hqdvd) hne
      obtain ⟨c, hc⟩ := hqdvd
      have hc_gt1 : 1 < c := by nlinarith
      obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
      have hr_dvd_M : r ∣ 2 ^ d - 1 := dvd_trans hr_dvd ⟨q, by linarith⟩
      have hr_odd : r ≠ 2 := by
        intro h2
        subst h2
        have h2p : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
        have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
        omega
      -- Show orderOf (2 : ZMod r) = d, hence d ∣ r - 1 and 2*d + 1 ≤ r
      have : Fact r.Prime := ⟨hr_prime⟩
      have h2pow_r : (2 : ZMod r) ^ d = 1 := by
        have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
        have hz : ((2 ^ d - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hr_dvd_M
        rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hz
        exact hz
      have hord_dvd_d : orderOf (2 : ZMod r) ∣ d := orderOf_dvd_of_pow_eq_one h2pow_r
      have hord_ne1 : orderOf (2 : ZMod r) ≠ 1 := by
        intro h1
        have h21 : (2 : ZMod r) ^ orderOf (2 : ZMod r) = 1 := pow_orderOf_eq_one (2 : ZMod r)
        rw [h1, pow_one] at h21
        exact one_ne_zero (by linear_combination h21 : (1 : ZMod r) = 0)
      have hord_eq_d : orderOf (2 : ZMod r) = d :=
        (Nat.dvd_prime hd_prime).mp hord_dvd_d |>.resolve_left hord_ne1
      have hd_dvd_r1 : d ∣ r - 1 := by
        rw [← hord_eq_d]
        have h2ne_r : (2 : ZMod r) ≠ 0 := by
          intro h0
          have := (Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp h0)
          have := hr_prime.two_le; omega
        exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne_r)
      have hr_odd' : r % 2 = 1 := (hr_prime.eq_two_or_odd).resolve_left hr_odd
      have hr_ge : 2 * d + 1 ≤ r := by
        obtain ⟨k, hk⟩ := hd_dvd_r1
        have hk_pos : 0 < k := by
          by_contra! hk0
          have : k = 0 := by omega
          rw [this, mul_zero] at hk
          have := hr_prime.two_le; omega
        have hk_even : Even k := by
          rcases Nat.even_or_odd k with hev | ⟨t, ht⟩
          · exact hev
          · exfalso
            obtain ⟨u, hu⟩ := hd_odd
            have hodd_dk : (d * k) % 2 = 1 := by
              rw [hu, ht]; ring_nf; omega
            have hev_r1 : (r - 1) % 2 = 0 := by omega
            omega
        obtain ⟨j, hj⟩ := hk_even
        have hj1 : 1 ≤ j := by omega
        have h2d_le : 2 * d ≤ d * k := by nlinarith
        omega
      have hc_ge : 2 * d + 1 ≤ c := le_trans hr_ge (Nat.le_of_dvd (by omega) hr_dvd)
      have hprod : (2 * d + 1) * q ≤ 2 ^ d - 1 := by nlinarith
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
      have hprod' : (2 * d + 1) * q + 1 ≤ 2 ^ d := by omega
      nlinarith
    · -- Case 2: d is composite, let ℓ = d.minFac, m = d / ℓ
      set ℓ := d.minFac
      set m := d / ℓ
      have hℓ_prime : ℓ.Prime := Nat.minFac_prime (by omega)
      have hℓ_dvd : ℓ ∣ d := Nat.minFac_dvd d
      have hlm : ℓ * m = d := Nat.mul_div_cancel' hℓ_dvd
      have hℓ_ge2 : 2 ≤ ℓ := hℓ_prime.two_le
      have hm_lt : m < d := Nat.div_lt_self hd_pos hℓ_prime.one_lt
      have hm_ge_ℓ : ℓ ≤ m := by
        have hsq : ℓ ^ 2 ≤ d := Nat.minFac_sq_le_self (by omega) hd_prime
        nlinarith
      have hd_le_msq : d ≤ m ^ 2 := by nlinarith
      -- q does not divide 2^m - 1 by minimality of orderOf (2 : ZMod q)
      have hq_ndvd : ¬ (q ∣ 2 ^ m - 1) := by
        intro hdvd_m
        have h1m : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
        have hpow_m : (2 : ZMod q) ^ m = 1 := by
          have hz : ((2 ^ m - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_m
          rw [Nat.cast_sub h1m, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hz
          exact hz
        have hd_dvd_m : d ∣ m := orderOf_dvd_of_pow_eq_one hpow_m
        have hm_pos : 0 < m := by omega
        have := Nat.le_of_dvd hm_pos hd_dvd_m
        omega
      have hcop : Nat.Coprime q (2 ^ m - 1) := (hq.coprime_iff_not_dvd).mpr hq_ndvd
      have hsub_dvd : 2 ^ m - 1 ∣ 2 ^ d - 1 := by
        rw [← hlm, mul_comm, pow_mul]
        exact Nat.sub_one_dvd_pow_sub_one (2 ^ m) ℓ
      have hprod_dvd : q * (2 ^ m - 1) ∣ 2 ^ d - 1 := hcop.mul_dvd_of_dvd_of_dvd hqdvd hsub_dvd
      have hprod_le : q * (2 ^ m - 1) ≤ 2 ^ d - 1 :=
        Nat.le_of_dvd (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hd_ge2; omega) hprod_dvd
      by_cases hm7 : 7 ≤ m
      · have hgrow := two_mul_sq_add_one_lt_pow_two hm7
        have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
        have hprod' : q * (2 ^ m - 1) + 1 ≤ 2 ^ d := by omega
        nlinarith
      · -- Finite case: 2 ≤ ℓ ≤ m ≤ 6
        have hcases : (ℓ = 2 ∧ m = 2) ∨ (ℓ = 2 ∧ m = 3) ∨ (ℓ = 3 ∧ m = 3) ∨
            (ℓ = 2 ∧ m = 4) ∨ (ℓ = 2 ∧ m = 5) ∨ (ℓ = 3 ∧ m = 5) ∨
            (ℓ = 5 ∧ m = 5) ∨ (ℓ = 2 ∧ m = 6) := by
          have hℓ_le6 : ℓ ≤ 6 := by omega
          have hℓ_vals : ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 5 := by
            interval_cases ℓ
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exfalso; exact (by decide : ¬ Nat.Prime 4) hℓ_prime
            · exact Or.inr (Or.inr rfl)
            · exfalso; exact (by decide : ¬ Nat.Prime 6) hℓ_prime
          rcases hℓ_vals with hℓ2 | hℓ3 | hℓ5
          · interval_cases m <;> omega
          · interval_cases m <;> try omega
            · exfalso
              have hd12 : d = 12 := by rw [← hlm, hℓ3]
              have : ℓ = 2 := by change d.minFac = 2; rw [hd12]; decide
              omega
            · exfalso
              have hd18 : d = 18 := by rw [← hlm, hℓ3]
              have : ℓ = 2 := by change d.minFac = 2; rw [hd18]; decide
              omega
          · interval_cases m <;> try omega
            · exfalso
              have hd30 : d = 30 := by rw [← hlm, hℓ5]
              have : ℓ = 2 := by change d.minFac = 2; rw [hd30]; decide
              omega
        rcases hcases with ⟨hℓ2, hm2⟩ | ⟨hℓ2, hm3⟩ | ⟨hℓ3, hm3⟩ | ⟨hℓ2, hm4⟩ |
            ⟨hℓ2, hm5⟩ | ⟨hℓ3, hm5⟩ | ⟨hℓ5, hm5⟩ | ⟨hℓ2, hm6⟩
        · have hd4 : d = 4 := by rw [← hlm, hℓ2, hm2]
          rw [hd4] at hqdvd; have := Nat.le_of_dvd (by decide) hqdvd; omega
        · have hd6 : d = 6 := by rw [← hlm, hℓ2, hm3]
          rw [hd6] at hqdvd; have := Nat.le_of_dvd (by decide) hqdvd; omega
        · have hd9 : d = 9 := by rw [← hlm, hℓ3, hm3]
          rw [hd9] at hqdvd
          have h511 : 2 ^ 9 - 1 = 7 * 73 := by decide
          rw [h511] at hqdvd
          rcases hq.dvd_mul.mp hqdvd with h7 | h73'
          · have := Nat.le_of_dvd (by decide) h7; omega
          · have := Nat.le_of_dvd (by decide) h73'; omega
        · have hd8 : d = 8 := by rw [← hlm, hℓ2, hm4]
          rw [hd8] at hqdvd
          have h255 : 2 ^ 8 - 1 = 15 * 17 := by decide
          rw [h255] at hqdvd
          rcases hq.dvd_mul.mp hqdvd with h15 | h17
          · have := Nat.le_of_dvd (by decide) h15; omega
          · have := Nat.le_of_dvd (by decide) h17; omega
        · have hd10 : d = 10 := by rw [← hlm, hℓ2, hm5]
          rw [hd10] at hqdvd
          have h1023 : 2 ^ 10 - 1 = 33 * 31 := by decide
          rw [h1023] at hqdvd
          rcases hq.dvd_mul.mp hqdvd with h33 | h31
          · have := Nat.le_of_dvd (by decide) h33; omega
          · have := Nat.le_of_dvd (by decide) h31; omega
        · have hd15 : d = 15 := by rw [← hlm, hℓ3, hm5]
          rw [hd15, hm5] at hprod_le; norm_num at hprod_le; rw [hd15]; omega
        · have hd25 : d = 25 := by rw [← hlm, hℓ5, hm5]
          rw [hd25] at hqdvd
          have hfact : 2 ^ 25 - 1 = 31 * (601 * 1801) := by decide
          rw [hfact] at hqdvd
          have hq_le_1801 : q ≤ 1801 := by
            rcases hq.dvd_mul.mp hqdvd with h31 | hrest
            · have := Nat.le_of_dvd (by decide) h31; omega
            · rcases hq.dvd_mul.mp hrest with h601 | h1801
              · have := Nat.le_of_dvd (by decide) h601; omega
              · exact Nat.le_of_dvd (by decide) h1801
          rw [hd25]; omega
        · have hd12 : d = 12 := by rw [← hlm, hℓ2, hm6]
          rw [hd12, hm6] at hprod_le; norm_num at hprod_le; rw [hd12]; omega
  · intro hqeq
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    have h2d : 2 ^ d = q + 1 := by omega
    nlinarith

/-- Real `logb 2` version of `InverseArtinSpectralGap` (Theorem W1-B2):
for EVERY odd prime `q > 73`,
`orderOf (2 : ZMod q) ≤ logb 2 q + logb 2 (2 * logb 2 q)` iff `q` is a Mersenne prime! -/
theorem inverse_artin_spectral_gap_real {q : ℕ} (hq : q.Prime) (hq73 : 73 < q) :
    (orderOf (2 : ZMod q) : ℝ) ≤
        Real.logb 2 (q : ℝ) + Real.logb 2 (2 * Real.logb 2 (q : ℝ)) ↔
      ∃ p : ℕ, p.Prime ∧ q = 2 ^ p - 1 := by
  set d := orderOf (2 : ZMod q)
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp h0)
    omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hlogq_gt6 : (6 : ℝ) < Real.logb 2 (q : ℝ) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) hq_pos]
    have : (2 : ℝ) ^ (6 : ℝ) = 64 := by norm_num
    rw [this]
    exact_mod_cast (by omega : 64 < q)
  have h2logq_pos : 0 < 2 * Real.logb 2 (q : ℝ) := by linarith
  have hq_lt_pow : q < 2 ^ d := by
    have hpow : ((2 ^ d : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      push_cast; exact pow_orderOf_eq_one (2 : ZMod q)
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    have hqdvd : q ∣ 2 ^ d - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, hpow, Nat.cast_one, sub_self]
    have hd_pos : 0 < d :=
      Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (by omega : q - 1 ≠ 0)
        (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)))
    have hle := Nat.le_of_dvd (by
      have h2d : 2 ≤ 2 ^ d := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hd_pos)
      omega) hqdvd
    omega
  have hlogq_lt_d : Real.logb 2 (q : ℝ) < (d : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hq_pos]
    rw [Real.rpow_natCast]
    exact_mod_cast hq_lt_pow
  constructor
  · intro hreal
    rw [← Real.logb_mul hq_pos.ne' h2logq_pos.ne',
      Real.le_logb_iff_rpow_le (by norm_num) (mul_pos hq_pos h2logq_pos),
      Real.rpow_natCast] at hreal
    have hnat_le : 2 ^ d ≤ 2 * d * q := by
      have hr : ((2 ^ d : ℕ) : ℝ) < ((2 * d * q : ℕ) : ℝ) := by
        push_cast
        have : (q : ℝ) * (2 * Real.logb 2 (q : ℝ)) < 2 * (d : ℝ) * (q : ℝ) := by nlinarith
        linarith
      have hnat_lt : 2 ^ d < 2 * d * q := by exact_mod_cast hr
      omega
    have hqeq : q = 2 ^ d - 1 := (inverse_artin_spectral_gap_nat hq hq73).mp hnat_le
    exact ⟨d, prime_of_mersenne_prime (hqeq ▸ hq), hqeq⟩
  · rintro ⟨p, hp, hqeq⟩
    -- Show d = p
    have hd_eq_p : d = p := by
      have hpow_p : (2 : ZMod q) ^ p = 1 := by
        have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by decide)
        have hz : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := by rw [← hqeq]; exact ZMod.natCast_self q
        rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hz
        exact hz
      have hd_dvd_p : d ∣ p := orderOf_dvd_of_pow_eq_one hpow_p
      have hd_ne1 : d ≠ 1 := by
        intro h1
        have h21 : (2 : ZMod q) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod q)
        rw [h1, pow_one] at h21
        exact one_ne_zero (by linear_combination h21 : (1 : ZMod q) = 0)
      exact (Nat.dvd_prime hp).mp hd_dvd_p |>.resolve_left hd_ne1
    rw [← Real.logb_mul hq_pos.ne' h2logq_pos.ne',
      Real.le_logb_iff_rpow_le (by norm_num) (mul_pos hq_pos h2logq_pos),
      Real.rpow_natCast, hd_eq_p]
    have h2p : ((2 ^ p : ℕ) : ℝ) = (q : ℝ) + 1 := by
      have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by decide)
      have : 2 ^ p = q + 1 := by omega
      exact_mod_cast this
    rw [show (2 : ℝ) ^ p = ((2 ^ p : ℕ) : ℝ) by norm_num, h2p]
    have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    have h12 : (12 : ℝ) * (q : ℝ) < (q : ℝ) * (2 * Real.logb 2 (q : ℝ)) := by nlinarith
    linarith

/-- Both boundary exceptions `q = 5` and `q = 73` genuinely satisfy the integer spectral gap
`2 ^ orderOf (2 : ZMod q) ≤ 2 * orderOf (2 : ZMod q) * q` while not being Mersenne primes. -/
theorem inverse_artin_exceptions_5_and_73 :
    (orderOf (2 : ZMod 5) = 4 ∧ 2 ^ 4 ≤ 2 * 4 * 5 ∧ 5 ≠ 2 ^ 4 - 1) ∧
    (orderOf (2 : ZMod 73) = 9 ∧ 2 ^ 9 ≤ 2 * 9 * 73 ∧ 73 ≠ 2 ^ 9 - 1) := by
  have hord5 : orderOf (2 : ZMod 5) = 4 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide : (2 : ZMod 5) ^ 4 = 1) fun p hp hdvd ↦ ?_
    have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    interval_cases p
    · exfalso; exact (by decide : ¬ Nat.Prime 0) hp
    · exfalso; exact (by decide : ¬ Nat.Prime 1) hp
    · decide
    · exfalso; exact (by decide : ¬ (3 ∣ 4)) hdvd
    · exfalso; exact (by decide : ¬ Nat.Prime 4) hp
  have hord73 : orderOf (2 : ZMod 73) = 9 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide : (2 : ZMod 73) ^ 9 = 1) fun p hp hdvd ↦ ?_
    have hle : p ≤ 9 := Nat.le_of_dvd (by decide) hdvd
    interval_cases p
    · exfalso; exact (by decide : ¬ Nat.Prime 0) hp
    · exfalso; exact (by decide : ¬ Nat.Prime 1) hp
    · exfalso; exact (by decide : ¬ (2 ∣ 9)) hdvd
    · decide
    · exfalso; exact (by decide : ¬ Nat.Prime 4) hp
    · exfalso; exact (by decide : ¬ (5 ∣ 9)) hdvd
    · exfalso; exact (by decide : ¬ Nat.Prime 6) hp
    · exfalso; exact (by decide : ¬ (7 ∣ 9)) hdvd
    · exfalso; exact (by decide : ¬ Nat.Prime 8) hp
    · exfalso; exact (by decide : ¬ Nat.Prime 9) hp
  exact ⟨⟨hord5, by decide, by decide⟩, ⟨hord73, by decide, by decide⟩⟩

end MersennePrimes.TwoSamplesBridge
