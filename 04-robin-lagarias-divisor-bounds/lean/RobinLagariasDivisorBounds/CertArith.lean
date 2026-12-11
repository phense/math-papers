module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import PaperLib.NumberTheory.ArithmeticFunction.RamanujanCAStructure
public import RobinLagariasDivisorBounds.ExplicitPsi1Mertens

import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt

/-!
# Pure-`Nat` Arithmetic, Range Driver, Primality, and Elementary Bounds for Certificates

Shared computational building blocks used by the verified finite certificates in
`CertRegime01`, `CertRegime2`, and `CertLagarias`:

1. $10^{12}$-scaled pure-`Nat` logarithm bounds (`logRatLb1T`, `logRatUb1T`, `logFracLb1T`,
   `logFracUb1T`, `logNatLb1T`, `logNatUb1T`) proved via `Nat.log 2` normalization and
   Mathlib's `Real.sum_range_le_log_div` / `Real.log_div_le_sum_range_add`.
2. Logarithmic-depth divide-and-conquer range evaluator (`runRange`, `runRange_sound`).
3. Fast primality checker `isPrimeFast` verified up to `100,200` via `prim317` and trial
   division up to `19`, plus prime lists `primes317`, `primes460` and CA exponent-comparison
   certificate checker `caCrit_lt_of_natCert`.
4. Integer ceiling square/cube roots (`ceilSqrt`, `ceilCbrt`), lower bound `expLb1T` for
   `Real.exp`, and $O(\sqrt{n})$ divisor-sum evaluator `sigma1Fast`.
-/

open Finset Real
open scoped ArithmeticFunction

public section

namespace MathPapers.RobinLagariasDivisorBounds

/-! ### 1. Verified $10^{12}$-Scaled Pure-`Nat` Logarithm Bounds -/

@[expose] def scale1T : ℕ := 1000000000000
@[expose] def log2Lb1T : ℕ := 693147180559
@[expose] def log2Ub1T : ℕ := 693147180560
@[expose] def gammaLb1T : ℕ := 577215000000

theorem scale1T_pos : 0 < scale1T := by decide

@[expose] def ceilDivNat (a b : ℕ) : ℕ :=
  (a + b - 1) / b

@[expose] def logRatLbLoop (a b a2 b2 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | k + 1, j, aPow, bPow, acc =>
    let term := (2 * scale1T * aPow) / ((2 * j + 1) * bPow)
    logRatLbLoop a b a2 b2 k (j + 1) (aPow * a2) (bPow * b2) (acc + term)

@[expose] def logRatLb1T (num den K : ℕ) : ℕ :=
  let a := num - den
  let b := num + den
  logRatLbLoop a b (a * a) (b * b) K 0 a b 0

@[expose] def logRatUbLoop (a b a2 b2 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, aPow, _, bPrev, acc =>
    let rem := ceilDivNat (2 * scale1T * aPow) (bPrev * (b2 - a2))
    acc + rem
  | k + 1, j, aPow, bPow, _, acc =>
    let term := ceilDivNat (2 * scale1T * aPow) ((2 * j + 1) * bPow)
    logRatUbLoop a b a2 b2 k (j + 1) (aPow * a2) (bPow * b2) bPow (acc + term)

@[expose] def logRatUb1T (num den K : ℕ) : ℕ :=
  let a := num - den
  let b := num + den
  logRatUbLoop a b (a * a) (b * b) K 0 a b 1 0

@[expose] def logFracLb1T (num den K : ℕ) : ℕ :=
  let b := Nat.log 2 (num / den)
  b * log2Lb1T + logRatLb1T num (den * 2 ^ b) K

@[expose] def logFracUb1T (num den K : ℕ) : ℕ :=
  let b := Nat.log 2 (num / den)
  b * log2Ub1T + logRatUb1T num (den * 2 ^ b) K

@[expose] def logNatLb1T (n K : ℕ) : ℕ := logFracLb1T n 1 K
@[expose] def logNatUb1T (n K : ℕ) : ℕ := logFracUb1T n 1 K

theorem nat_div_cast_le (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hb_r]
  exact_mod_cast Nat.div_mul_le_self a b

theorem nat_le_ceilDiv_cast (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((ceilDivNat a b : ℕ) : ℝ) := by
  have hb_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hb_r]
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  have hnat : a ≤ ((a + b - 1) / b) * b := by
    rw [mul_comm]
    omega
  exact_mod_cast hnat

private lemma logRatLbLoop_le (a b : ℕ) (_ : a < b) (hb : 0 < b) :
    ∀ k j aPow bPow acc : ℕ,
      aPow = a ^ (2 * j + 1) → bPow = b ^ (2 * j + 1) →
      (logRatLbLoop a b (a * a) (b * b) k j aPow bPow acc : ℝ) ≤
        (acc : ℝ) + 2 * (scale1T : ℝ) *
          ∑ i ∈ Finset.Ico j (j + k), ((a : ℝ) / (b : ℝ)) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by
  intro k
  induction k with
  | zero =>
    intro j aPow bPow acc _ _
    simp [logRatLbLoop]
  | succ k ih =>
    intro j aPow bPow acc ha_eq hb_eq
    dsimp [logRatLbLoop]
    have hden_pos : 0 < (2 * j + 1) * bPow := by
      have : 0 < bPow := by rw [hb_eq]; exact pow_pos hb _
      positivity
    have ha_next : aPow * (a * a) = a ^ (2 * (j + 1) + 1) := by
      rw [ha_eq]; ring
    have hb_next : bPow * (b * b) = b ^ (2 * (j + 1) + 1) := by
      rw [hb_eq]; ring
    have ih' := ih (j + 1) (aPow * (a * a)) (bPow * (b * b))
      (acc + (2 * scale1T * aPow) / ((2 * j + 1) * bPow)) ha_next hb_next
    have hterm : (((2 * scale1T * aPow) / ((2 * j + 1) * bPow) : ℕ) : ℝ) ≤
        2 * (scale1T : ℝ) * (((a : ℝ) / (b : ℝ)) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) := by
      have hd := nat_div_cast_le (2 * scale1T * aPow) ((2 * j + 1) * bPow) hden_pos
      refine hd.trans_eq ?_
      rw [ha_eq, hb_eq]
      push_cast
      have hb_r : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
      have hj_r : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
      rw [div_pow]
      field_simp [hb_r, hj_r]
    have hico : Finset.Ico j (j + (k + 1)) = insert j (Finset.Ico (j + 1) (j + 1 + k)) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : j ∉ Finset.Ico (j + 1) (j + 1 + k) := by simp
    have hsum : ∑ i ∈ Finset.Ico j (j + (k + 1)),
          ((a : ℝ) / (b : ℝ)) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) =
        ((a : ℝ) / (b : ℝ)) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) +
          ∑ i ∈ Finset.Ico (j + 1) (j + 1 + k),
            ((a : ℝ) / (b : ℝ)) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by
      rw [hico, Finset.sum_insert hnot]
    have hadd_nat : (acc + (2 * scale1T * aPow) / ((2 * j + 1) * bPow) : ℕ) =
        (acc : ℝ) + (((2 * scale1T * aPow) / ((2 * j + 1) * bPow) : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hsum]
    linarith [ih', hadd_nat, hterm]

theorem logRatLb1T_le {num den K : ℕ} (hden : 0 < den) (h1 : den ≤ num) (h2 : num < 2 * den) :
    ((logRatLb1T num den K : ℕ) : ℝ) / (scale1T : ℝ) ≤ Real.log ((num : ℝ) / (den : ℝ)) := by
  have hs_pos : (0 : ℝ) < (scale1T : ℝ) := by norm_num [scale1T]
  rw [div_le_iff₀ hs_pos, mul_comm]
  set a := num - den
  set b := num + den
  have ha_lt_b : a < b := by omega
  have hb_pos : 0 < b := by omega
  have hloop := logRatLbLoop_le a b ha_lt_b hb_pos K 0 a b 0 (by simp) (by simp)
  simp only [Nat.cast_zero, zero_add, Nat.Ico_zero_eq_range] at hloop
  set x : ℝ := (a : ℝ) / (b : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    rw [div_lt_one (Nat.cast_pos.mpr hb_pos)]
    exact_mod_cast ha_lt_b
  have hser := Real.sum_range_le_log_div hx0 hx1 K
  have hdiv : (1 + x) / (1 - x) = (num : ℝ) / (den : ℝ) := by
    dsimp [x, a, b]
    have hden_r : (den : ℝ) ≠ 0 := (Nat.cast_pos.mpr hden).ne'
    have hb_r : (num : ℝ) + (den : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub h1, Nat.cast_add]
    field_simp [hb_r, hden_r]
    ring
  rw [hdiv] at hser
  have h2sum : 2 * ∑ i ∈ Finset.range K, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1) ≤
      Real.log ((num : ℝ) / (den : ℝ)) := by linarith
  unfold logRatLb1T
  dsimp [a, b] at hloop ⊢
  calc ((logRatLbLoop (num - den) (num + den) ((num - den) * (num - den))
          ((num + den) * (num + den)) K 0 (num - den) (num + den) 0 : ℕ) : ℝ)
      ≤ 2 * (scale1T : ℝ) * ∑ i ∈ Finset.range K, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := hloop
    _ = (scale1T : ℝ) * (2 * ∑ i ∈ Finset.range K, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) := by ring
    _ ≤ (scale1T : ℝ) * Real.log ((num : ℝ) / (den : ℝ)) :=
        mul_le_mul_of_nonneg_left h2sum hs_pos.le

private lemma logRatUbLoop_ge (a b : ℕ) (ha : a < b) (hb : 0 < b) :
    ∀ k j aPow bPow bPrev acc : ℕ, 1 ≤ k + j →
      aPow = a ^ (2 * j + 1) → bPow = b ^ (2 * j + 1) →
      (j = 0 ∨ bPrev * (b * b) = bPow) →
      (acc : ℝ) + 2 * (scale1T : ℝ) *
          ((∑ i ∈ Finset.Ico j (j + k), ((a : ℝ) / (b : ℝ)) ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) +
            ((a : ℝ) / (b : ℝ)) ^ (2 * (j + k) + 1) / (1 - ((a : ℝ) / (b : ℝ)) ^ 2)) ≤
        (logRatUbLoop a b (a * a) (b * b) k j aPow bPow bPrev acc : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro j aPow bPow bPrev acc hj1 ha_eq hb_eq hbprev
    dsimp [logRatUbLoop]
    have hj_pos : 1 ≤ j := by omega
    have hbprev_eq : bPrev * (b * b) = bPow := hbprev.resolve_left (by omega)
    have hb2_pos : 0 < b * b - a * a := Nat.sub_pos_of_lt (Nat.mul_self_lt_mul_self ha)
    have hbprev_pos : 0 < bPrev := by
      by_contra h0
      have hz : bPrev = 0 := by omega
      rw [hz, zero_mul] at hbprev_eq
      have : 0 < b ^ (2 * j + 1) := pow_pos hb _
      omega
    have hrem_pos : 0 < bPrev * (b * b - a * a) := mul_pos hbprev_pos hb2_pos
    have hrem_le := nat_le_ceilDiv_cast (2 * scale1T * aPow) (bPrev * (b * b - a * a)) hrem_pos
    have hrem_eq : 2 * (scale1T : ℝ) *
        (((a : ℝ) / (b : ℝ)) ^ (2 * (j + 0) + 1) / (1 - ((a : ℝ) / (b : ℝ)) ^ 2)) =
        (2 * (scale1T : ℝ) * (aPow : ℝ)) / ((bPrev : ℝ) * ((b * b - a * a : ℕ) : ℝ)) := by
      have ha2_lt_b2 : a * a < b * b := Nat.mul_self_lt_mul_self ha
      rw [Nat.cast_sub ha2_lt_b2.le, ha_eq]
      have hb_r : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
      have hbprev_r : (bPrev : ℝ) * ((b : ℝ) * b) = (b : ℝ) ^ (2 * j + 1) := by
        exact_mod_cast hbprev_eq.trans hb_eq
      have hsub_ne : (b : ℝ) ^ 2 - (a : ℝ) ^ 2 ≠ 0 := by
        have : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr ha
        have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
        nlinarith
      have h1_sub : 1 - (a : ℝ) ^ 2 / (b : ℝ) ^ 2 = ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) / (b : ℝ) ^ 2 := by
        field_simp [hb_r]
      rw [add_zero, div_pow, div_pow]
      push_cast
      rw [h1_sub]
      have hbprev_ne : (bPrev : ℝ) ≠ 0 := (Nat.cast_pos.mpr hbprev_pos).ne'
      field_simp [hb_r, hbprev_ne, hsub_ne]
      rw [← hbprev_r]
      ring
    have hterm_full : 2 * (scale1T : ℝ) *
        (((a : ℝ) / (b : ℝ)) ^ (2 * (j + 0) + 1) / (1 - ((a : ℝ) / (b : ℝ)) ^ 2)) ≤
        ((ceilDivNat (2 * scale1T * aPow) (bPrev * (b * b - a * a)) : ℕ) : ℝ) := by
      refine hrem_eq.le.trans ?_
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hrem_le
    simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty, zero_add] at hterm_full ⊢
    push_cast
    linarith [hterm_full]
  | succ k ih =>
    intro j aPow bPow bPrev acc _ ha_eq hb_eq _
    dsimp [logRatUbLoop]
    have ha_next : aPow * (a * a) = a ^ (2 * (j + 1) + 1) := by rw [ha_eq]; ring
    have hb_next : bPow * (b * b) = b ^ (2 * (j + 1) + 1) := by rw [hb_eq]; ring
    have ih' := ih (j + 1) (aPow * (a * a)) (bPow * (b * b)) bPow
      (acc + ceilDivNat (2 * scale1T * aPow) ((2 * j + 1) * bPow)) (by omega)
      ha_next hb_next (Or.inr rfl)
    have hden_pos : 0 < (2 * j + 1) * bPow := by
      have : 0 < bPow := by rw [hb_eq]; exact pow_pos hb _
      positivity
    have hterm_le := nat_le_ceilDiv_cast (2 * scale1T * aPow) ((2 * j + 1) * bPow) hden_pos
    have hterm_eq : 2 * (scale1T : ℝ) * (((a : ℝ) / (b : ℝ)) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) =
        ((2 * scale1T * aPow : ℕ) : ℝ) / (((2 * j + 1) * bPow : ℕ) : ℝ) := by
      rw [ha_eq, hb_eq]
      push_cast
      have hb_r : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
      have hj_r : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
      rw [div_pow]
      field_simp [hb_r, hj_r]
    have hterm_bound : 2 * (scale1T : ℝ) * (((a : ℝ) / (b : ℝ)) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) ≤
        ((ceilDivNat (2 * scale1T * aPow) ((2 * j + 1) * bPow) : ℕ) : ℝ) :=
      hterm_eq.le.trans hterm_le
    have hico : Finset.Ico j (j + (k + 1)) = insert j (Finset.Ico (j + 1) (j + 1 + k)) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : j ∉ Finset.Ico (j + 1) (j + 1 + k) := by simp
    have hsum : ∑ i ∈ Finset.Ico j (j + (k + 1)),
          ((a : ℝ) / (b : ℝ)) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) =
        ((a : ℝ) / (b : ℝ)) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) +
          ∑ i ∈ Finset.Ico (j + 1) (j + 1 + k),
            ((a : ℝ) / (b : ℝ)) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by
      rw [hico, Finset.sum_insert hnot]
    have hadd_nat : ((acc + ceilDivNat (2 * scale1T * aPow) ((2 * j + 1) * bPow) : ℕ) : ℝ) =
        (acc : ℝ) + ((ceilDivNat (2 * scale1T * aPow) ((2 * j + 1) * bPow) : ℕ) : ℝ) := by
      push_cast; rfl
    have hj_idx : j + (k + 1) = j + 1 + k := by omega
    rw [hsum, hj_idx]
    linarith [ih', hterm_bound, hadd_nat]

theorem le_logRatUb1T {num den K : ℕ} (hden : 0 < den) (h1 : den ≤ num)
    (h2 : num < 2 * den) (hK : 1 ≤ K) :
    Real.log ((num : ℝ) / (den : ℝ)) ≤ ((logRatUb1T num den K : ℕ) : ℝ) / (scale1T : ℝ) := by
  have hs_pos : (0 : ℝ) < (scale1T : ℝ) := by norm_num [scale1T]
  rw [le_div_iff₀ hs_pos, mul_comm]
  set a := num - den
  set b := num + den
  have ha_lt_b : a < b := by omega
  have hb_pos : 0 < b := by omega
  have hloop := logRatUbLoop_ge a b ha_lt_b hb_pos K 0 a b 1 0 (by omega) (by simp) (by simp) (Or.inl rfl)
  simp only [Nat.cast_zero, zero_add, Nat.Ico_zero_eq_range] at hloop
  set x : ℝ := (a : ℝ) / (b : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    rw [div_lt_one (Nat.cast_pos.mpr hb_pos)]
    exact_mod_cast ha_lt_b
  have hser := Real.log_div_le_sum_range_add hx0 hx1 K
  have hdiv : (1 + x) / (1 - x) = (num : ℝ) / (den : ℝ) := by
    dsimp [x, a, b]
    have hden_r : (den : ℝ) ≠ 0 := (Nat.cast_pos.mpr hden).ne'
    have hb_r : (num : ℝ) + (den : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub h1, Nat.cast_add]
    field_simp [hb_r, hden_r]
    ring
  rw [hdiv] at hser
  have h2sum : Real.log ((num : ℝ) / (den : ℝ)) ≤
      2 * ((∑ i ∈ Finset.range K, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) +
        x ^ (2 * K + 1) / (1 - x ^ 2)) := by linarith
  unfold logRatUb1T
  dsimp [a, b] at hloop ⊢
  calc (scale1T : ℝ) * Real.log ((num : ℝ) / (den : ℝ))
      ≤ (scale1T : ℝ) * (2 * ((∑ i ∈ Finset.range K, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) +
          x ^ (2 * K + 1) / (1 - x ^ 2))) :=
        mul_le_mul_of_nonneg_left h2sum hs_pos.le
    _ = 2 * (scale1T : ℝ) * ((∑ i ∈ Finset.range K, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) +
          x ^ (2 * K + 1) / (1 - x ^ 2)) := by ring
    _ ≤ _ := hloop

theorem logFracLb1T_le {num den K : ℕ} (hden : 0 < den) (hle : den ≤ num) :
    ((logFracLb1T num den K : ℕ) : ℝ) / (scale1T : ℝ) ≤ Real.log ((num : ℝ) / (den : ℝ)) := by
  set b := Nat.log 2 (num / den)
  set d := den * 2 ^ b
  have hd_pos : 0 < d := mul_pos hden (pow_pos (by norm_num) b)
  have hq_pos : 0 < num / den := Nat.div_pos hle hden
  have h2b_le : 2 ^ b ≤ num / den := Nat.pow_log_le_self 2 hq_pos.ne'
  have hlt_2b : num / den < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) (num / den)
  have hd_le : d ≤ num := by
    have h1 := Nat.mul_le_mul_left den h2b_le
    exact h1.trans (Nat.mul_div_le num den)
  have hlt_2d : num < 2 * d := by
    have h1 : num < den * (num / den + 1) := by
      have := Nat.lt_mul_div_succ num hden
      linarith
    have h2 : num / den + 1 ≤ 2 ^ (b + 1) := hlt_2b
    have h3 : den * (num / den + 1) ≤ den * 2 ^ (b + 1) := Nat.mul_le_mul_left den h2
    have h4 : den * 2 ^ (b + 1) = 2 * d := by dsimp [d]; rw [pow_succ]; ring
    omega
  have hrat := logRatLb1T_le hd_pos hd_le hlt_2d (K := K)
  have hnum_pos : (0 : ℝ) < (num : ℝ) := by exact_mod_cast (hden.trans_le hle)
  have hden_r : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hsplit : Real.log ((num : ℝ) / (den : ℝ)) =
      (b : ℝ) * Real.log 2 + Real.log ((num : ℝ) / (d : ℝ)) := by
    have heq : (num : ℝ) / (den : ℝ) = (2 : ℝ) ^ b * ((num : ℝ) / (d : ℝ)) := by
      dsimp [d]; push_cast
      have : (2 : ℝ) ^ b ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hden_r.ne', this]
    rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hscale : ((logFracLb1T num den K : ℕ) : ℝ) / (scale1T : ℝ) =
      (b : ℝ) * ((log2Lb1T : ℝ) / (scale1T : ℝ)) +
        ((logRatLb1T num d K : ℕ) : ℝ) / (scale1T : ℝ) := by
    unfold logFracLb1T
    push_cast
    ring
  have h2_scale : ((log2Lb1T : ℝ) / (scale1T : ℝ)) ≤ Real.log 2 := by
    convert log_two_gt_1T using 1
    norm_num [log2Lb1T, scale1T]
  rw [hscale, hsplit]
  nlinarith [show (0 : ℝ) ≤ (b : ℝ) by positivity]

theorem le_logFracUb1T {num den K : ℕ} (hden : 0 < den) (hle : den ≤ num) (hK : 1 ≤ K) :
    Real.log ((num : ℝ) / (den : ℝ)) ≤ ((logFracUb1T num den K : ℕ) : ℝ) / (scale1T : ℝ) := by
  set b := Nat.log 2 (num / den)
  set d := den * 2 ^ b
  have hd_pos : 0 < d := mul_pos hden (pow_pos (by norm_num) b)
  have hq_pos : 0 < num / den := Nat.div_pos hle hden
  have h2b_le : 2 ^ b ≤ num / den := Nat.pow_log_le_self 2 hq_pos.ne'
  have hlt_2b : num / den < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) (num / den)
  have hd_le : d ≤ num := (Nat.mul_le_mul_left den h2b_le).trans (Nat.mul_div_le num den)
  have hlt_2d : num < 2 * d := by
    have h1 : num < den * (num / den + 1) := by have := Nat.lt_mul_div_succ num hden; linarith
    have h3 : den * (num / den + 1) ≤ den * 2 ^ (b + 1) := Nat.mul_le_mul_left den hlt_2b
    have h4 : den * 2 ^ (b + 1) = 2 * d := by dsimp [d]; rw [pow_succ]; ring
    omega
  have hrat := le_logRatUb1T hd_pos hd_le hlt_2d hK
  have hnum_pos : (0 : ℝ) < (num : ℝ) := by exact_mod_cast (hden.trans_le hle)
  have hden_r : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hsplit : Real.log ((num : ℝ) / (den : ℝ)) =
      (b : ℝ) * Real.log 2 + Real.log ((num : ℝ) / (d : ℝ)) := by
    have heq : (num : ℝ) / (den : ℝ) = (2 : ℝ) ^ b * ((num : ℝ) / (d : ℝ)) := by
      dsimp [d]; push_cast
      have : (2 : ℝ) ^ b ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hden_r.ne', this]
    rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hscale : ((logFracUb1T num den K : ℕ) : ℝ) / (scale1T : ℝ) =
      (b : ℝ) * ((log2Ub1T : ℝ) / (scale1T : ℝ)) +
        ((logRatUb1T num d K : ℕ) : ℝ) / (scale1T : ℝ) := by
    unfold logFracUb1T
    push_cast
    ring
  have h2_scale : Real.log 2 ≤ ((log2Ub1T : ℝ) / (scale1T : ℝ)) := by
    convert log_two_lt_1T using 1
    norm_num [log2Ub1T, scale1T]
  rw [hscale, hsplit]
  nlinarith [show (0 : ℝ) ≤ (b : ℝ) by positivity]

theorem logNatLb1T_le {n K : ℕ} (hn : 1 ≤ n) :
    ((logNatLb1T n K : ℕ) : ℝ) / (scale1T : ℝ) ≤ Real.log (n : ℝ) :=
  (logFracLb1T_le (num := n) (den := 1) (K := K) Nat.one_pos hn).trans_eq (by simp)

theorem le_logNatUb1T {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) :
    Real.log (n : ℝ) ≤ ((logNatUb1T n K : ℕ) : ℝ) / (scale1T : ℝ) :=
  (le_logFracUb1T (num := n) (den := 1) (K := K) Nat.one_pos hn hK).trans_eq' (by simp)

theorem logNatLb1T_ge_2T {n : ℕ} (hn : 100 ≤ n) : 2 * scale1T ≤ logNatLb1T n 5 := by
  have hlog2 : 6 ≤ Nat.log 2 n := by
    have h1 : 6 ≤ Nat.log 2 64 := by decide
    exact h1.trans (Nat.log_mono_right (by omega))
  unfold logNatLb1T logFracLb1T
  simp only [Nat.div_one]
  have hmul : 6 * log2Lb1T ≤ Nat.log 2 n * log2Lb1T := Nat.mul_le_mul_right _ hlog2
  have hnum : 2 * scale1T ≤ 6 * log2Lb1T := by decide
  omega

theorem nextPrime_mono {a b : ℕ} (hab : a ≤ b) :
    Nat.nextPrime a ≤ Nat.nextPrime b :=
  Nat.nextPrime_le_of_prime_gt (Nat.nextPrime_prime b) (lt_of_le_of_lt hab (Nat.lt_nextPrime b))

/-! ### 2. Binary-Tree Range Driver `runRange`, Fast Primality, and Small-Prime Helpers -/

@[expose] def runRange {α : Type} (f : ℕ → α → Option α) (hi : ℕ) : ℕ → ℕ → α → Option α
  | 0, n, st => if n ≤ hi then f n st else some st
  | d + 1, n, st =>
    if hi < n then some st
    else
      match runRange f hi d n st with
      | some st' => runRange f hi d (n + 2 ^ d) st'
      | none => none

private lemma runRange_gt {α : Type} {f : ℕ → α → Option α} {hi d n : ℕ} {st : α}
    (hn : hi < n) : runRange f hi d n st = some st := by
  cases d <;> simp [runRange, hn, Nat.not_le.mpr hn]

theorem runRange_sound {α : Type} {f : ℕ → α → Option α} {lo₀ hi : ℕ}
    (Inv : ℕ → α → Prop)
    (hf : ∀ n st out, lo₀ ≤ n → n ≤ hi → Inv n st → f n st = some out → Inv (n + 1) out) :
    ∀ d n st out, lo₀ ≤ n → n ≤ hi + 1 → Inv n st → runRange f hi d n st = some out →
      Inv (min (hi + 1) (n + 2 ^ d)) out := by
  intro d
  induction d with
  | zero =>
    intro n st out hlo hn_le hinv hres
    dsimp [runRange] at hres
    by_cases hnhi : n ≤ hi
    · rw [ite_eq_left hnhi] at hres
      have hm : min (hi + 1) (n + 2 ^ 0) = n + 1 := by simp; omega
      rw [hm]
      exact hf n st out hlo hnhi hinv hres
    · rw [ite_eq_right hnhi, Option.some.injEq] at hres
      subst hres
      have hm : min (hi + 1) (n + 2 ^ 0) = n := by simp; omega
      rw [hm]
      exact hinv
  | succ d ih =>
    intro n st out hlo hn_le hinv hres
    dsimp [runRange] at hres
    by_cases hgt : hi < n
    · rw [ite_eq_left hgt, Option.some.injEq] at hres
      subst hres
      have hpow_ge1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by norm_num)
      have hm : min (hi + 1) (n + 2 ^ (d + 1)) = n := by
        have h1 : hi + 1 = n := by omega
        rw [h1]
        exact min_eq_left (by omega)
      rw [hm]
      exact hinv
    · rw [ite_eq_right hgt] at hres
      cases h1 : runRange f hi d n st with
      | none => rw [h1] at hres; simp at hres
      | some st' =>
        rw [h1] at hres; dsimp only at hres
        have ih1 := ih n st st' hlo hn_le hinv h1
        have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num)
        by_cases hgt2 : hi < n + 2 ^ d
        · rw [runRange_gt hgt2, Option.some.injEq] at hres
          subst hres
          have hm1 : min (hi + 1) (n + 2 ^ d) = hi + 1 := min_eq_left (by omega)
          have hm2 : min (hi + 1) (n + 2 ^ (d + 1)) = hi + 1 := by
            refine min_eq_left ?_
            have hpow_le : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          rw [hm2]
          rwa [hm1] at ih1
        · have ih2 := ih (n + 2 ^ d) st' out (le_trans hlo (by omega)) (by omega)
            (by
              have hm1 : min (hi + 1) (n + 2 ^ d) = n + 2 ^ d := min_eq_right (by omega)
              rwa [hm1] at ih1) hres
          have hm2 : min (hi + 1) (n + 2 ^ (d + 1)) = min (hi + 1) (n + 2 ^ d + 2 ^ d) := by
            rw [Nat.pow_succ]; ring_nf
          rwa [hm2]

@[expose] def primes317 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
   181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277,
   281, 283, 293, 307, 311, 313, 317]

@[expose] def prim317 : ℕ :=
  19361386640700823163471425054312320082662897612571563761906962414215012369856637179096947335243680669607531475629148240284399976570

private theorem prim317_eq : prim317 = primes317.foldl (· * ·) 1 := by decide +kernel

@[expose] def primes460 : List ℕ :=
  primes317 ++
    [331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431,
     433, 439, 443, 449, 457]

@[expose] def isPrimeFast (n : ℕ) : Bool :=
  if n ≤ 317 then primes317.elem n
  else (1 < n) && (n % 2 != 0) && (n % 3 != 0) && (n % 5 != 0) && (n % 7 != 0) &&
    (n % 11 != 0) && (n % 13 != 0) && (n % 17 != 0) && (n % 19 != 0) &&
    (Nat.gcd n prim317 == 1)

theorem primes317_prime_le : ∀ p ∈ primes317, p.Prime ∧ p ≤ 317 := by decide +kernel
theorem primes317_complete : ∀ m ∈ List.range 318, Nat.Prime m → m ∈ primes317 := by decide +kernel

private lemma dvd_prim317_of_mem {p : ℕ} (hp : p ∈ primes317) : p ∣ prim317 := by
  rw [prim317_eq]
  have hgen : ∀ (l : List ℕ) (acc : ℕ), p ∈ l → p ∣ l.foldl (· * ·) acc := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons a t ih =>
      intro acc hmem
      simp only [List.foldl_cons, List.mem_cons] at hmem ⊢
      rcases hmem with rfl | ht
      · have hdvd_fold : ∀ (m : List ℕ) (x : ℕ), x ∣ m.foldl (· * ·) x := by
          intro m
          induction m with
          | nil => intro x; simp
          | cons b s ihb =>
            intro x
            exact dvd_trans (dvd_mul_right x b) (ihb (x * b))
        exact dvd_trans (dvd_mul_left p acc) (hdvd_fold t (acc * p))
      · exact ih (acc * a) ht
  exact hgen primes317 1 hp

theorem isPrimeFast_iff {n : ℕ} (hn : n ≤ 100200) :
    isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  by_cases h317 : n ≤ 317
  · simp only [h317, ite_true, List.elem_eq_mem, decide_eq_true_eq]
    exact ⟨fun h ↦ (primes317_prime_le n h).1,
      fun h ↦ primes317_complete n (List.mem_range.mpr (by omega)) h⟩
  · simp only [h317, ite_false, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
      beq_iff_eq]
    have hgt317 : 317 < n := by omega
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hgcd⟩
      by_contra hnp
      set p := n.minFac
      have hp_pr : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp_sq : p * p ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
      have hp317 : p ≤ 317 := by
        by_contra hgt
        have : 318 ≤ p := by omega
        have : 318 * 318 ≤ p * p := Nat.mul_le_mul this this
        omega
      have hp_mem : p ∈ primes317 := primes317_complete p (List.mem_range.mpr (by omega)) hp_pr
      have hp_prim : p ∣ prim317 := dvd_prim317_of_mem hp_mem
      have : p ∣ Nat.gcd n prim317 := Nat.dvd_gcd hp_dvd hp_prim
      rw [hgcd] at this
      exact hp_pr.not_dvd_one this
    · intro hnp
      have hn1 : 1 < n := hnp.one_lt
      have hle_fold : ∀ (l : List ℕ), (∀ p ∈ l, p.Prime ∧ p ≤ 317) →
          ∀ acc : ℕ, (∀ r : ℕ, r.Prime → r ∣ acc → r ≤ 317) →
          ∀ r : ℕ, r.Prime → r ∣ l.foldl (· * ·) acc → r ≤ 317 := by
        intro l
        induction l with
        | nil => intro _ acc hacc r hr hrd; exact hacc r hr hrd
        | cons a t ih =>
          intro hl acc hacc r hr hrd
          rw [List.foldl_cons] at hrd
          refine ih (fun p hp ↦ hl p (List.mem_cons_of_mem a hp)) (acc * a) ?_ r hr hrd
          intro s hs hsd
          rcases hs.dvd_mul.mp hsd with hs_acc | hs_a
          · exact hacc s hs hs_acc
          · obtain ⟨ha_pr, ha_le⟩ := hl a List.mem_cons_self
            have hseq : s = a := (ha_pr.eq_one_or_self_of_dvd s hs_a).resolve_left hs.ne_one
            omega
      have hnot_dvd : ∀ q : ℕ, q.Prime → q ≤ 317 → n % q ≠ 0 := by
        intro q hq hqle hdvd
        have hqdn : q ∣ n := Nat.dvd_of_mod_eq_zero hdvd
        have hqeq : q = n := (hnp.eq_one_or_self_of_dvd q hqdn).resolve_left hq.ne_one
        omega
      have hgcd : Nat.gcd n prim317 = 1 := by
        by_contra hne1
        have hpos : 0 < Nat.gcd n prim317 := Nat.gcd_pos_of_pos_left _ hnp.pos
        set p := (Nat.gcd n prim317).minFac
        have hp_pr : p.Prime := Nat.minFac_prime (by omega)
        have hp_g : p ∣ Nat.gcd n prim317 := Nat.minFac_dvd _
        have hp_n : p ∣ n := dvd_trans hp_g (Nat.gcd_dvd_left n prim317)
        have hp_eq : p = n := (hnp.eq_one_or_self_of_dvd p hp_n).resolve_left hp_pr.ne_one
        have hp_prim : p ∣ prim317 := dvd_trans hp_g (Nat.gcd_dvd_right n prim317)
        have hpn : n ∣ primes317.foldl (· * ·) 1 := by
          rw [← prim317_eq]
          exact hp_eq ▸ hp_prim
        have h1 : ∀ r : ℕ, r.Prime → r ∣ 1 → r ≤ 317 := fun r hr hdr ↦
          False.elim (hr.not_dvd_one hdr)
        have hle := hle_fold primes317 primes317_prime_le 1 h1 n hnp hpn
        omega
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn1, hnot_dvd 2 (by decide) (by decide)⟩, hnot_dvd 3 (by decide) (by decide)⟩,
        hnot_dvd 5 (by decide) (by decide)⟩, hnot_dvd 7 (by decide) (by decide)⟩,
        hnot_dvd 11 (by decide) (by decide)⟩, hnot_dvd 13 (by decide) (by decide)⟩,
        hnot_dvd 17 (by decide) (by decide)⟩, hnot_dvd 19 (by decide) (by decide)⟩, hgcd⟩

theorem primes460_spec : ∀ p ∈ primes460, p.Prime ∧ p ≤ 460 := by decide +kernel
theorem primes460_nodup : primes460.Nodup := by decide +kernel
theorem le_460_prime_mem : ∀ m ∈ List.range 461, Nat.Prime m → m ∈ primes460 := by decide +kernel

theorem caCrit_lt_of_natCert_gen {q a q' b Kr Kl : ℕ}
    (hq : q.Prime) (hq' : q'.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b) (hKr : 1 ≤ Kr) (hKl : 1 ≤ Kl)
    (hcert : logRatUb1T (q ^ (a + 1) - 1) (q ^ (a + 1) - q) Kr * logNatUb1T q' Kl <
      logRatLb1T (q' ^ (b + 1) - 1) (q' ^ (b + 1) - q') Kr * logNatLb1T q Kl) :
    Nat.caCriticalParam q a < Nat.caCriticalParam q' b := by
  have h1 : ∀ {p k : ℕ}, p.Prime → 1 ≤ k →
      p ^ (k + 1) - p > 0 ∧
      p ^ (k + 1) - p ≤ p ^ (k + 1) - 1 ∧
      p ^ (k + 1) - 1 < 2 * (p ^ (k + 1) - p) := by
    intro p k hp hk
    have hp2 : 2 ≤ p := hp.two_le
    have hpk_ge2 : 2 ≤ p ^ k :=
      hp2.trans (by simpa using Nat.pow_le_pow_right hp.pos hk)
    have hpow : p ^ (k + 1) = p ^ k * p := pow_succ p k
    have hge_p : p < p ^ (k + 1) := by nlinarith
    have hnum_lt : p ^ (k + 1) - 1 < 2 * (p ^ (k + 1) - p) := by
      have hp_p : 2 * p ≤ p ^ (k + 1) := by nlinarith
      omega
    exact ⟨by omega, by omega, hnum_lt⟩
  obtain ⟨hq_pos, hq_le, hq_lt⟩ := h1 hq ha
  obtain ⟨hq'_pos, hq'_le, hq'_lt⟩ := h1 hq' hb
  have hub := le_logRatUb1T hq_pos hq_le hq_lt hKr
  have hlb := logRatLb1T_le hq'_pos hq'_le hq'_lt (K := Kr)
  have hlq_lb := logNatLb1T_le hq.pos (K := Kl)
  have hlq'_ub := le_logNatUb1T hq'.pos hKl
  have hs_pos : (0 : ℝ) < (scale1T : ℝ) := by norm_num [scale1T]
  have hlq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hlq'_pos : 0 < Real.log (q' : ℝ) := Real.log_pos (by exact_mod_cast hq'.one_lt)
  have hlog_q_eq : Real.log (((q : ℝ) ^ (a + 1) - 1) / ((q : ℝ) ^ (a + 1) - (q : ℝ))) =
      Real.log (((q ^ (a + 1) - 1 : ℕ) : ℝ) / ((q ^ (a + 1) - q : ℕ) : ℝ)) := by
    have h1' : 1 ≤ q ^ (a + 1) := Nat.one_le_pow _ _ hq.pos
    have h2' : q ≤ q ^ (a + 1) := Nat.le_self_pow (by omega) q
    rw [Nat.cast_sub h1', Nat.cast_sub h2']; push_cast; rfl
  have hlog_q'_eq : Real.log (((q' : ℝ) ^ (b + 1) - 1) / ((q' : ℝ) ^ (b + 1) - (q' : ℝ))) =
      Real.log (((q' ^ (b + 1) - 1 : ℕ) : ℝ) / ((q' ^ (b + 1) - q' : ℕ) : ℝ)) := by
    have h1' : 1 ≤ q' ^ (b + 1) := Nat.one_le_pow _ _ hq'.pos
    have h2' : q' ≤ q' ^ (b + 1) := Nat.le_self_pow (by omega) q'
    rw [Nat.cast_sub h1', Nat.cast_sub h2']; push_cast; rfl
  have hcert_r : ((logRatUb1T (q ^ (a + 1) - 1) (q ^ (a + 1) - q) Kr : ℕ) : ℝ) / (scale1T : ℝ) *
      (((logNatUb1T q' Kl : ℕ) : ℝ) / (scale1T : ℝ)) <
      ((logRatLb1T (q' ^ (b + 1) - 1) (q' ^ (b + 1) - q') Kr : ℕ) : ℝ) / (scale1T : ℝ) *
      (((logNatLb1T q Kl : ℕ) : ℝ) / (scale1T : ℝ)) := by
    have hlt_r : ((logRatUb1T (q ^ (a + 1) - 1) (q ^ (a + 1) - q) Kr : ℕ) : ℝ) *
        ((logNatUb1T q' Kl : ℕ) : ℝ) <
        ((logRatLb1T (q' ^ (b + 1) - 1) (q' ^ (b + 1) - q') Kr : ℕ) : ℝ) *
        ((logNatLb1T q Kl : ℕ) : ℝ) := by exact_mod_cast hcert
    rw [div_mul_div_comm, div_mul_div_comm]
    exact div_lt_div_of_pos_right hlt_r (by positivity)
  have hlb_nn : 0 ≤ ((logRatLb1T (q' ^ (b + 1) - 1) (q' ^ (b + 1) - q') Kr : ℕ) : ℝ) / (scale1T : ℝ) := by
    positivity
  have hlogq'_rat_nn : 0 ≤ Real.log (((q' ^ (b + 1) - 1 : ℕ) : ℝ) / ((q' ^ (b + 1) - q' : ℕ) : ℝ)) :=
    Real.log_nonneg ((one_le_div (by exact_mod_cast hq'_pos)).mpr (by exact_mod_cast hq'_le))
  have hmul_lt : Real.log (((q : ℝ) ^ (a + 1) - 1) / ((q : ℝ) ^ (a + 1) - (q : ℝ))) *
      Real.log (q' : ℝ) <
      Real.log (((q' : ℝ) ^ (b + 1) - 1) / ((q' : ℝ) ^ (b + 1) - (q' : ℝ))) *
      Real.log (q : ℝ) := by
    rw [hlog_q_eq, hlog_q'_eq]
    have hlhs := mul_le_mul hub hlq'_ub hlq'_pos.le (by positivity)
    have hrhs := mul_le_mul hlb hlq_lb (by positivity) hlogq'_rat_nn
    linarith
  rw [Nat.caCriticalParam_def, Nat.caCriticalParam_def, div_lt_div_iff₀ hlq_pos hlq'_pos]
  exact hmul_lt

theorem caCrit_lt_of_natCert {q a q' b : ℕ}
    (hq : q.Prime) (hq' : q'.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcert : logRatUb1T (q ^ (a + 1) - 1) (q ^ (a + 1) - q) 9 * logNatUb1T q' 8 <
      logRatLb1T (q' ^ (b + 1) - 1) (q' ^ (b + 1) - q') 9 * logNatLb1T q 8) :
    Nat.caCriticalParam q a < Nat.caCriticalParam q' b :=
  caCrit_lt_of_natCert_gen hq hq' ha hb (by norm_num) (by norm_num) hcert

/-! ### 3. Integer Ceiling Square/Cube Roots, `expLb1T`, and `sigma1Fast` -/

@[expose] def ceilSqrt (n : ℕ) : ℕ :=
  let r := Nat.sqrt n
  if r * r < n then r + 1 else r

theorem le_ceilSqrt_sq (n : ℕ) : n ≤ ceilSqrt n * ceilSqrt n := by
  unfold ceilSqrt
  dsimp only
  by_cases h : n.sqrt * n.sqrt < n
  · rw [ite_eq_left h]
    exact (Nat.lt_succ_sqrt n).le
  · rw [ite_eq_right h]
    omega

theorem sqrt_le_ceilSqrt (n : ℕ) : Real.sqrt (n : ℝ) ≤ (ceilSqrt n : ℝ) := by
  refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩
  exact_mod_cast (by simpa [sq] using le_ceilSqrt_sq n)

@[expose] def ceilCbrtBin (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | s + 1, lo, hi =>
    if hi ≤ lo + 1 then hi
    else
      let mid := (lo + hi) / 2
      if n ≤ mid * mid * mid then ceilCbrtBin n s lo mid
      else ceilCbrtBin n s mid hi

@[expose] def ceilCbrt (n : ℕ) : ℕ :=
  if n == 0 then 0 else ceilCbrtBin n 18 0 (ceilSqrt n + 1)

private lemma ceilCbrtBin_le_cube (n : ℕ) :
    ∀ s lo hi, n ≤ hi * hi * hi → n ≤ (ceilCbrtBin n s lo hi) ^ 3 := by
  intro s
  induction s with
  | zero =>
    intro lo hi h
    simpa [ceilCbrtBin, pow_three, mul_assoc] using h
  | succ s ih =>
    intro lo hi h
    unfold ceilCbrtBin
    by_cases hle : hi ≤ lo + 1
    · rw [ite_eq_left hle]
      simpa [pow_three, mul_assoc] using h
    · rw [ite_eq_right hle]
      dsimp only
      set mid := (lo + hi) / 2
      by_cases hm : n ≤ mid * mid * mid
      · rw [ite_eq_left hm]
        exact ih lo mid hm
      · rw [ite_eq_right hm]
        exact ih mid hi h

theorem rpow_one_third_le_ceilCbrt (n : ℕ) :
    (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (ceilCbrt n : ℝ) := by
  unfold ceilCbrt
  by_cases h0 : (n == 0) = true
  · have hn0 : n = 0 := beq_iff_eq.mp h0
    subst hn0
    simp [Real.zero_rpow]
  · rw [ite_eq_right h0]
    have hn_sq := le_ceilSqrt_sq n
    have hhi_cu : n ≤ (ceilSqrt n + 1) * (ceilSqrt n + 1) * (ceilSqrt n + 1) := by nlinarith
    have hcu := ceilCbrtBin_le_cube n 18 0 (ceilSqrt n + 1) hhi_cu
    have hcu_r : (n : ℝ) ≤ ((ceilCbrtBin n 18 0 (ceilSqrt n + 1) : ℕ) : ℝ) ^ (3 : ℝ) := by
      exact_mod_cast (by simpa using hcu : n ≤ ceilCbrtBin n 18 0 (ceilSqrt n + 1) ^ 3)
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg n) hcu_r (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul (Nat.cast_nonneg _), show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hpow
    exact hpow

@[expose] def expLb1T (x1T : ℕ) : ℕ :=
  let u := x1T / 16
  let t1 := u
  let t2 := (t1 * u) / (2 * scale1T)
  let t3 := (t2 * u) / (3 * scale1T)
  let t4 := (t3 * u) / (4 * scale1T)
  let t5 := (t4 * u) / (5 * scale1T)
  let t6 := (t5 * u) / (6 * scale1T)
  let s := scale1T + t1 + t2 + t3 + t4 + t5 + t6
  let z1 := (s * s) / scale1T
  let z2 := (z1 * z1) / scale1T
  let z3 := (z2 * z2) / scale1T
  (z3 * z3) / scale1T

theorem expLb1T_le (x1T : ℕ) :
    ((expLb1T x1T : ℕ) : ℝ) / (scale1T : ℝ) ≤ Real.exp ((x1T : ℝ) / (scale1T : ℝ)) := by
  have hs_pos : (0 : ℝ) < (scale1T : ℝ) := by norm_num [scale1T]
  set u := x1T / 16
  set ur : ℝ := (u : ℝ) / (scale1T : ℝ)
  have hur : 0 ≤ ur := by positivity
  set t0 := scale1T
  set t1 := u
  set t2 := (t1 * u) / (2 * scale1T)
  set t3 := (t2 * u) / (3 * scale1T)
  set t4 := (t3 * u) / (4 * scale1T)
  set t5 := (t4 * u) / (5 * scale1T)
  set t6 := (t5 * u) / (6 * scale1T)
  have ht0 : (t0 : ℝ) / (scale1T : ℝ) = ur ^ 0 / (Nat.factorial 0 : ℝ) := by
    simp [t0, hs_pos.ne']
  have ht1 : (t1 : ℝ) / (scale1T : ℝ) ≤ ur ^ 1 / (Nat.factorial 1 : ℝ) := by
    simp [t1, ur]
  have hstep : ∀ (prev new k : ℕ), 0 < k →
      (prev : ℝ) / (scale1T : ℝ) ≤ ur ^ (k - 1) / (Nat.factorial (k - 1) : ℝ) →
      new = (prev * u) / (k * scale1T) →
      (new : ℝ) / (scale1T : ℝ) ≤ ur ^ k / (Nat.factorial k : ℝ) := by
    intro prev new k hk hprev hnew
    subst hnew
    have hcast := nat_div_cast_le (prev * u) (k * scale1T) (mul_pos hk (by norm_num [scale1T]))
    have hdiv := div_le_div_of_nonneg_right hcast hs_pos.le
    have hfac : (Nat.factorial k : ℝ) = (k : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
      rcases k with _ | m
      · omega
      · simp [Nat.factorial_succ]
    have hk_eq : ur ^ k = ur ^ (k - 1) * ur := by
      rcases k with _ | m
      · omega
      · simp [pow_succ]
    have hmul : ((prev : ℝ) / (scale1T : ℝ)) * ur / (k : ℝ) ≤
        (ur ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)) * ur / (k : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hprev hur) (Nat.cast_nonneg k)
    have hleft : (((prev * u : ℕ) : ℝ) / ((k * scale1T : ℕ) : ℝ)) / (scale1T : ℝ) =
        ((prev : ℝ) / (scale1T : ℝ)) * ur / (k : ℝ) := by
      push_cast
      dsimp [ur]
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      field_simp [hs_pos.ne', hk0]
    have hright : (ur ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)) * ur / (k : ℝ) =
        ur ^ k / (Nat.factorial k : ℝ) := by
      rw [hfac, hk_eq]
      ring
    linarith [hdiv, hmul, hleft, hright]
  have ht2 := hstep t1 t2 2 (by norm_num) (by simpa using ht1) rfl
  have ht3 := hstep t2 t3 3 (by norm_num) (by simpa using ht2) rfl
  have ht4 := hstep t3 t4 4 (by norm_num) (by simpa using ht3) rfl
  have ht5 := hstep t4 t5 5 (by norm_num) (by simpa using ht4) rfl
  have ht6 := hstep t5 t6 6 (by norm_num) (by simpa using ht5) rfl
  set s := scale1T + t1 + t2 + t3 + t4 + t5 + t6
  have hs_exp : (s : ℝ) / (scale1T : ℝ) ≤ Real.exp ur := by
    have hsum := Real.sum_le_exp_of_nonneg hur 7
    have hsum7 : ∑ i ∈ Finset.range 7, ur ^ i / (Nat.factorial i : ℝ) =
        ur ^ 0 / (Nat.factorial 0 : ℝ) + ur ^ 1 / (Nat.factorial 1 : ℝ) +
        ur ^ 2 / (Nat.factorial 2 : ℝ) + ur ^ 3 / (Nat.factorial 3 : ℝ) +
        ur ^ 4 / (Nat.factorial 4 : ℝ) + ur ^ 5 / (Nat.factorial 5 : ℝ) +
        ur ^ 6 / (Nat.factorial 6 : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hsum7] at hsum
    dsimp [s]
    push_cast
    simp only [add_div]
    linarith [ht0, ht1, ht2, ht3, ht4, ht5, ht6]
  have hsq : ∀ z : ℕ, (((z * z / scale1T : ℕ) : ℝ) / (scale1T : ℝ)) ≤
      ((z : ℝ) / (scale1T : ℝ)) ^ 2 := fun z ↦ by
    have h1 := div_le_div_of_nonneg_right (nat_div_cast_le (z * z) scale1T (by norm_num [scale1T])) hs_pos.le
    refine h1.trans_eq ?_
    push_cast; ring
  set z1 := (s * s) / scale1T
  set z2 := (z1 * z1) / scale1T
  set z3 := (z2 * z2) / scale1T
  set z4 := (z3 * z3) / scale1T
  have hz1 := (hsq s).trans (pow_le_pow_left₀ (by positivity) hs_exp 2)
  have hz2 := (hsq z1).trans (pow_le_pow_left₀ (by positivity) hz1 2)
  have hz3 := (hsq z2).trans (pow_le_pow_left₀ (by positivity) hz2 2)
  have hz4 := (hsq z3).trans (pow_le_pow_left₀ (by positivity) hz3 2)
  have hexp16 : (((Real.exp ur ^ 2) ^ 2) ^ 2) ^ 2 = Real.exp (16 * ur) := by
    rw [show (((Real.exp ur ^ 2) ^ 2) ^ 2) ^ 2 = Real.exp ur ^ 16 by ring, ← Real.exp_nat_mul]
    norm_num
  have h16u : 16 * ur ≤ (x1T : ℝ) / (scale1T : ℝ) := by
    dsimp [ur, u]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_div_le x1T 16) hs_pos.le
  have heq : z4 = expLb1T x1T := rfl
  rw [← heq]
  exact hz4.trans (hexp16.le.trans (Real.exp_le_exp.mpr h16u))

@[expose] def sigma1Loop (n : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | d + 1, acc =>
    let d1 := d + 1
    let acc' :=
      if n % d1 == 0 then
        if d1 * d1 == n then acc + d1 else acc + d1 + n / d1
      else acc
    sigma1Loop n d acc'

@[expose] def sigma1Fast (n : ℕ) : ℕ :=
  if n == 0 then 0 else sigma1Loop n (Nat.sqrt n) 0

private lemma sigma1Loop_eq (n k acc : ℕ) :
    sigma1Loop n k acc = acc + ∑ d ∈ (Finset.Icc 1 k).filter (· ∣ n),
      (if d * d = n then d else d + n / d) := by
  induction k generalizing acc with
  | zero => simp [sigma1Loop]
  | succ k ih =>
    unfold sigma1Loop
    dsimp only
    have hsub : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    by_cases hmod : (n % (k + 1) == 0) = true
    · have hdvd : k + 1 ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
      rw [ite_eq_left hmod, hsub, Finset.filter_insert, ite_eq_left hdvd,
        Finset.sum_insert (fun h ↦ hnot (Finset.mem_filter.mp h).1)]
      by_cases hsq : ((k + 1) * (k + 1) == n) = true
      · have hsq' : (k + 1) * (k + 1) = n := beq_iff_eq.mp hsq
        rw [ite_eq_left hsq, ih, ite_eq_left hsq']
        omega
      · have hsq' : (k + 1) * (k + 1) ≠ n := fun h ↦ hsq (beq_iff_eq.mpr h)
        rw [ite_eq_right hsq, ih, ite_eq_right hsq']
        omega
    · have hndvd : ¬ k + 1 ∣ n := fun hd ↦ hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
      rw [ite_eq_right hmod, hsub, Finset.filter_insert, ite_eq_right hndvd, ih]

theorem sigma1Fast_eq_sigma_one {n : ℕ} (hn : 1 ≤ n) :
    sigma1Fast n = ArithmeticFunction.sigma 1 n := by
  have hn0 : n ≠ 0 := by omega
  have hn_nz : ¬ (n == 0) = true := fun h ↦ hn0 (beq_iff_eq.mp h)
  unfold sigma1Fast
  rw [ite_eq_right hn_nz, sigma1Loop_eq, zero_add, ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  set s := Nat.sqrt n
  let S₁ := n.divisors.filter (· ≤ s)
  let S₂ := n.divisors.filter (s < ·)
  have hsplit : ∑ d ∈ n.divisors, d = ∑ d ∈ S₁, d + ∑ d ∈ S₂, d := by
    have heq : (fun d ↦ ¬ d ≤ s) = (fun d ↦ s < d) := funext fun d ↦ propext not_le
    simpa only [S₁, S₂, heq] using
      (Finset.sum_filter_add_sum_filter_not n.divisors (· ≤ s) (fun d ↦ d)).symm
  have hS1_eq : (Finset.Icc 1 s).filter (· ∣ n) = S₁ := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, S₁]
    constructor
    · rintro ⟨⟨hd1, hds⟩, hdvd⟩
      exact ⟨⟨hdvd, hn0⟩, hds⟩
    · rintro ⟨⟨hdvd, _⟩, hds⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      exact ⟨⟨hd_pos, hds⟩, hdvd⟩
  have hbij : ∑ x ∈ S₂, x = ∑ d ∈ S₁.filter (fun d ↦ d * d ≠ n), (n / d) := by
    refine Finset.sum_bij (fun x _ ↦ n / x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Nat.mem_divisors, S₂, S₁] at hx ⊢
      obtain ⟨⟨hxdvd, _⟩, hsx⟩ := hx
      have hdiv_dvd : n / x ∣ n := Nat.div_dvd_of_dvd hxdvd
      have hmul_eq : x * (n / x) = n := Nat.mul_div_cancel' hxdvd
      have hdiv_le : n / x ≤ s := by
        by_contra! hgt
        have h1 : (s + 1) * (s + 1) ≤ x * (n / x) := Nat.mul_le_mul hsx hgt
        have hlt := Nat.lt_succ_sqrt n
        change n < (s + 1) * (s + 1) at hlt
        omega
      have hne_sq : (n / x) * (n / x) ≠ n := by
        intro heq
        have h4 : (n / x) * (n / x) < (n / x) * x := Nat.mul_lt_mul_of_pos_left (by omega)
          (Nat.pos_of_dvd_of_pos hdiv_dvd (by omega))
        rw [mul_comm (n / x) x, hmul_eq] at h4
        omega
      exact ⟨⟨⟨hdiv_dvd, hn0⟩, hdiv_le⟩, hne_sq⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_filter, Nat.mem_divisors, S₂] at hx hy
      have hx_mul := Nat.mul_div_cancel' hx.1.1
      have hy_mul := Nat.mul_div_cancel' hy.1.1
      have hpos : 0 < n / x :=
        Nat.pos_of_ne_zero fun h0 ↦ hn0 (by rw [← hx_mul, h0, mul_zero])
      exact Nat.eq_of_mul_eq_mul_right hpos (hx_mul.trans (by rw [hxy, hy_mul]))
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors, S₁, S₂] at hd ⊢
      obtain ⟨⟨⟨hdvd, _⟩, hds⟩, hne_sq⟩ := hd
      have hdmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hs_lt : s < n / d := by
        by_contra! hle
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hs_pos : 0 < s := hd_pos.trans_le hds
        have h1 : d * (n / d) ≤ s * s := Nat.mul_le_mul hds hle
        have h2 : s * s ≤ n := Nat.sqrt_le n
        have hdd_eq : d * (n / d) = s * s := by omega
        have hd_eq : d = s := by
          by_contra hd_ne
          have hlt : d < s := lt_of_le_of_ne hds hd_ne
          have h3 : d * (n / d) ≤ d * s := Nat.mul_le_mul_left d hle
          have h4 : d * s < s * s := Nat.mul_lt_mul_of_pos_right hlt hs_pos
          omega
        subst hd_eq
        omega
      refine ⟨n / d, ⟨⟨Nat.div_dvd_of_dvd hdvd, hn0⟩, hs_lt⟩, ?_⟩
      exact Nat.div_div_self hdvd hn0
    · intro x hx
      simp only [Finset.mem_filter, Nat.mem_divisors, S₂] at hx
      exact (Nat.div_div_self hx.1.1 hn0).symm
  rw [hsplit, hbij, hS1_eq]
  have hS1_ite : ∑ d ∈ S₁, (if d * d = n then d else d + n / d) =
      ∑ d ∈ S₁, d + ∑ d ∈ S₁.filter (fun d ↦ d * d ≠ n), (n / d) := by
    have h1 : ∀ d ∈ S₁, (if d * d = n then d else d + n / d) =
        d + (if d * d ≠ n then n / d else 0) := fun d _ ↦ by
      by_cases h : d * d = n
      · simp [h]
      · simp [h]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_filter]
  exact hS1_ite

end MathPapers.RobinLagariasDivisorBounds
