-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Divisors
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-!
# Second moments for bounded coefficients on an initial segment
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment.Dyadic
open Finset MeasureTheory Filter

def signal (K : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑ k ∈ Icc 1 K, c k * saw (k*x)

theorem signal_measurable (K : ℕ) (c : ℕ → ℝ) : Measurable (signal K c) :=
  Finset.measurable_fun_sum _ fun _ _ ↦ measurable_const.mul
    ((measurable_fract.comp (measurable_const.mul measurable_id)).sub measurable_const)

theorem signal_abs (K : ℕ) {c : ℕ → ℝ} {L : ℝ}
    (hc : ∀ k ∈ Icc 1 K, |c k| ≤ L) (x : ℝ) :
    |signal K c x| ≤ K * (L/2) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Icc 1 K, L/2 := by
      refine sum_le_sum fun k hk ↦ ?_
      rw [abs_mul, div_eq_mul_one_div L]
      exact mul_le_mul (hc k hk) (abs_saw _) (abs_nonneg _) ((abs_nonneg _).trans (hc k hk))
    _ = _ := by simp

theorem bounded_integrable {f : ℝ → ℝ} (hm : Measurable f) {L : ℝ} (hl : ∀ x, |f x| ≤ L) :
    IntegrableOn f (Set.Icc (0 : ℝ) 1) := by
  have he : IntegrableOn (fun _ : ℝ ↦ L) (Set.Icc 0 1) := integrableOn_const (by simp)
  exact he.mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hl x)

theorem signal_integrable (K : ℕ) (c : ℕ → ℝ) (p : ℕ) :
    IntegrableOn (fun x ↦ signal K c x ^ p) (Set.Icc 0 1) := by
  let L := ∑ k ∈ Icc 1 K, |c k|
  have hc : ∀ k ∈ Icc 1 K, |c k| ≤ L := fun k hk ↦
    single_le_sum (f := fun a ↦ |c a|) (fun _ _ ↦ abs_nonneg _) hk
  refine bounded_integrable ((signal_measurable K c).pow_const p)
    (L := ((K : ℝ) * (L/2))^p) fun x ↦ ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (signal_abs K hc x) p

private theorem product_integrable (c : ℕ → ℝ) (a b : ℕ) :
    IntegrableOn (fun x ↦ c a * c b * (saw (a*x) * saw (b*x))) (Set.Icc (0 : ℝ) 1) := by
  have hm (n : ℕ) : Measurable (fun x : ℝ ↦ saw (n*x)) :=
    (measurable_fract.comp (measurable_const.mul measurable_id)).sub measurable_const
  refine bounded_integrable (measurable_const.mul ((hm a).mul (hm b)))
    (L := |c a * c b| * (1/2 * (1/2))) fun x ↦ ?_
  rw [abs_mul, abs_mul (saw _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_saw _) (abs_saw _) (abs_nonneg _)
    (by norm_num)) (abs_nonneg _)

theorem signal_square (K : ℕ) (c : ℕ → ℝ) :
    (∫ x in Set.Icc (0 : ℝ) 1, signal K c x ^ 2) =
      ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K,
        c a * c b * ((a.gcd b : ℝ)^2 / (12 * a * b)) := by
  have he (x : ℝ) : signal K c x ^ 2 =
      ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K, c a * c b * (saw (a*x) * saw (b*x)) := by
    rw [sq, signal, sum_mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun a _ ↦ integrable_finsetSum _ fun b _ ↦ product_integrable c a b)]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [integral_finsetSum _ (fun b _ ↦ product_integrable c a b)]
  refine sum_congr rfl fun b hb ↦ ?_
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact congrArg (c a * c b * ·) (SecondMoment.integral_bernoulli1_mul_bernoulli1
    (mem_Icc.mp ha).1 (mem_Icc.mp hb).1)

theorem signal_L2 (K : ℕ) {c : ℕ → ℝ} {L : ℝ}
    (hc : ∀ k ∈ Icc 1 K, |c k| ≤ L) :
    (∫ x in Set.Icc (0 : ℝ) 1, signal K c x ^ 2) ≤ 3 * L ^ 2 * K := by
  rw [signal_square]
  calc
    _ ≤ ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K,
        L^2 / 12 * ((a.gcd b : ℝ)^2 / ((a : ℝ)*b)) := by
      refine sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ ?_
      have he : c a * c b ≤ L ^ 2 := by
        rw [sq]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (hc _ ha) (hc _ hb) (abs_nonneg _) ((abs_nonneg _).trans (hc _ ha))
      refine (mul_le_mul_of_nonneg_right he (by positivity :
        0 ≤ (a.gcd b : ℝ)^2 / (12 * a * b))).trans_eq ?_
      ring
    _ ≤ _ := by
      simp only [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (gcd_sum K) (by positivity : 0 ≤ L^2 / 12)).trans ?_
      nlinarith [mul_nonneg (sq_nonneg L) (Nat.cast_nonneg (α := ℝ) K)]

end FareyFourthMoment.Dyadic
