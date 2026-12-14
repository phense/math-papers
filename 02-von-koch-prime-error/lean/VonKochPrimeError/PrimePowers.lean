module

public import VonKochPrimeError.Core
public import VonKochPrimeError.SingleRiesz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Isolating the square and cube terms for the fixed prime window

In the derivative of the window, the squares give a constant bias
on the normalized scale. The positive cube term decides the sign at
a limiting minimum. Any exponent strictly between 1/4 and 1/3 would
suffice for the error before integration. We use 3/10.
-/

@[expose] public section
open Real Set Filter Chebyshev MeasureTheory
open scoped Topology Interval

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

private lemma root_error (rh : RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 1 ≤ x → ∀ t ∈ Icc (0:ℝ) x,
      ∀ a : ℝ, 0 < a → a ≤ 1/2 →
      |psi (t^a) - t^a| ≤ B * x^((3:ℝ)/10) := by
  obtain ⟨C,hC,h⟩ := riemannHypothesis_iff_forall_abs_psi_sub_lt_rpow.mp rh
    (1/10) (by norm_num)
  refine ⟨C+1,by positivity,fun x hx t ht a ha ha' => ?_⟩
  have hp := rpow_nonneg ht.1 a
  have hx₀ : 0 < x := by linarith
  rcases le_or_gt (t^a) 1 with hm|hm
  · rw [psi_eq_zero_of_le_one hm,zero_sub,abs_neg,abs_of_nonneg hp]
    exact hm.trans (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_rpow hx (by norm_num)))
  refine (h _ hm).le.trans ?_
  rw [← rpow_mul ht.1]
  exact mul_le_mul (by linarith)
    ((rpow_le_rpow ht.1 ht.2 (by positivity : 0 ≤ a * (1/2+1/10))).trans
      (rpow_le_rpow_of_exponent_le hx (by linarith))) (rpow_nonneg ht.1 _) (by positivity)

theorem power_residual (rh : RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 1 ≤ x → ∀ t ∈ Icc (0:ℝ) x,
      |psi t - theta t - t^((1:ℝ)/2) - t^((1:ℝ)/3)| ≤ B * x^((3:ℝ)/10) := by
  obtain ⟨C,hC,h⟩ := root_error rh
  refine ⟨2*C + (log 4 + 4),by positivity,fun x hx t ht => ?_⟩
  have hl := psi_sub_theta_ge_psi_add_psi_add_psi ht.1
  have hu := psi_sub_theta_le_psi_add_psi_add_psi t
  simp only [← one_div] at hl hu
  have h₂ := abs_le.mp (h x hx t ht (1/2) (by norm_num) le_rfl)
  have h₃ := abs_le.mp (h x hx t ht (1/3) (by norm_num) (by norm_num))
  have h₅ : psi (t^((1:ℝ)/5)) ≤ (log 4+4) * x^((3:ℝ)/10) := by
    refine (psi_le_const_mul_self (rpow_nonneg ht.1 _)).trans ?_
    exact mul_le_mul_of_nonneg_left ((rpow_le_rpow ht.1 ht.2 (by norm_num : (0:ℝ) ≤ 1/5)).trans
      (rpow_le_rpow_of_exponent_le hx (by norm_num))) (by positivity)
  rw [abs_le]
  constructor <;> linarith [psi_nonneg (t^((1:ℝ)/7)),psi_nonneg (t^((1:ℝ)/5))]

private lemma primitive_power {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    (∫ t in (0:ℝ)..x, t^a) = x * x^a / (a+1) := by
  rw [integral_rpow (Or.inl (by linarith : -1 < a)),zero_rpow (by linarith),
    sub_zero,rpow_add_one hx.ne',mul_comm]

theorem integrated_powers (rh : RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 1 ≤ x →
      |(∫ t in (0:ℝ)..x, psi t) - (∫ t in (0:ℝ)..x, theta t) -
        2/3*(x*x^((1:ℝ)/2)) - 3/4*(x*x^((1:ℝ)/3))| ≤ B * (x*x^((3:ℝ)/10)) := by
  obtain ⟨B,hB,h⟩ := power_residual rh
  refine ⟨B,hB,fun x hx => ?_⟩
  have hx₀ : 0 < x := by linarith
  have hi {a : ℝ} (ha : 0 < a) :
      IntervalIntegrable (fun t : ℝ => t^a) volume 0 x :=
    (continuous_id.rpow_const (fun _ => Or.inr ha.le)).intervalIntegrable _ _
  have h₂ := hi (by norm_num : (0:ℝ) < 1/2)
  have h₃ := hi (by norm_num : (0:ℝ) < 1/3)
  have hh : IntervalIntegrable (fun t => psi t - theta t) volume 0 x :=
    psi_mono.intervalIntegrable.sub theta_mono.intervalIntegrable
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => psi t - theta t - t^((1:ℝ)/2) - t^((1:ℝ)/3))
    (a := 0) (b := x) (C := B * x^((3:ℝ)/10)) (fun t ht => by
      rw [uIoc_of_le hx₀.le] at ht
      rw [Real.norm_eq_abs]
      exact h x hx t ⟨ht.1.le,ht.2⟩)
  rw [intervalIntegral.integral_sub (hh.sub h₂) h₃,intervalIntegral.integral_sub hh h₂,
    intervalIntegral.integral_sub psi_mono.intervalIntegrable theta_mono.intervalIntegrable,
    primitive_power hx₀ (by norm_num : (0:ℝ) < 1/2),primitive_power hx₀ (by norm_num : (0:ℝ) < 1/3),
    Real.norm_eq_abs,sub_zero,abs_of_pos hx₀] at he
  convert he using 1 <;> ring_nf

/-- The factor 1-1/p in the Riesz mean contributes only O(x log x)
and hence changes neither of the displayed coefficients. -/
theorem riesz_powers (rh : RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x →
      |(∫ t in (0:ℝ)..x, psi t) - riesz x -
        2/3*(x*x^((1:ℝ)/2)) - 3/4*(x*x^((1:ℝ)/3))| ≤ B * (x*x^((3:ℝ)/10)) := by
  obtain ⟨B,hB,h⟩ := integrated_powers rh
  refine ⟨B+11,by positivity,fun x hx => ?_⟩
  have hx₀ : 0 < x := by linarith
  have hx' : 1 ≤ x := by linarith
  have hp := one_le_rpow hx' (by norm_num : (0:ℝ) ≤ 3/10)
  have he : log x + 7 ≤ 11 * x^((3:ℝ)/10) := by
    linarith [log_le_rpow_div hx₀.le (by norm_num : (0:ℝ) < 3/10)]
  have hu := mul_le_mul_of_nonneg_left he hx₀.le
  have hh := abs_le.mp (h x hx')
  obtain ⟨hl,hr⟩ := riesz_loss hx
  rw [abs_le]
  constructor <;> linarith [mul_nonneg hx₀.le (rpow_nonneg hx₀.le ((3:ℝ)/10))]

end
end MathPapers.VonKochPrimeError.Single
