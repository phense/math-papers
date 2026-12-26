module

public import VonKochPrimeError.Criterion
public import VonKochPrimeError.Foundation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Pointwise meaning of the fixed test

Both reverse transfers are elementary. For π we bound the reverse
Abel integral by pulling out the largest numerator on the interval.
The factor log x left over is exactly the one allowed by the θ bound.
-/

@[expose] public section
open Real Set Filter MeasureTheory Chebyshev
open MathPapers.LindelofHypothesis

namespace MathPapers.VonKochPrimeError
noncomputable section

def PsiBound (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → |psi x - x| ≤ C * x ^ β * (log x) ^ 2

def CountBound (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    |(⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x| ≤ C * x ^ β * log x

variable {ι : Type*} [Fintype ι] {D : DilationMix ι} {J q : ℕ} {β : ℝ}

theorem PsiBound.theta (h : PsiBound β) (hl : 1/2 ≤ β) : ThetaBound β := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C+4,by positivity,fun x hx => ?_⟩
  have hx₀ : 0 < x := by linarith
  have hlog : 1/2 ≤ log x := by linarith [log_two_gt_d9,log_le_log (by norm_num) hx]
  have hsqrt : √x ≤ x ^ β := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le (by linarith) hl
  have hdiff : |psi x - Chebyshev.theta x| ≤ 4 * x^β * log x^2 := by
    refine (abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)).trans ?_
    have hlog' : 0 ≤ log x := by linarith
    calc
      _ ≤ 2 * x^β * (2*log x^2) := by gcongr; nlinarith
      _ = _ := by ring
  have he : Chebyshev.theta x - x = (psi x - x) - (psi x - Chebyshev.theta x) := by ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  linarith [h x hx]

theorem CountBound.theta (h : CountBound β) (hl : 0 ≤ β) : ThetaBound β := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨2*C+8,by positivity,fun x hx => ?_⟩
  have hx₀ : 0 < x := by linarith
  have hlog : 1/2 ≤ log x := by linarith [log_two_gt_d9,log_le_log (by norm_num) hx]
  have hpos : 0 < log x := by linarith
  let M := C*x^β*log x
  let E (t : ℝ) := (⌊t⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral t
  have hM : 0 ≤ M := by unfold M; positivity
  have hterm : |E x * log x| ≤ M * log x := by
    rw [abs_mul,abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (h x hx) hpos.le
  have h0 : (0:ℝ) ∉ Set.uIcc 2 x := by rw [uIcc_of_le hx]; simp
  have hint : IntervalIntegrable (fun t : ℝ => M * t⁻¹) volume 2 x := by
    apply IntervalIntegrable.const_mul
    exact intervalIntegral.intervalIntegrable_inv (f := id) (fun t ht h => h0 (h ▸ ht))
      continuousOn_id
  have hI : |∫ t in (2:ℝ)..x, E t / t| ≤ M * log x := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le hx (Eventually.of_forall ?_) hint).trans ?_
    · intro t ht
      have ht₀ : 0 < t := by linarith [ht.1]
      rw [Real.norm_eq_abs,abs_div,abs_of_pos ht₀,← div_eq_mul_inv]
      apply div_le_div_of_nonneg_right _ ht₀.le
      refine (h t ht.1.le).trans ?_
      unfold M
      have hl' : 0 ≤ log t := log_nonneg (by linarith [ht.1])
      gcongr <;> exact ht.2
    · rw [intervalIntegral.integral_const_mul,integral_inv h0,log_div hx₀.ne' (by norm_num)]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (log_pos one_lt_two).le) hM
  have hconst : 2 ≤ 8*x^β*log x^2 := by
    have hg : 1 ≤ x ^ β := one_le_rpow (by linarith) hl
    have hh : 1/4 ≤ log x ^ 2 := by nlinarith
    linarith [mul_le_mul hg hh (by norm_num) (by positivity)]
  rw [theta_sub_self_eq_primeCounting_sub_logIntegral hx]
  change |E x * log x - 2 - ∫ t in (2:ℝ)..x, E t / t| ≤ _
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) hI).trans ?_)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold M at *
  linarith

theorem rate_iff_psi (hq : 1 < q) (hJ : 0 < J) (hl : 1/2 ≤ β) (hr : β < 1)
    (vis : VisibleAbove D β) : PassesRate D q J β ↔ PsiBound β :=
  ⟨fun h => (quasi_of_rate hq hJ hl vis h).exists_abs_psi_sub_self_le_rpow_mul_log_sq hl hr,
    fun h => (rate_iff_theta hq hJ hl hr vis).mpr (h.theta hl)⟩

theorem rate_iff_count (hq : 1 < q) (hJ : 0 < J) (hl : 1/2 ≤ β) (hr : β < 1)
    (vis : VisibleAbove D β) : PassesRate D q J β ↔ CountBound β :=
  ⟨fun h => (quasi_of_rate hq hJ hl vis h).exists_abs_primeCounting_sub_logIntegral_le_rpow_mul_log
    hl hr,fun h => (rate_iff_theta hq hJ hl hr vis).mpr (h.theta (by linarith))⟩

theorem pair_test_iff_count (d : ℝ) (hq : 1 < q) (hJ : 1 < J) :
    PassesAt (pairAverage d) q J ↔ CountBound (comparisonExponent J) :=
  passesAt_iff_rate.trans (rate_iff_count hq (by omega)
    (comparison_exponent_range hJ).1.le (comparison_exponent_range hJ).2
    (pair_visible_above d _))

/-- The smallest positive power and smallest integer period base suffice. -/
theorem binary_test_iff_von_koch :
    PassesRate (pairAverage (log 2)) 2 1 (1/2) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
        |(⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x| ≤ C * √x * log x := by
  rw [rate_iff_count (by decide) (by decide) le_rfl (by norm_num) (pair_visible_above _ _)]
  simp only [CountBound,sqrt_eq_rpow]

end
end MathPapers.VonKochPrimeError
