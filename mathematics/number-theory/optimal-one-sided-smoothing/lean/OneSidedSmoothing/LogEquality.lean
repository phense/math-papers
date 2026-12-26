module

public import OneSidedSmoothing.LogEnvelope

/-!
# An exact logarithmic sum rule for survival densities
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace LogModulus

open LogEnergy

def envelope (p : ℝ → ℝ) (t : ℝ) := 50/(first p)^2 * (1+t^2)⁻¹

variable {p : ℝ → ℝ} {r t c : ℝ}

theorem ratio_log (hp : Window p) (hr : r ∈ Ioo (0:ℝ) 1) (ht : 0 < t)
    (hc : reference p r t * ‖charFun (law (smooth p)) t‖^2 ≤ c*‖1-(r:ℂ)*hat p t‖^2) :
    compensated p r t - logLoss (law (smooth p)) t ≤ (c-1) / 2 / t^2 := by
  have ha := smooth_ne hp ht
  have hb := radial_pos hp hr t
  have hd : 0 < reference p r t := add_pos_of_pos_of_nonneg
    (pow_pos (sub_pos.mpr hr.2) _) (sq_nonneg _)
  have he := (div_le_iff₀ (pow_pos hb 2)).mpr hc
  have hh := (log_le_sub_one_of_pos (div_pos (mul_pos hd (pow_pos ha 2))
    (pow_pos hb 2))).trans (sub_le_sub he le_rfl)
  rw [log_div (by positivity) (by positivity),log_mul hd.ne' (by positivity),log_pow,log_pow] at hh
  push_cast at hh
  rw [compensated,logLoss,← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)

theorem comparison_envelope (hp : Window p) (n : ℕ) (ht : 0 < t) :
    ‖compensated p (radius n) t‖ ≤ envelope p t + logLoss (law (smooth p)) t := by
  have hr := radius_mem n
  have hd := hp.first_pos
  rw [Real.norm_of_nonneg (compensated_nonneg hp hr ht),← sub_le_iff_le_add]
  rcases le_or_gt t (1/2) with ht'|ht'
  · refine (ratio_log hp hr ht (low_reference hp hr ht ht')).trans ?_
    have h₁ : (first p)^2 ≤ 1 := pow_le_one₀ hd.le hp.first_le
    have h₂ : 1+t^2 ≤ 2 := by nlinarith
    rw [show (1+4*t^2-1)/2/t^2 = (2:ℝ) by field_simp; ring,envelope]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (first p))]
  · have hl : 1/2 ≤ radius n := by unfold radius; linarith [damping_le n]
    refine (ratio_log hp hr ht (high_reference hp hr hl ht')).trans ?_
    rw [envelope]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg (first p)) (sq_nonneg t),sq_nonneg (first p)]

/-- There is equality in the logarithmic moment estimate for the
normalized survival function of every L² probability on the unit interval. -/
theorem logarithmic_sum_rule (hp : Window p) :
    (∫ t in Ioi 0, logLoss (law (smooth p)) t) = first (smooth p) * (π/2) := by
  have he : IntegrableOn (envelope p) (Ioi 0) :=
    integrable_inv_one_add_sq.integrableOn.const_mul _
  have hm := he.add (log_moment_upper hp).1
  have hi := tendsto_integral_of_dominated_convergence
    (F := fun n ↦ compensated p (radius n)) (f := logLoss (law (smooth p)))
    (envelope p + logLoss (law (smooth p)))
    (fun n ↦ (compensated_integral hp (radius_mem n)).1.aestronglyMeasurable) hm
    (fun n ↦ (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ comparison_envelope hp n ht)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ compensated_limit hp ht)
  simp only [(compensated_integral hp (radius_mem _)).2] at hi
  exact tendsto_nhds_unique hi tendsto_const_nhds

end LogModulus

end MathPapers.OneSidedSmoothing
