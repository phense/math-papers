module

public import OneSidedSmoothing.WaveProbe
public import OneSidedSmoothing.QuadraticPhase

/-!
# Contact at high frequencies
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Regularity

variable {p v : ℝ → ℝ} {z : ℂ}

theorem error_pair (hp : Best p) (hv : Both v) (hv' : ∀ x, x ∉ Ioo (0:ℝ) 1 → v x = 0) :
    π * (∫ x, p x * v x) = 2*π * level p * (∫ x, v x) -
      ∫ s, (conj (errorTerm p s) * hat v s).re := by
  have hh : (∫ x, p x * v x) = ∫ x, 2 * level p * v x - 2 * (rest p x * v x) := by
    refine integral_congr_ae ?_
    filter_upwards [hp.contact] with x hx
    by_cases h : x ∈ Ioo (0:ℝ) 1
    · rw [← hx h,potential]; ring
    simp [hv' x h]
  rw [hh, rest,integral_sub (hv.l1.const_mul _) ((integrable_back_mul hp.1.error_integrable
    hv.l1).const_mul _),integral_const_mul,integral_const_mul,hat_pair hp.1.error_integrable hv.l1]
  ring

theorem frequency_contact (hp : Best p) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) (ht : r ≤ |t|) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ π*r *‖hat p t‖ ≤ 4*π*|level p| +
      ∫ s, r *‖errorTerm p s‖*‖hat (probe z t) s‖ := by
  let z := conj (phase (1-hat p t))
  have hz : ‖z‖ ≤ 1 := by simp [z,phase_norm]
  have he : (z * hat p t).re = ‖hat p t‖ := by
    unfold z
    rw [mul_comm]
    have hh := phase_norming (1-hat p t)
    rw [sub_sub_cancel] at hh
    rw [hh,Complex.ofReal_re]
  have hh := error_pair hp (probe_both hz t) (fun x hx ↦ by simp [probe,flat,hx])
  rw [probe_integral hp.1,he,probe_mass] at hh
  have hr' : r * (2*π*level p*(z * hat flat t).re) ≤ 4*π*|level p| := by
    have hv : |(z * hat flat t).re| ≤ ‖hat flat t‖ := (Complex.abs_re_le_norm (z * hat flat t)).trans (by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hz)
    have hu := (mul_le_mul ht hv (abs_nonneg _) (abs_nonneg _)).trans (flat_bound t)
    refine (le_abs_self _).trans ?_
    simp only [abs_mul,abs_of_nonneg hr,abs_of_pos pi_pos,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ π*|level p| by positivity)]
  have hi : Integrable (fun s ↦ r *‖errorTerm p s‖*‖hat (probe z t) s‖) :=
    (hp.1.error_integrable.norm.const_mul _).mul_bdd
      (continuous_hat (probe_both hz t).l1).norm.aestronglyMeasurable
      (ae_of_all _ fun s ↦ by rw [norm_norm]; exact hat_bound _ s)
  let Y (s : ℝ) := (conj (errorTerm p s) * hat (probe z t) s).re
  have hg : |∫ s, r *Y s| ≤ ∫ s, r *‖errorTerm p s‖*‖hat (probe z t) s‖ := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hi (ae_of_all _ fun s ↦ ?_)
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hr,mul_assoc,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ hr
    simpa only [norm_mul,Complex.norm_conj] using
      Complex.abs_re_le_norm (conj (errorTerm p s)*hat (probe z t) s)
  rw [integral_const_mul] at hg
  refine ⟨z,hz,?_⟩
  unfold Y at hg
  linarith only [hr',(abs_le.mp hg).1,congrArg (fun x ↦ r *x) hh]

end Regularity

end MathPapers.OneSidedSmoothing
