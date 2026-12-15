module

public import OneSidedSmoothing.SineArea
public import OneSidedSmoothing.HilbertInverse

/-!
# The singular part of the linear forcing modulo an L² function
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {v p : ℝ → ℝ} {F : ℝ → ℂ}

theorem half_pair (hm : Measurable F) (hi : IntegrableOn (fun t ↦ ‖F t‖^2) (Ioi 0)) :
    ∃ r : ℝ → ℝ, MemLp r 2 ∧ ∀ {w : ℝ → ℝ}, Both w →
      (∫ t in Ioi 0, (F t * conj (hat w t)).re) = ∫ x, r x * w x := by
  let G := (Ioi (0:ℝ)).indicator F
  have hg : Measurable G := hm.indicator measurableSet_Ioi
  have hj : MemLp F 2 (volume.restrict (Ioi 0)) :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hi
  obtain ⟨r,hr,he⟩ := Regularity.angular_pair hg ((memLp_indicator_iff_restrict
    measurableSet_Ioi.nullMeasurableSet).mpr hj)
  refine ⟨fun x ↦ 2*π*r x,hr.const_mul _,?_⟩
  intro w hw
  have hh (t : ℝ) : (G t * conj (hat w t)).re =
      (Ioi (0:ℝ)).indicator (fun t ↦ (F t * conj (hat w t)).re) t := by
    by_cases h : 0 < t <;> simp [G,h]
  have hc := he hw
  simp only [hh,integral_indicator measurableSet_Ioi] at hc
  simp_rw [hc,mul_assoc,integral_const_mul]

def logSymbol (p : ℝ → ℝ) (t : ℝ) := (log t:ℂ)*(phase (hat p t)-1)

theorem logSymbol_measurable (hp : Window p) : Measurable (logSymbol p) := by
  have hc := continuous_hat hp.l1
  unfold logSymbol
  fun_prop

theorem logSymbol_bound (p : ℝ → ℝ) (t : ℝ) :
    ‖logSymbol p t‖ ≤ 2*|log t| *‖hat p t‖ := by
  rw [logSymbol,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_sub_rev]
  exact (mul_le_mul_of_nonneg_left (phase_bound _) (abs_nonneg _)).trans_eq (by ring)

theorem logSymbol_square (hp : Best p) :
    IntegrableOn (fun t ↦ ‖logSymbol p t‖^2) (Ioi 0) := by
  have hc := logSymbol_measurable hp.1
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun t : ℝ ↦ t^(-(1/2:ℝ))) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    refine (hi.const_mul 64).mono' (by apply Measurable.aestronglyMeasurable;fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hl := log_le_self (rpow_nonneg ht.1.le (-(1/4:ℝ)))
    rw [log_rpow ht.1] at hl
    have hb : ‖logSymbol p t‖ ≤ 8*t^(-(1/4:ℝ)) := by
      refine (logSymbol_bound _ _).trans ((mul_le_of_le_one_right
        (by positivity) (hp.1.hat_le t)).trans ?_)
      rw [abs_of_nonpos (log_nonpos ht.1.le ht.2)]
      linarith only [hl]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq ?_
    rw [mul_pow,← rpow_mul_natCast ht.1.le]
    norm_num
  · refine (logPhase_integrable hp).mono' (by apply Measurable.aestronglyMeasurable;fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((logSymbol_bound p t).trans ?_) 2
    rw [abs_of_nonneg (log_nonneg (mem_Ioi.mp ht).le),logPhase]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

theorem logSymbol_identity (p v : ℝ → ℝ) (t : ℝ) :
    (logSymbol p t * conj (hat v t)).re = π/2*(hat v t).im - adjusted p v t := by
  simp only [logSymbol,adjusted,forcing,linearTerm,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,
    Complex.one_im,Complex.conj_re,Complex.conj_im]
  ring

theorem singular_forcing (hp : Best p) :
    ∃ r : ℝ → ℝ, MemLp r 2 ∧ ∀ {w : ℝ → ℝ}, Direction w →
      ell p w + π/2*sineArea w = ∫ x, r x * w x := by
  obtain ⟨r,hr,he⟩ := half_pair (logSymbol_measurable hp.1) (logSymbol_square hp)
  refine ⟨r,hr,?_⟩
  intro w hw
  obtain ⟨hi,hh⟩ := hw.cancellation hp.1
  have hj : IntegrableOn (fun t ↦ π/2*(hat w t).im) (Ioi 0) :=
    hw.fourier.im.integrableOn.const_mul _
  rw [← he hw.toBoth]
  simp only [logSymbol_identity,integral_sub hj hi,integral_const_mul,hh,sineArea]
  ring

end Response

end MathPapers.OneSidedSmoothing
