-- SPDX-License-Identifier: CC-BY-4.0
module

public import FiniteBandFourierOptimization.Contacts.PhaseOffset

/-!
# The high-frequency part of the contact inequality
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {p : ℝ → ℝ} {ν : Measure ℝ} {x t T L : ℝ}

def increment (ν : Measure ℝ) (T x : ℝ) := line (polar ν T) 0 - line (polar ν T) x

theorem increment_eq (ν : Measure ℝ) (T x t : ℝ) :
    increment ν T x t = (polar ν T t * (1-wave t x)).re/t := by
  rw [increment,Pi.sub_apply,line,line,evaluation,evaluation,wave_zero,← sub_div,
    sub_sub_sub_cancel_right,← Complex.sub_re,← mul_sub]

theorem Priced.increment_segment (hn : Priced ν T L) (x : ℝ) :
    IntegrableOn (increment ν T x) (Ioc 0 T) ∧
    (∫ t in Ioc 0 T, increment ν T x t) = L*x - slack ν T L x := by
  have hq := polar_screen hn.law hn.positive le_rfl
  have hh := hn.origin
  refine ⟨(hq.line_segment 0).sub (hq.line_segment x),?_⟩
  rw [increment,integral_sub' (hq.line_segment 0) (hq.line_segment x)]
  unfold slack shortBill at hh ⊢
  linarith only [hh]

theorem wave_diameter (t x : ℝ) : ‖1-wave t x‖ ≤ 2 := by
  simpa [wave_norm,one_add_one_eq_two] using norm_sub_le (1:ℂ) (wave t x)

/-- Keep the oscillatory contribution from -i with its sign. -/
theorem signed_increment (ν : Measure ℝ) (T x : ℝ) (ht : 0 < t) :
    increment ν T x t + sin (t*x)/t ≤ 2*(‖polar ν T t+Complex.I‖/t) := by
  have he : (Complex.I * (1-wave t x)).re = sin (t*x) := by
    rw [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,Complex.sub_im,
      Complex.one_im,wave,← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_im]
    ring
  rw [increment_eq,← he,← add_div,← Complex.add_re,← add_mul,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((Complex.re_le_norm _).trans ?_) ht.le
  rw [norm_mul,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (wave_diameter _ _) (norm_nonneg _)

theorem sine_integral (hx : 1 ≤ x) (hT : 4 ≤ T) :
    IntegrableOn (fun t ↦ sin (t*x)/t) (Ioc 4 T) ∧
      -2 ≤ ∫ t in Ioc 4 T, sin (t*x)/t := by
  have hx' := one_pos.trans_le hx
  have ht (t : ℝ) (h : t ∈ Icc 4 T) : 0 < t := by linarith only [h.1]
  let F (t : ℝ) := (1-cos (t*x))/(t*x)
  let g (t : ℝ) := sin (t*x)/t - (1-cos (t*x))/(t^2*x)
  have hc : ContinuousOn (fun t ↦ sin (t*x)/t) (Icc 4 T) :=
    ContinuousOn.div (by fun_prop) continuousOn_id (fun t h ↦ (ht t h).ne')
  have hg : ContinuousOn g (Icc 4 T) :=
    hc.sub (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun t h ↦ (mul_pos (pow_pos (ht t h) 2) hx').ne')
  have hd (t : ℝ) (h : t ∈ uIcc 4 T) : HasDerivAt F (g t) t := by
    rw [uIcc_of_le hT] at h
    have hu := (hasDerivAt_id' t).mul_const x
    have ht' := ht t h
    convert ((hasDerivAt_const t (1:ℝ)).sub hu.cos).div hu (mul_pos ht' hx').ne' using 1
    simp only [g,Pi.sub_apply]
    field_simp
    ring
  have hi := hc.integrableOn_Icc (μ:=volume) |>.mono_set Ioc_subset_Icc_self
  refine ⟨hi,?_⟩
  have hm := setIntegral_mono_on (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    hi measurableSet_Ioc fun t h ↦ (show g t ≤ sin (t*x)/t from
      sub_le_self _ (div_nonneg (sub_nonneg.mpr (cos_le_one _)) (by positivity)))
  refine le_trans ?_ hm
  rw [← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg.intervalIntegrable_of_Icc hT)]
  have hp : 0 ≤ F T := div_nonneg (sub_nonneg.mpr (cos_le_one _))
    (mul_pos (by linarith) hx').le
  have hb : F 4 ≤ 2 := (div_le_iff₀ (by positivity : 0 < 4*x)).mpr
    (by linarith only [hx,neg_one_le_cos (4*x)])
  linarith only [hp,hb]

theorem Priced.high_increment (hn : Priced ν T L) (hT : 4 ≤ T) (hx : 1 ≤ x) :
    (∫ t in Ioc 4 T, increment ν T x t) ≤ 44 := by
  have hi := (hn.increment_segment x).1.mono_set
    (show Ioc (4:ℝ) T ⊆ Ioc 0 T from Ioc_subset_Ioc_left (by norm_num))
  obtain ⟨hj,hb⟩ := sine_integral hx hT
  have hh := hn.phase_area hT _ ((hi.add hj).div_const 2) fun t h ↦ by
    rw [Pi.add_apply,div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm _ (2:ℝ)]
    exact signed_increment _ _ _ ((by norm_num : (0:ℝ)<4).trans h.1)
  rw [integral_div,integral_add' hi hj] at hh
  linarith only [hh,hb]

end Cutoff

end MathPapers.FiniteBandFourierOptimization
