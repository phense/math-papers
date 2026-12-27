-- SPDX-License-Identifier: CC-BY-4.0
module

public import FiniteBandFourierOptimization.Contacts.PotentialComparison

/-!
# Uniform support radius at all bandwidths
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {ν : Measure ℝ} {T U c L x t : ℝ}

theorem increment_bound (ν : Measure ℝ) (hx : 0 ≤ x) (ht : t ∈ Ioc 0 T) :
    increment ν T x t ≤ x ∧ increment ν T x t ≤ 2/t := by
  have hh : increment ν T x t ≤ ‖1-wave t x‖ / t := by
    rw [increment_eq]
    refine div_le_div_of_nonneg_right ((Complex.re_le_norm _).trans_eq ?_) ht.1.le
    rw [norm_mul,polar_norm ν ht.2,one_mul]
  refine ⟨hh.trans ((div_le_iff₀ ht.1).mpr ?_),
    hh.trans (div_le_div_of_nonneg_right (wave_diameter _ _) ht.1.le)⟩
  rw [norm_sub_rev,wave,mul_comm _ Complex.I,← Complex.ofReal_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht.1.le hx),mul_comm]

/-- At low frequencies compare to the smaller of x and 2/t. -/
theorem Priced.low_increment (hn : Priced ν T L) (hx : 0 ≤ x) (hc : 0 < c)
    (hu : c ≤ U) (hv : U ≤ 4*c) (hw : U ≤ T) :
    (∫ t in Ioc 0 U, increment ν T x t) ≤ c/128*x + 18 := by
  let d := c/128
  have hd : 0 < d := by unfold d; positivity
  have he : d ≤ U := by unfold d; linarith
  have hi := (hn.increment_segment x).1
  have hl := hi.mono_set (Ioc_subset_Ioc_right (he.trans hw))
  have hr := hi.mono_set (show Ioc d U ⊆ Ioc 0 T from Ioc_subset_Ioc hd.le hw)
  have ha := setIntegral_mono_on hl (integrableOn_const (C:=x) (s:=Ioc 0 d) (μ:=volume)
    (by rw [Real.volume_Ioc];finiteness)) measurableSet_Ioc fun t h ↦
      (increment_bound ν hx (Ioc_subset_Ioc_right (he.trans hw) h)).1
  rw [setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left hd.le,smul_eq_mul] at ha
  have hj : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc d U) :=
    (continuousOn_id.inv₀ (s:=Icc d U) fun t h ↦ (hd.trans_le h.1).ne').integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hb := setIntegral_mono_on hr (hj.const_mul 2) measurableSet_Ioc fun t h ↦ by
    rw [← div_eq_mul_inv]
    exact (increment_bound ν hx (Ioc_subset_Ioc hd.le hw h)).2
  have hinv := integral_inv_of_pos hd (hc.trans_le hu)
  rw [intervalIntegral.integral_of_le he] at hinv
  rw [integral_const_mul,hinv] at hb
  have hlog := log_le_log (div_pos (hc.trans_le hu) hd)
    (show U/d ≤ 2^9 by rw [div_le_iff₀ hd]; unfold d; linarith only [hv])
  rw [log_pow] at hlog
  norm_num at hlog
  rw [← Ioc_union_Ioc_eq_Ioc hd.le he,setIntegral_union
    (show Disjoint (Ioc 0 d) (Ioc d U) from disjoint_left.mpr fun _ h h' ↦ h'.1.not_ge h.2)
    measurableSet_Ioc hl hr]
  change _ ≤ d*x + 18
  linarith only [ha,hb,hlog,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

def reach (T : ℝ) := 512/min 1 T

theorem reach_pos (ht : 0 < T) : 0 < reach T := by unfold reach;positivity

theorem Priced.wall (hn : Priced ν T L) (hx : reach T ≤ x) : 1 ≤ slack ν T L x := by
  have ht := hn.positive
  have hp := (reach_pos ht).le.trans hx
  have hc := lt_min one_pos ht
  rw [reach,div_le_iff₀' hc] at hx
  obtain ⟨hi,he⟩ := hn.increment_segment x
  rcases le_total T 4 with h|h
  · have hh : T ≤ 4*min 1 T := by
      rcases le_total T 1 with hv|hv
      · rw [min_eq_right hv];linarith
      rw [min_eq_left hv];linarith
    have hu := hn.low_increment hp hc (min_le_right _ _) hh le_rfl
    linarith only [mul_le_mul_of_nonneg_right hn.floor hp,hx,he,hu]
  rw [min_eq_left (show 1 ≤ T by linarith),one_mul] at hx
  have h4 : (0:ℝ) ≤ 4 := by norm_num
  have hl := hn.low_increment hp one_pos (by norm_num : (1:ℝ) ≤ 4) (by norm_num) h
  have hu := hn.high_increment h (show 1 ≤ x by linarith)
  rw [← Ioc_union_Ioc_eq_Ioc h4 h,setIntegral_union
    (show Disjoint (Ioc (0:ℝ) 4) (Ioc 4 T) from disjoint_left.mpr fun _ ha hb ↦ hb.1.not_ge ha.2)
    measurableSet_Ioc (hi.mono_set (Ioc_subset_Ioc_right h))
    (hi.mono_set (Ioc_subset_Ioc_left h4))] at he
  linarith only [mul_le_mul_of_nonneg_right (hn.large_floor h) hp,hx,he,hl,hu]

end Cutoff

end MathPapers.FiniteBandFourierOptimization
