-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.TerminalIntegral. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Terminal.BandLimits

/-!
# Reconstruct the full optimum from the terminal moduli of finite-band laws
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {T : ℝ}

theorem terminal_tail (ht : 0 < T) :
    IntegrableOn (fun t ↦ terminal t / t) (Ioi T) ∧
    (∫ t in Ioi T, terminal t / t) = fullValue-(relativeValue T+log T) := by
  have hd : ∀ t ∈ Ici T, HasDerivAt (fun t ↦ relativeValue t + log t)
      ((fun t ↦ terminal t / t) t) t := fun _ h ↦ adjusted_derivative (ht.trans_le h)
  have hn : ∀ t ∈ Ioi T, 0 ≤ terminal t / t :=
    fun _ h ↦ div_nonneg (terminal_range (ht.trans h)).1 (ht.trans h).le
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn adjusted_limit,
    integral_Ioi_of_hasDerivAt_of_nonneg' hd hn adjusted_limit⟩

theorem terminal_head (ht : 0 < T) :
    IntegrableOn (fun t ↦ (terminal t-1)/t) (Ioc (0:ℝ) T) ∧
    (∫ t in Ioc (0:ℝ) T, (terminal t-1)/t) = relativeValue T := by
  let f (t : ℝ) := (terminal t-1)/t
  have hc : ContinuousOn f (Ioi 0) :=
    (terminal_lipschitz.continuousOn.sub continuousOn_const).div continuousOn_id
      (fun _ hx ↦ (mem_Ioi.mp hx).ne')
  have hi : IntegrableOn f (Ioc (0:ℝ) T) := by
    have hg : IntegrableOn (fun _ ↦ (1:ℝ)) (Ioc (0:ℝ) T) :=
      integrableOn_const (by rw [Real.volume_Ioc];finiteness)
    refine hg.mono' (hc.aestronglyMeasurable measurableSet_Ioi |>.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hx
    obtain ⟨_,ha,hb⟩ := terminal_range hx.1
    unfold f
    rwa [Real.norm_eq_abs,abs_div,abs_of_pos hx.1,abs_of_nonpos (sub_nonpos.mpr ha),
      neg_sub,div_le_one hx.1]
  refine ⟨hi,?_⟩
  have h : ContinuousOn relativeValue (Icc 0 T) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl|hx
    · exact relative_origin.mono Icc_subset_Ici_self
    exact (relative_derivative hx).continuousAt.continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le h
    (f':=f) (fun _ hx ↦ relative_derivative hx.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr hi)
  rw [intervalIntegral.integral_of_le ht.le,relative_zero,sub_zero] at he
  exact he

variable {a : ℝ} {ν : Measure ℝ} {η : ℝ → Measure ℝ}

theorem Solves.terminal_scaled (hn : Solves ν a T) (ha : 0 < a) (ht : 0 < T) :
    terminal (a*T) = ‖charFun ν T‖ := by
  have he := (hn.normalize ha).terminal_eq (mul_pos ha ht)
  rwa [dilate, charFun_map_mul, inv_mul_cancel_left₀ ha.ne'] at he

/-- An arbitrary selection has the same integral up to T as the single optimizer
at T. No regularity is imposed on the measure-valued selection. -/
theorem finite_reconstruction (ha : 0 < a) (h : ∀ t > 0, Solves (η t) a t) (ht : 0 < T) :
    IntegrableOn (fun t ↦ kernel (η t) t) (Ioc 0 T) ∧
    (∫ t in Ioc 0 T, kernel (η t) t) = shortCost (η T) T := by
  let f (t : ℝ) := (terminal t-1)/t
  have hp := mul_pos ha ht
  obtain ⟨hi,he⟩ := terminal_head hp
  have hj : IntervalIntegrable f volume 0 (a*T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).mpr hi
  have hk := hj.comp_mul_left (c:=a)
  rw [zero_div,mul_div_cancel_left₀ _ ha.ne',intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le] at hk
  have hu := finite_segment (point_law (a:=0) le_rfl) T
  have eq : EqOn (fun t ↦ kernel (η t) t)
      (fun t ↦ a * f (a*t) + kernel (Measure.dirac 0) t) (Ioc 0 T) := by
    intro t hT
    dsimp only [kernel, f]
    have hz : ‖charFun (Measure.dirac 0) t‖ = 1 := by simp [charFun_dirac]
    rw [(h t hT.1).terminal_scaled ha hT.1, hz]
    rw [div_mul_eq_div_div, mul_div_assoc', mul_div_cancel₀ _ ha.ne']
    ring
  refine ⟨(integrableOn_congr_fun eq measurableSet_Ioc).mpr ((hk.const_mul _).add hu), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc eq, integral_add (hk.const_mul a) hu,
    integral_const_mul, ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_comp_mul_left f ha.ne', mul_zero, smul_eq_mul,
    mul_inv_cancel_left₀ ha.ne', intervalIntegral.integral_of_le hp.le]
  change (∫ t in Ioc 0 (a*T), (terminal t-1)/t) + shortCost (Measure.dirac 0) T = _
  rw [he,(h T ht).relative_mean ha,sub_add_cancel]

/-- The uncompensated upper tail is finite even if the cutoff is below one. -/
theorem selection_tail (ha : 0 < a) (h : ∀ t > 0, Solves (η t) a t) (ht : 0 < T) :
    IntegrableOn (fun t ↦ ‖charFun (η t) t‖/t) (Ioi T) ∧
    (∫ t in Ioi T, ‖charFun (η t) t‖/t) = fullValue-(relativeValue (a*T)+log (a*T)) := by
  let g (t : ℝ) := terminal t/t
  have hi : IntegrableOn (fun t ↦ g (a*t)) (Ioi T) :=
    (integrableOn_Ioi_comp_mul_left_iff g T ha).mpr (terminal_tail (mul_pos ha ht)).1
  have he : EqOn (fun t ↦ ‖charFun (η t) t‖/t) (fun t ↦ a * g (a*t)) (Ioi T) := by
    intro t hT
    dsimp only [g]
    rw [(h t (ht.trans hT)).terminal_scaled ha (ht.trans hT), div_mul_eq_div_div,
      mul_div_assoc', mul_div_cancel₀ _ ha.ne']
  refine ⟨(integrableOn_congr_fun he measurableSet_Ioi).mpr (hi.const_mul a), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
    integral_comp_mul_left_Ioi g T ha, smul_eq_mul, mul_inv_cancel_left₀ ha.ne']
  exact (terminal_tail (mul_pos ha ht)).2

/-- Absolute convergence and reconstruction at every positive mean. -/
theorem reconstruction (ha : 0 < a) (h : ∀ t > 0, Solves (η t) a t) :
    IntegrableOn (fun t ↦ kernel (η t) t) (Ioi 0) ∧
    (∫ t in Ioi 0, kernel (η t) t) = fullValue - log a := by
  obtain ⟨hi,he⟩ := finite_reconstruction ha h one_pos
  obtain ⟨hj,hf⟩ := selection_tail ha h one_pos
  have hh : EqOn (fun t ↦ kernel (η t) t) (fun t ↦ ‖charFun (η t) t‖/t) (Ioi 1) := by
    intro t ht
    simp [kernel,(mem_Ioi.mp ht).not_ge]
  have hk := (integrableOn_congr_fun hh measurableSet_Ioi).mpr hj
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,integrableOn_union,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi hk,
    setIntegral_congr_fun measurableSet_Ioi hh,he,hf,(h 1 one_pos).relative_mean ha,
    point_one,mul_one]
  exact ⟨⟨hi,hk⟩,by ring⟩

theorem terminal_formula (h : ∀ t > 0, Solves (η t) 1 t) :
    IntegrableOn (fun t ↦ kernel (η t) t) (Ioi 0) ∧
    (∫ t in Ioi 0, kernel (η t) t) = fullValue := by
  simpa only [log_one,sub_zero] using reconstruction one_pos h

end Cutoff

end MathPapers.FiniteBandFourierOptimization
