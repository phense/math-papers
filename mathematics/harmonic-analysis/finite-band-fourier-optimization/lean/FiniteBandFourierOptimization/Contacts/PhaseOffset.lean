-- SPDX-License-Identifier: CC-BY-4.0
module

public import FiniteBandFourierOptimization.Contacts.PhaseDisplacement
public import FiniteBandFourierOptimization.Duality.Offsets

/-!
# Integrated distance of the finite polar from the constant phase
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {p : ℝ → ℝ} {ν : Measure ℝ} {t T L : ℝ}

theorem phase_majorant (hn : Priced ν T L) (hp : Best p) (ht : t ∈ Ioc 0 T) :
    ‖polar ν T t+Complex.I‖/t ≤ profileEnergy p t / 4 + 4/t^2 + 4/T +
      T*loss (polar ν T) (optimizer p 1) t := by
  let a := ‖hat p (1/first (smooth p)*t)‖
  have ht' := ht.1
  have he : 2*a/t ≤ a^2/4 + 4/t^2 := by
    field_simp
    linarith only [sq_nonneg (t*a-4)]
  have hh := div_le_div_of_nonneg_right (phase_displacement hn hp ht) ht'.le
  rw [add_div,mul_div_cancel_left₀ _ ht'.ne'] at hh
  unfold profileEnergy
  unfold a at he
  linarith only [he,hh]

/-- Integrate any minorant of the weighted distance. This formulation
allows a signed test without requiring a second convergence argument. -/
theorem Priced.phase_area (hn : Priced ν T L) (hT : 4 ≤ T)
    (f : ℝ → ℝ) (hi : IntegrableOn f (Ioc 4 T))
    (hf : ∀ t ∈ Ioc 4 T, f t ≤ ‖polar ν T t+Complex.I‖/t) :
    (∫ t in Ioc 4 T, f t) ≤ 21 := by
  obtain ⟨p,hp⟩ := exists_best
  have ht := hn.positive
  have hs : Ioc (4:ℝ) T ⊆ Ioc 0 T := Ioc_subset_Ioc_left (by norm_num)
  have hs' : Ioc (4:ℝ) T ⊆ Ioi 4 := Ioc_subset_Ioi_self
  obtain ⟨hl,hu⟩ := hn.full_budget hp (by linarith only [hT])
  have he := (setIntegral_mono_set hl (hn.loss_nonnegative _)
    (Eventually.of_forall hs)).trans hu
  obtain ⟨ha,hb⟩ := energy_budget hp T
  have hp' := (setIntegral_mono_set ha (ae_of_all _ fun _ ↦ sq_nonneg _)
    (Eventually.of_forall hs)).trans hb
  obtain ⟨hc,hd⟩ := power_tail 4 (show (0:ℝ) < 4 by norm_num)
  have hr := (setIntegral_mono_set hc (ae_of_all _ fun _ ↦ by positivity)
    (Eventually.of_forall hs')).trans_eq hd
  have hg : IntegrableOn (fun _ ↦ 4/T) (Ioc (4:ℝ) T) :=
    integrableOn_const (by rw [Real.volume_Ioc];finiteness)
  have hk := (hl.mono_set hs).const_mul T
  have hm := (ha.mono_set hs).div_const 4
  have hj := hc.mono_set hs'
  have hh := setIntegral_mono_on hi (((hm.add hj).add hg).add hk) measurableSet_Ioc
    (fun t h ↦ (hf t h).trans (phase_majorant hn hp (hs h)))
  rw [integral_add' ((hm.add hj).add hg) hk,integral_add' (hm.add hj) hg,
    integral_add' hm hj,integral_div,integral_const_mul,setIntegral_const,volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr hT),smul_eq_mul] at hh
  have hy := mul_le_mul_of_nonneg_left he ht.le
  rw [mul_div_cancel₀ _ ht.ne'] at hy
  have hx : (T-4)*(4/T) ≤ 4 := by rw [← mul_div_assoc,div_le_iff₀ ht];linarith
  linarith only [hx,hy,hp',hr,hh]

end Cutoff

end MathPapers.FiniteBandFourierOptimization
