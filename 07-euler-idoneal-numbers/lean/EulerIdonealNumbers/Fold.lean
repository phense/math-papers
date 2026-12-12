module

public import EulerIdonealNumbers.Mellin
import Mathlib.Tactic.Linarith

/-!
# Folding a self-dual Mellin integral at the center

For a weight-one functional equation of sign +1, the two halves of the
modified Mellin integral contribute equally at s = 1/2.
-/

@[expose] public section

namespace MathPapers.EulerIdonealNumbers.Central

open MeasureTheory Set Complex
noncomputable section

def tailOne (f : ℝ → ℂ) := (Ioi (1:ℝ)).indicator f

private theorem mellin_tail (f : ℝ → ℂ) (s : ℂ) :
    mellin (tailOne f) s = ∫ x in Ioi (1:ℝ), (x:ℂ) ^ (s-1) * f x := by
  simp only [mellin, tailOne, ← indicator_smul]
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]
  simp only [smul_eq_mul]

private theorem split_modif (P : WeakFEPair ℂ) (hk : P.k = 1) (he : P.ε = 1)
    (hg : P.g = P.f) (hc : P.g₀ = P.f₀) {x : ℝ} (hx : 0 < x) :
    P.f_modif x = tailOne P.f_modif x + (x:ℂ) ^ (-(1:ℂ)) • tailOne P.f_modif x⁻¹ := by
  rw [cpow_neg_one]
  rcases lt_trichotomy x 1 with h | h | h
  · have hi : 1 < x⁻¹ := one_lt_inv₀ hx |>.mpr h
    have hfe := P.hf_modif_FE x hx
    have hfg : P.g_modif x = P.f_modif x := by simp [WeakFEPair.g_modif, WeakFEPair.f_modif,
      hg,hc,he]
    rw [hfg, hk, he, Real.rpow_one, one_mul, one_div] at hfe
    rw [tailOne, indicator_of_notMem (notMem_Ioi.mpr h.le), indicator_of_mem
      (show x⁻¹ ∈ Ioi (1:ℝ) from hi), hfe, zero_add, inv_smul_smul₀ (ofReal_ne_zero.mpr hx.ne')]
  · subst x
    simp [tailOne, WeakFEPair.f_modif]
  · have hi : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
    rw [tailOne, indicator_of_mem (show x ∈ Ioi (1:ℝ) from h), indicator_of_notMem
      (notMem_Ioi.mpr hi.le), smul_zero, add_zero]

private theorem tail_converges (P : WeakFEPair ℂ) (s : ℂ) :
    MellinConvergent (tailOne P.f_modif) s := by
  have hm : MellinConvergent P.f_modif s :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  unfold MellinConvergent tailOne
  simp only [← indicator_smul]
  exact (integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet).mpr
    (IntegrableOn.mono_set hm inter_subset_right)

private theorem folded (P : WeakFEPair ℂ) (hk : P.k = 1) (he : P.ε = 1)
    (hg : P.g = P.f) (hc : P.g₀ = P.f₀) (s : ℂ) :
    P.Λ₀ s = mellin (tailOne P.f_modif) s + mellin (tailOne P.f_modif) (1-s) := by
  let h := tailOne P.f_modif
  let g (x : ℝ) := (x : ℂ) ^ (-(1:ℂ)) • h x⁻¹
  have hm : MellinConvergent P.f_modif s :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  have hh : MellinConvergent h s := tail_converges P s
  have hsum (x : ℝ) (hx : 0 < x) : P.f_modif x = h x + g x := split_modif P hk he hg hc hx
  have h₂ : MellinConvergent g s := by
    refine (hasMellin_sub hm hh).1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [hsum x hx, add_sub_cancel_left]
  have hi : mellin g s = mellin h (1-s) := by
    unfold g
    rw [mellin_cpow_smul (fun t ↦ h t⁻¹) _ (-1), mellin_comp_inv]
    ring_nf
  rw [← hi, ← (hasMellin_add hh h₂).2]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ congrArg _ (hsum x hx)

private theorem powers {x : ℝ} (hx : 0 < x) (t : ℝ) :
    2 * x ^ ((1:ℝ)/2 - 1) ≤ x ^ (t-1) + x ^ (1-t-1) := by
  have h := add_le_add (Real.add_one_le_exp (Real.log x * (t-1/2)))
    (Real.add_one_le_exp (Real.log x * (1/2-t)))
  have he : 2 ≤ x ^ (t-1/2) + x ^ (1/2-t) := by
    rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx]
    linarith
  have h' := mul_le_mul_of_nonneg_right he
    (Real.rpow_nonneg hx.le ((1:ℝ)/2 - 1))
  rwa [add_mul, ← Real.rpow_add hx, ← Real.rpow_add hx,
    show t-1/2+(1/2-1) = t-1 by ring, show 1/2-t+(1/2-1) = 1-t-1 by ring] at h'

theorem center_min (K : Type) [Field K] [NumberField K] (b : ℝ)
    (P : WeakFEPair ℂ) (hk : P.k = 1) (he : P.ε = 1) (hg : P.g = P.f) (hc : P.g₀ = P.f₀)
    (ha : (fun x ↦ P.f x - P.f₀) =ᵐ[volume.restrict (Ioi 0)] traceSum K b) (t : ℝ) :
    (P.Λ₀ (1/2)).re ≤ (P.Λ₀ t).re := by
  let f (s x : ℝ) := (x : ℂ) ^ ((s:ℂ)-1) • tailOne P.f_modif x
  have hi (s : ℝ) : Integrable (f s) (volume.restrict (Ioi 0)) := tail_converges P s
  have hr (s : ℝ) : (mellin (tailOne P.f_modif) s).re =
      ∫ x in Ioi (0:ℝ), (f s x).re := (integral_re (hi s)).symm
  have hir (s : ℝ) : Integrable (fun x ↦ (f s x).re) (volume.restrict (Ioi 0)) := (hi s).re
  rw [folded P hk he hg hc, folded P hk he hg hc, sub_half, ← ofReal_one,
    ← ofReal_ofNat, ← ofReal_div, ← ofReal_sub, add_re, add_re, hr, hr, hr, ← integral_add
    (hir _) (hir _), ← integral_add (hir _) (hir _)]
  apply integral_mono_ae ((hir _).add (hir _)) ((hir _).add (hir _))
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ha] with x hx h
  have hx' : 0 < x := hx
  have hp : 0 ≤ (tailOne P.f_modif x).re := by
    by_cases h1 : 1 < x
    · simp only [tailOne, indicator_of_mem (show x ∈ Ioi (1:ℝ) from h1)]
      rw [show P.f_modif x = P.f x - P.f₀ by simp [WeakFEPair.f_modif,h1,not_lt.mpr h1.le],
        show P.f x - P.f₀ = traceSum K b x from h]
      simp only [traceSum,mul_re,ofReal_re,im_ofNat,re_ofNat,zero_mul,sub_zero]
      exact mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
    · simp [tailOne,h1]
  have hf (s : ℝ) : (f s x).re = x ^ (s-1) * (tailOne P.f_modif x).re := by
    simp only [f,smul_eq_mul,← ofReal_one,← ofReal_sub,← ofReal_cpow hx'.le,re_ofReal_mul]
  simp only [Pi.add_apply, hf, ← add_mul, ← two_mul]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (powers hx' t) hp

theorem fold_half (P : WeakFEPair ℂ) (hk : P.k = 1) (he : P.ε = 1)
    (hg : P.g = P.f) (hc : P.g₀ = P.f₀) :
    P.Λ (1/2) = 2 * mellin (tailOne (fun x ↦ P.f x - P.f₀)) (1/2) - 4 * P.f₀ := by
  let h := tailOne P.f_modif
  have hv : P.Λ₀ (1/2) = 2 * mellin h (1/2) := by
    rw [folded P hk he hg hc, sub_half, two_mul]
  have ht : h = tailOne (fun x ↦ P.f x - P.f₀) := by
    funext x
    by_cases hx : 1 < x
    · simp [h,tailOne,WeakFEPair.f_modif,hx,not_lt.mpr hx.le]
    · simp [h,tailOne,hx]
  rw [WeakFEPair.Λ, hv, ht, he, hk, hc, ofReal_one, smul_eq_mul, smul_eq_mul]
  ring

theorem traceSum_tail (K : Type) [Field K] [NumberField K] (b : ℝ) :
    mellin (tailOne (traceSum K b)) (1/2) = 4 * ↑(∫ u in Ioi 1, idealSum K b u) := by
  have h := mellin_comp_rpow (tailOne (traceSum K b)) 1 2
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2), real_smul, ofReal_inv, ofReal_ofNat] at h
  have hu : mellin (fun t : ℝ ↦ tailOne (traceSum K b) (t ^ (2:ℝ))) 1 =
      mellin (tailOne fun t ↦ 2 * (idealSum K b t : ℂ)) 1 := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    have hh : 1 < t ^ (2:ℕ) ↔ 1 < t := by constructor <;> intro hx <;> nlinarith
    simp [tailOne,indicator,traceSum,hh,Real.sqrt_sq ht'.le]
  rw [hu, mellin_tail] at h
  simp only [sub_self, cpow_zero, one_mul, integral_const_mul, integral_complex_ofReal] at h
  linear_combination -2 * h

theorem folded_trace (K : Type) [Field K] [NumberField K] (b : ℝ)
    (P : WeakFEPair ℂ) (hk : P.k = 1) (he : P.ε = 1) (hg : P.g = P.f) (hc : P.g₀ = P.f₀)
    (ha : (fun x ↦ P.f x - P.f₀) =ᵐ[volume.restrict (Ioi 0)] traceSum K b) :
    P.Λ (1/2) = 8 * ↑(∫ u in Ioi 1, idealSum K b u) - 4 * P.f₀ := by
  have ht : mellin (tailOne (fun x ↦ P.f x - P.f₀)) (1/2) =
      mellin (tailOne (traceSum K b)) (1/2) := by
    rw [mellin_tail, mellin_tail]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi zero_le_one) ha]
      with x hx
    rw [show P.f x - P.f₀ = traceSum K b x from hx]
  rw [fold_half P hk he hg hc, ht, traceSum_tail]
  ring

end
end MathPapers.EulerIdonealNumbers.Central
