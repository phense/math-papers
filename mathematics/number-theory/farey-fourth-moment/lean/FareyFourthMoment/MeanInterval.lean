-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.CauchyMean
import Mathlib.Tactic

/-!
# Pass from the Cauchy distribution to ordinary vertical integrals
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment.Prefix
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

def firstConst (σ : ℝ) := 2*Real.pi*(1+4*constant σ)

theorem firstConst_pos (σ : ℝ) : 0 < firstConst σ := by
  have hc := constant_nonneg σ
  unfold firstConst
  positivity

private theorem density_lower {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc (-T) T) :
    1 ≤ 2*Real.pi*T*cauchyPDFReal 0 ⟨T,hT.le⟩ t := by
  have hp := Real.pi_pos
  have hd : 0 < t^2+T^2 := by positivity
  have hh : t^2 ≤ T^2 := sq_le_sq' ht.1 ht.2
  change 1 ≤ 2*Real.pi*T*(Real.pi⁻¹*T*((t-0)^2+T^2)⁻¹)
  rw [sub_zero]
  field_simp
  nlinarith

variable {a : ℕ → ℝ} {N : ℕ} {σ B T : ℝ}

theorem Bound.mean_interval (h : Bound a N B) (hs : 1/2 < σ) (hs' : σ ≤ 1) (ht : 1 ≤ T) :
    (∫ t in Icc (-T) T, ‖poly a N (line σ t)‖) ≤ firstConst σ * Real.sqrt B * T := by
  have ht0 := zero_lt_one.trans_le ht
  let R : ℝ≥0 := ⟨T,ht0.le⟩
  have hr : 1 ≤ R := by exact_mod_cast ht
  have hr0 := (zero_lt_one.trans_le hr).ne'
  let u := fun t ↦ ‖poly a N (line σ t)‖
  let d := fun t ↦ cauchyPDFReal 0 R t * (B + u t ^ 2)
  have hc : Continuous u := (poly_cont a N σ).norm
  have hb := h.pos
  have hi : Integrable (fun t ↦ B + u t ^ 2) (cauchyMeasure 0 R) :=
    (integrable_const B).add (h.square_integrable (by linarith) R)
  have hd : Integrable d :=
    (TauCeti.Probability.integrable_cauchyMeasure_iff 0 hr0).mp hi
  have hm : (∫ t, d t) ≤ B*(1+4*constant σ) := by
    have hh := h.cauchy_mean hs hs' hr
    rw [show (∫ t, d t) = (∫ t, B + u t ^ 2 ∂cauchyMeasure 0 R) from
      (TauCeti.Probability.integral_cauchyMeasure_eq 0 hr0 (fun t ↦ B + u t ^ 2)).symm,
      integral_add (integrable_const B) (h.square_integrable (by linarith) R),
      integral_const,probReal_univ,one_smul]
    linarith
  have hl : (∫ t in Icc (-T) T, Real.sqrt B * u t) ≤
      ∫ t in Icc (-T) T, 2*Real.pi*T*d t := by
    refine setIntegral_mono_on (hc.integrableOn_Icc.const_mul _)
      (hd.integrableOn.const_mul _) measurableSet_Icc ?_
    intro t hmem
    have he := density_lower ht0 hmem
    have hu : Real.sqrt B * u t ≤ B + u t ^ 2 := by
      nlinarith only [Real.sq_sqrt hb.le,sq_nonneg (Real.sqrt B-u t),sq_nonneg (u t),hb]
    unfold d
    rw [← mul_assoc]
    exact hu.trans (le_mul_of_one_le_left (by positivity) he)
  rw [integral_const_mul,integral_const_mul] at hl
  have hn : (∫ t in Icc (-T) T, d t) ≤ B*(1+4*constant σ) := by
    refine (setIntegral_le_integral hd (Filter.Eventually.of_forall fun t ↦ ?_)).trans hm
    exact mul_nonneg (cauchyPDF_pos _ hr0 _).le (by positivity)
  rw [← mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr hb)]
  refine hl.trans ((mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq ?_)
  unfold firstConst
  rw [show Real.sqrt B * (2*Real.pi*(1+4*constant σ) * Real.sqrt B * T) =
    2*Real.pi*T*((Real.sqrt B)^2*(1+4*constant σ)) by ring,Real.sq_sqrt hb.le]

end FareyFourthMoment.Prefix
