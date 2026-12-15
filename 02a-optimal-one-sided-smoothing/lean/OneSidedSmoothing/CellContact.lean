module

public import OneSidedSmoothing.GreenTest
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Reading the primitive of a contact equation across integer jumps
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Entire

open Regularity Response

variable {p q f : ℝ → ℝ} {F G A : Spectrum} {x : ℝ}

/-- The restriction of the inverse transform to the open cell equals -p/2. -/
def Readout (F : Spectrum) (p : ℝ → ℝ) : Prop :=
  ∀ {f : ℝ → ℝ}, Cell f →
    (∫ t, (F t * conj (hat f t)).re) = -π * ∫ x, p x * f x

/-- At order zero the constant in the contact equation is immaterial. -/
def Contact (F : Spectrum) (p : ℝ → ℝ) : Prop :=
  ∀ {f : ℝ → ℝ}, Cell f → (∫ x, f x) = 0 →
    (∫ t, (F t * conj (hat f t)).re) = -π * ∫ x, p x * f x

theorem Readout.contact (h : Readout F p) : Contact F p := fun hf _ ↦ h hf

theorem initial_contact (hp : Best p) : Contact (errorTerm p) p := by
  intro f hf hz
  have he (t : ℝ) : (errorTerm p t * conj (hat f t)).re =
      (conj (errorTerm p t) * hat f t).re := by
    simp [Complex.mul_re]
  have hk : (fun y ↦ back (errorTerm p) y * f y) =ᵐ[volume]
      (fun y ↦ level p * f y - 2⁻¹*(p y*f y)) := by
    filter_upwards [hp.contact] with y hy
    by_cases h : y ∈ Ioo (0:ℝ) 1
    · have hh := hy h
      rw [potential,rest] at hh
      linear_combination f y * hh
    simp [hf.off y h]
  have hu : Integrable (fun y ↦ p y*f y) := hp.1.l2.integrable_mul hf.l2
  simp_rw [he]
  rw [hat_pair hp.1.error_integrable hf.l1,integral_congr_ae hk,
    integral_sub (hf.l1.const_mul _) (hu.const_mul _),
    integral_const_mul,integral_const_mul,hz]
  ring

def anchor (p q : ℝ → ℝ) (x : ℝ) :=
  ((∫ t, p t) - primitive2 q 1) + ∫ t in (0:ℝ)..x, q t

theorem anchor_continuous (p : ℝ → ℝ) (hq : Cell q) : Continuous (anchor p q) :=
  continuous_const.add (intervalIntegral.continuous_primitive (interval_of_square hq.l2) _)

theorem tent_identity (hp : Cell p) (hF : Contact F p) (hG : Readout G q)
    (hi : MemLp G 2) (ha : Boundary A) (he : jet F = G+A)
    (hx : x ∈ Ioc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..x, p t) - x*(∫ t, p t) = -greenIntegral q x := by
  have hh (t : ℝ) : (F t * conj (hat (tangentBox x) t)).re =
      -((G t * conj (hat (green x) t)).re+(A t * conj (hat (green x) t)).re) := by
    have hu := congrFun he t
    rw [← tangentBox_transform hx.1]
    have h : F t * conj (jet (hat (green x)) t) =
        -(G t * conj (hat (green x) t)+A t * conj (hat (green x) t)) := by
      rw [← add_mul,← Pi.add_apply,← hu,jet,jet,map_mul,map_mul,Complex.conj_ofReal,
        map_neg,Complex.conj_I]
      ring
    rw [h,Complex.neg_re,Complex.add_re]
  have hf := hF (tangentBox_cell hx) (tangentBox_zero hx.1)
  have hg : Cell (green x) := ⟨green_both hx.1,green_off hx⟩
  have hu : Integrable (fun t ↦ G t * conj (hat (green x) t)) :=
    hi.integrable_mul hg.hat_two.star
  have hu' : Integrable (fun t ↦ (G t * conj (hat (green x) t)).re) := hu.re
  obtain ⟨hj,hz⟩ := ha.tent hx
  simp_rw [hh] at hf
  rw [integral_neg,integral_add hu' hj,hz,add_zero,hG hg,tangentBox_test hp hx.1] at hf
  unfold greenIntegral
  apply mul_left_cancel₀ (ne_of_gt Real.pi_pos)
  linarith only [hf]

theorem anchor_primitive (hp : Cell p) (hq : Cell q) (hF : Contact F p) (hG : Readout G q)
    (hi : MemLp G 2) (ha : Boundary A) (he : jet F = G+A)
    (hx : x ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..x, p t) = ∫ t in (0:ℝ)..x, anchor p q t := by
  rcases hx.1.eq_or_lt with rfl|hx'
  · simp
  have hh := tent_identity hp hF hG hi ha he ⟨hx',hx.2⟩
  rw [green_primitive hq.l2 hx] at hh
  unfold anchor
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((intervalIntegral.continuous_primitive (interval_of_square hq.l2) _).intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul]
  unfold primitive2 at *
  linarith only [hh]

theorem anchor_ae (hp : Cell p) (hq : Cell q) (hF : Contact F p) (hG : Readout G q)
    (hi : MemLp G 2) (ha : Boundary A) (he : jet F = G+A) :
    ∀ᵐ t, t ∈ Ioo (0:ℝ) 1 → p t = anchor p q t := by
  have hc := anchor_continuous p hq
  filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral (interval_of_square hp.l2 0 1)] with t ht ht'
  have hm := ht (by rw [uIcc_of_le zero_le_one]; exact ⟨ht'.1.le,ht'.2.le⟩) 0 left_mem_uIcc
  have hh := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine (hm.congr_of_eventuallyEq ?_).unique hh
  filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with z hz
  exact (anchor_primitive hp hq hF hG hi ha he ⟨hz.1.le,hz.2.le⟩).symm

end Entire

end MathPapers.OneSidedSmoothing
