module

public import OneSidedSmoothing.Endpoints
public import OneSidedSmoothing.SmoothDistance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fourier inversion at the jump of the survival density
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

variable {p f : ℝ → ℝ}

/-- Inversion of the continuous even extension fixes the half-jump
normalization. There is no assumption that the full transform is in L¹. -/
theorem fourier_trace (hf : Integrable f) (hr : Integrable (fun t ↦ (hat f t).re))
    {g : ℝ → ℝ} (hg : ContinuousAt g 0) (he : g =ᵐ[volume] (fun x ↦ f x + f (-x))) :
    (∫ t, (hat f t).re) = π * g 0 := by
  have hi : Integrable g := (hf.add hf.comp_neg).congr he.symm
  have hh (t : ℝ) : hat g t = ((2*(hat f t).re : ℝ) : ℂ) := by
    have hu : (∫ x, wave t x * (f (-x) : ℂ)) = conj (hat f t) := by
      rw [← hat_neg,hat,← integral_neg_eq_self (fun x ↦ wave (-t) x * (f x : ℂ)) volume]
      simp only [wave_flip,neg_neg]
    rw [hat_congr he]
    simp only [hat,Complex.ofReal_add,mul_add]
    have ha : Integrable (fun x ↦ wave t x * (f x : ℂ)) := integrable_wave_mul hf.ofReal t
    have hb : Integrable (fun x ↦ wave t x * (f (-x) : ℂ)) :=
      integrable_wave_mul hf.comp_neg.ofReal t
    rw [integral_add ha hb,hu]
    change hat f t + conj (hat f t) = ((2*(hat f t).re : ℝ) : ℂ)
    apply Complex.ext <;> simp
    ring
  have hj : Integrable (hat g) := by
    rw [show hat g = (fun t ↦ ((2*(hat f t).re : ℝ) : ℂ)) from funext hh]
    exact (hr.const_mul 2).ofReal
  have ht := back_zero hj
  rw [back_hat hi hj hg] at ht
  simp only [hh,Complex.ofReal_re,integral_const_mul] at ht
  linarith

/-- The even extension with its continuous value at zero. -/
def evenSmooth (p : ℝ → ℝ) (x : ℝ) :=
  (1 - ∫ y in (0 : ℝ)..|x|, p y) / first p

theorem Window.even_continuous (hp : Window p) : Continuous (evenSmooth p) := by
  have hc := intervalIntegral.continuous_primitive (μ := volume) (f := p)
    (fun _ _ ↦ hp.l1.intervalIntegrable) 0
  exact (continuous_const.sub (hc.comp continuous_abs)).div_const _

theorem Window.mass_split (hp : Window p) {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in (0 : ℝ)..x, p y) + (∫ y in Ioi x, p y) = 1 := by
  rw [intervalIntegral.integral_of_le hx, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi hp.l1.integrableOn hp.l1.integrableOn,Ioc_union_Ioi_eq_Ioi hx]
  rw [← integral_indicator measurableSet_Ioi]
  have he : (Ioi (0 : ℝ)).indicator p = p := by
    ext y
    by_cases h : y ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h,hp.off y (fun hy ↦ h hy.1)]
  rw [he,hp.mass]

theorem Window.even_positive (hp : Window p) {x : ℝ} (hx : 0 < x) :
    evenSmooth p x = smooth p x := by
  rw [evenSmooth, abs_of_pos hx,smooth,hp.survival_formula _ hx,
    sub_eq_iff_eq_add'.mpr (hp.mass_split hx.le).symm]

theorem Window.even_eq (hp : Window p) :
    evenSmooth p =ᵐ[volume] (fun x ↦ smooth p x + smooth p (-x)) := by
  filter_upwards [ae_ne_zero] with x hx
  rcases hx.lt_or_gt with h | h
  · rw [hp.smooth_window.off x (fun hr ↦ h.not_gt hr.1), zero_add,
      ← hp.even_positive (neg_pos.mpr h)]
    simp [evenSmooth]
  · rw [hp.smooth_window.off (-x) (fun hr ↦ (neg_nonpos.mpr h.le).not_gt hr.1),
      add_zero,hp.even_positive h]

end MathPapers.OneSidedSmoothing
