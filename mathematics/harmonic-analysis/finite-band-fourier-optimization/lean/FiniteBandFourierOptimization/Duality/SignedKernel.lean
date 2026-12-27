-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.SignedKernel. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Duality.DirichletModes

/-!
# One-sided signed kernels with contractive compact Fourier transform
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Plane

open Response (slide slide_hat)

structure SignedKernel (f : ℝ → ℝ) (T : ℝ) : Prop extends UnitMass f where
  sign : ∀ y, 0 ≤ y*f y
  norm : ∀ t, ‖hat f t‖ ≤ 1
  support : ∀ t, T ≤ |t| → hat f t = 0

variable {f g : ℝ → ℝ} {a d T r : ℝ}

theorem UnitMass.translate (h : UnitMass f) (a : ℝ) : UnitMass (slide a f) := by
  refine ⟨h.l1.comp_sub_right _,?_,?_⟩
  · have hh (x : ℝ) : x*slide a f x = (x-a)*f (x-a)+a*f (x-a) := by
      unfold slide;ring
    simp only [hh]
    exact (h.moment.add (h.l1.const_mul a)).comp_sub_right a
  · rw [← integral_add_right_eq_self _ a]
    simp only [slide,add_sub_cancel_right,h.mass]

theorem UnitMass.shift (h : UnitMass f) (a : ℝ) : first (slide a f) = a+first f := by
  rw [first,← integral_add_right_eq_self _ a]
  simp only [slide,add_sub_cancel_right,add_mul]
  rw [integral_add h.moment (h.l1.const_mul _),integral_const_mul,h.mass,mul_one,add_comm]
  rfl

theorem SignedKernel.scale (h : SignedKernel f T) (hr : 0 < r) :
    SignedKernel (stretch r f) (T/r) := by
  have hn := inv_ne_zero hr.ne'
  refine ⟨⟨((integrable_comp_mul_left_iff _ hn).mpr h.l1).const_mul _,?_,
    (stretch_mass hr f).trans h.mass⟩,?_,?_,?_⟩
  · simp only [stretch,← mul_assoc,mul_comm _ r⁻¹]
    exact (integrable_comp_mul_left_iff _ hn).mpr h.moment
  · intro y
    rw [stretch,← mul_assoc,mul_comm _ r⁻¹]
    exact h.sign _
  · intro t
    rw [hat_stretch hr]
    exact h.norm _
  intro t ht
  rw [hat_stretch hr]
  apply h.support
  rwa [abs_mul,abs_of_pos hr,mul_comm,← div_le_iff₀ hr]

theorem scaled_first (f : ℝ → ℝ) (hr : 0 < r) : first (stretch r f) = r*first f := by
  simp only [first,stretch,← mul_assoc,mul_comm _ r⁻¹]
  rw [Measure.integral_comp_mul_left (fun x ↦ x*f x) r⁻¹, inv_inv,abs_of_pos hr,smul_eq_mul]

theorem Modes.signed (w : Modes f g d) : SignedKernel (slide d (mixer f d)) 1 := by
  refine ⟨w.unit.translate _,?_,?_,?_⟩
  · intro y
    have hh : y*slide d (mixer f d) y = y^2/d*base f (y-d) := by
      rw [slide,mixer,Pi.add_apply,oddPart]
      field_simp [w.pos.ne']
      ring
    rw [hh]
    exact mul_nonneg (div_nonneg (sq_nonneg _) w.pos.le) (base_nonneg _ _)
  · intro t
    rw [slide_hat,norm_mul,wave_norm,one_mul]
    exact w.contractive t
  intro t ht
  rw [slide_hat,w.cutoff ht,mul_zero]

def standard (T : ℝ) := stretch T⁻¹ (slide π (mixer ground π))

theorem standard_kernel (hT : 0 < T) : SignedKernel (standard T) T := by
  simpa only [standard,div_inv_eq_mul,one_mul] using dirichlet_modes.signed.scale (inv_pos.mpr hT)

theorem standard_first (hT : 0 < T) : first (standard T) = 2*π/T := by
  rw [standard,scaled_first _ (inv_pos.mpr hT),dirichlet_modes.unit.shift,dirichlet_modes.moment]
  ring

theorem SignedKernel.chord (h : SignedKernel f T) (t : ℝ) :
    ‖hat f t-1‖ ≤ |t| * first f := by
  have hh : (∫ x, (f x : ℂ)) = 1 := by
    exact (integral_ofReal (𝕜 := ℂ)).trans (by rw [h.mass];rfl)
  have hi : Integrable (fun x ↦ (f x:ℂ)) := h.l1.ofReal
  rw [hat,← hh,← integral_sub (integrable_wave_mul hi t) hi,first,
    ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono ((integrable_wave_mul hi t).sub hi).norm
      (h.moment.const_mul _) (fun x ↦ ?_))
  change ‖wave t x*(f x : ℂ)-f x‖ ≤ |t| * (x*f x)
  rw [← sub_one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,← abs_of_nonneg (h.sign x),
    abs_mul,← mul_assoc,← abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [wave,mul_comm _ Complex.I,← Complex.ofReal_mul,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

end Plane

end MathPapers.FiniteBandFourierOptimization
