module

public import OneSidedSmoothing.Square

/-!
# Weak angular Fourier inversion in real L²
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Regularity

variable {F : ℝ → ℂ}

/-- First invert in the Plancherel convention. -/
theorem inverse_pair (hi : MemLp F 2) :
    ∃ r : ℝ → ℝ, MemLp r 2 ∧ ∀ {f : ℝ → ℝ}, Both f →
      (∫ t, (F t * conj (𝓕 (fun x ↦ (f x:ℂ)) t)).re) = ∫ x, r x * f x := by
  let v : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ (hi.toLp F)
  have hv : 𝓕 v = hi.toLp F := (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply _
  refine ⟨fun x ↦ (v x).re,(Lp.memLp v).re,?_⟩
  intro f hf
  have hf' : MemLp (fun x ↦ (f x:ℂ)) 2 := hf.l2.ofReal
  have ht := Lp.inner_fourier_eq (hf'.toLp _) v
  rw [hv,L2.inner_def,L2.inner_def] at ht
  have hk : Integrable (fun t ↦ F t * conj (𝓕 (fun x ↦ (f x:ℂ)) t)) :=
    hi.integrable_mul (hf.l1.ofReal.memLp_fourier_two hf').star
  have hl : Integrable (fun x ↦ v x * (f x:ℂ)) := (Lp.memLp v).integrable_mul hf'
  have he : (∫ t, F t * conj (𝓕 (fun x ↦ (f x:ℂ)) t)) = ∫ x, v x * (f x:ℂ) := by
    refine Eq.trans ?_ (ht.trans ?_)
    · refine integral_congr_ae ?_
      filter_upwards [hi.coeFn_toLp,hf.l1.ofReal.coeFn_fourier_toLp hf'] with t ht' hu
      rw [RCLike.inner_apply,ht',hu]
    · refine integral_congr_ae ?_
      filter_upwards [hf'.coeFn_toLp] with x hx
      rw [RCLike.inner_apply,hx,Complex.conj_ofReal]
  refine Eq.trans (integral_re hk) ?_
  rw [he]
  refine Eq.trans (integral_re hl).symm ?_
  exact integral_congr_ae (ae_of_all _ fun x ↦ Complex.re_mul_ofReal _ _)

theorem angular_pair (hm : Measurable F) (hi : MemLp F 2) :
    ∃ r : ℝ → ℝ, MemLp r 2 ∧ ∀ {f : ℝ → ℝ}, Both f →
      (∫ t, (F t * conj (hat f t)).re) = 2*π * ∫ x, r x * f x := by
  have hn : -(2*π) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hh : MemLp (fun x ↦ F (-(2*π)*x)) 2 := by
    rw [memLp_two_iff_integrable_sq_norm (by apply Measurable.aestronglyMeasurable; fun_prop)]
    exact (integrable_comp_mul_left_iff _ hn).mpr hi.norm.integrable_sq
  obtain ⟨r,hr,he⟩ := inverse_pair hh
  refine ⟨r,hr,?_⟩
  intro f hf
  have hk := Measure.integral_comp_mul_left (fun t ↦ (F t * conj (hat f t)).re) (-(2*π))
  have hs (x : ℝ) : hat f (-(2*π)*x) = 𝓕 (fun y ↦ (f y:ℂ)) x := by
    rw [neg_mul,← mul_neg,hat_rescale,Real.fourierInv_eq_fourier_neg,neg_neg]
  simp only [hs,he hf,abs_inv,abs_neg,abs_of_pos (by positivity : 0 < 2*π),smul_eq_mul] at hk
  rw [hk,mul_inv_cancel_left₀ (by positivity : 2*π ≠ 0)]

end Regularity

end MathPapers.OneSidedSmoothing
