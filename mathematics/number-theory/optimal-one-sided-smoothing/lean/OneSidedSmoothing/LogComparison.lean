module

public import OneSidedSmoothing.Cost
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# An elementary integral for the quadratic comparison function
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace LogModulus

def quadraticLog (a t : ℝ) := log (1+(a*t)^2) / 2 / t^2

def cauchySlice (s t : ℝ) := s * (1+(s*t)^2)⁻¹

variable {a s t : ℝ}

theorem slice_mass (hs : 0 < s) : IntegrableOn (cauchySlice s) (Ioi 0) ∧
    (∫ t in Ioi 0, cauchySlice s t) = π/2 := by
  let g (x : ℝ) := (1+x^2)⁻¹
  have hi : IntegrableOn (fun t ↦ g (s*t)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff _ _ hs]; exact integrable_inv_one_add_sq.integrableOn
  refine ⟨hi.const_mul _,?_⟩
  unfold cauchySlice
  rw [integral_const_mul,integral_comp_mul_left_Ioi g 0 hs,mul_zero,smul_eq_mul,mul_inv_cancel_left₀
    hs.ne']
  simp [g,integral_Ioi_inv_one_add_sq]

theorem slice_integral (ha : 0 < a) (ht : 0 < t) :
    (∫ s in Ioc 0 a, cauchySlice s t) = quadraticLog a t := by
  have hd (s : ℝ) : HasDerivAt (fun x ↦ quadraticLog x t) (cauchySlice s t) s := by
    have hh := (((((hasDerivAt_id' s).mul_const t).pow 2).const_add 1).log
      (show 1+(s*t)^2 ≠ 0 by positivity)).div_const 2
    convert hh.div_const (t^2) using 1
    · rfl
    unfold cauchySlice
    norm_num
    field_simp
  have hc : Continuous (fun s ↦ cauchySlice s t) := by
    unfold cauchySlice; fun_prop (disch := (intro; positivity))
  rw [← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hd s) (hc.intervalIntegrable _ _)]
  simp [quadraticLog]

theorem quadratic_integral (ha : 0 < a) :
    IntegrableOn (quadraticLog a) (Ioi 0) ∧
    (∫ t in Ioi 0, quadraticLog a t) = a * (π/2) := by
  have hi : Integrable (Function.uncurry cauchySlice)
      ((volume.restrict (Ioc 0 a)).prod (volume.restrict (Ioi (0:ℝ)))) := by
    refine (integrable_prod_iff ?_).mpr ⟨?_,?_⟩
    · apply Measurable.aestronglyMeasurable
      unfold Function.uncurry cauchySlice
      fun_prop
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ (slice_mass hs.1).1
    · refine (integrableOn_const (C := π/2) (by simp [volume_Ioc])).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hn (t : ℝ) : 0 ≤ cauchySlice s t :=
        mul_nonneg hs.1.le (by positivity)
      simp only [Function.uncurry,Real.norm_of_nonneg (hn _),(slice_mass hs.1).2]
  have he : (fun t ↦ ∫ s in Ioc 0 a, cauchySlice s t) =ᵐ[volume.restrict (Ioi 0)]
      quadraticLog a := (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ slice_integral ha ht
  refine ⟨hi.integral_prod_right.congr he,?_⟩
  rw [← integral_congr_ae he,← integral_integral_swap hi,setIntegral_congr_fun measurableSet_Ioc
    (show EqOn (fun s ↦ ∫ t in Ioi 0, cauchySlice s t) (fun _ ↦ π/2) (Ioc 0 a)
      from fun _ hs ↦ (slice_mass hs.1).2),setIntegral_const,smul_eq_mul,volume_real_Ioc,
    sub_zero,max_eq_left ha.le]

end LogModulus

end MathPapers.OneSidedSmoothing
