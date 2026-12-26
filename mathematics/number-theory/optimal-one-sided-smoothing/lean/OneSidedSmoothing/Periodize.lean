module

public import OneSidedSmoothing.Aliases
public import OneSidedSmoothing.Reflection

/-!
# Periodization of the integrable difference of two costs
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


theorem bands_sum {f : ℝ → ℝ} (hf : Integrable f) :
    HasSum (fun k : ℤ ↦ ∫ t in Ioc (-π) π, f (freq t k)) (∫ t, f t) := by
  let g (x : ℝ) := f (2*π*x-π)
  have he : Integrable g :=
    (integrable_comp_mul_left_iff _ (by positivity : 2*π ≠ 0)).mpr (hf.comp_sub_right π)
  have hj : (∫ x, g x) = (2*π)⁻¹ * ∫ t, f t := by
    unfold g
    rw [Measure.integral_comp_mul_left (fun x ↦ f (x-π)), integral_sub_right_eq_self,
      smul_eq_mul,abs_of_pos (by positivity)]
  have hs := he.hasSum_intervalIntegral_comp_add_int.mul_left (2*π)
  rw [hj,mul_inv_cancel_left₀ (by positivity : 2*π ≠ 0)] at hs
  refine (Equiv.neg ℤ).hasSum_iff.mp ?_
  convert hs using 1
  funext k
  change (∫ t in Ioc (-π) π, f (freq t (-k))) = _
  rw [← intervalIntegral.integral_of_le (neg_le_self pi_pos.le)]
  have hk (x : ℝ) : g (x+(k:ℝ)) = f (freq (2*π*x+(-π)) (-k)) := by
    unfold g freq
    push_cast
    ring_nf
  simp only [hk]
  rw [intervalIntegral.integral_comp_mul_add (fun t ↦ f (freq t (-k)))
    (by positivity : 2*π ≠ 0) (-π), smul_eq_mul,mul_inv_cancel_left₀ (by positivity),
    mul_zero,zero_add,mul_one,show 2*π+-π = π by ring]

def fold (f : ℝ → ℝ) (t : ℝ) := ∑' k : ℤ, f (freq t k)

theorem fold_integral {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ t in Ioc (-π) π, fold f t) = ∫ t, f t := by
  unfold fold
  rw [← integral_tsum_of_summable_integral_norm
    (F := fun (k : ℤ) t ↦ f (freq t k))
    (fun k ↦ (hf.comp_sub_right (2*π*k)).integrableOn) (bands_sum hf.norm).summable]
  exact (bands_sum hf).tsum_eq

theorem positive_band {f : ℝ → ℝ} (hf : Integrable f)
    (h : ∀ t ∈ Ioc (-π) π, t ≠ 0 → 0 ≤ fold f t) : 0 ≤ ∫ t, f t := by
  rw [← fold_integral hf]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae
    ae_ne_zero] with t ht ht'
  exact h t ht ht'

end Histogram

end MathPapers.OneSidedSmoothing
