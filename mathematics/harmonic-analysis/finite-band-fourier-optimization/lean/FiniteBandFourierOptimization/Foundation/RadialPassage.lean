-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.RadialPassage. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.OpenBall
public import FiniteBandFourierOptimization.Foundation.QuadraticPhase

/-!
# Pass to the unit circle without integrability of an inverse root
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Causal

variable {Z : ℝ → ℂ} {b : ℝ}

def radius (n : ℕ) : ℝ := 1-1/(n+1:ℝ)

theorem radius_mem (n : ℕ) : radius n ∈ Ico (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr ((div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)),
   sub_lt_self _ (by positivity)⟩

theorem radius_limit : Tendsto radius atTop (𝓝 1) := by
  simpa only [sub_zero,radius] using!
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1

theorem radius_mul (z : ℂ) : Tendsto (fun n ↦ radius n • z) atTop (𝓝 z) := by
  simpa only [one_smul] using radius_limit.smul_const z

theorem radial_phase (z : ℂ) :
    Tendsto (fun n ↦ phase (radius n • z)) atTop (𝓝 (phase z)) := by
  by_cases he : z = 1
  · subst z
    refine tendsto_const_nhds.congr' (.of_forall fun n ↦ ?_)
    have hu := sub_pos.mpr (radius_mem n).2
    have hh : (radius n : ℂ) ≠ 1 := by exact_mod_cast (radius_mem n).2.ne
    simp only [Complex.real_smul,mul_one,phase,ite_eq_right hh,ite_true]
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hu,div_self (by exact_mod_cast hu.ne'),Complex.ofReal_one]
  exact (continuousAt_phase he).tendsto.comp (radius_mul z)

theorem Input.shrink (h : Input Z 1) (n : ℕ) :
    Input (fun t ↦ radius n • Z t) (radius n) := by
  simpa only [mul_one] using h.scaled (radius_mem n).1

theorem shrink_norm (n : ℕ) (z : ℂ) : ‖radius n • z‖ ≤ ‖z‖ := by
  rw [norm_smul,Real.norm_of_nonneg (radius_mem n).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (radius_mem n).2.le

theorem Input.integrable_residue (h : Input Z b) : Integrable (residue Z) := by
  have hm := h.meas
  exact (h.norm_int.const_mul 4).mono' (by
    apply Measurable.aestronglyMeasurable;unfold residue Cubic.remainder;fun_prop)
    (ae_of_all _ fun t ↦ Regularity.quadratic_error _)

theorem Input.back_limit (h : Input Z 1) (x : ℝ) :
    Tendsto (fun n ↦ back (residue (fun t ↦ radius n • Z t)) x) atTop
      (𝓝 (back (residue Z) x)) := by
  refine Causal.back_limit (fun n ↦ (h.shrink n).integrable_residue) (h.norm_int.const_mul 4)
    (fun n t ↦ (Regularity.quadratic_error _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (shrink_norm n (Z t)) 2)
        (by norm_num))) (fun t ↦ ?_) x
  have ht := radius_mul (Z t)
  exact ((radial_phase (Z t)).const_sub 1).sub ((ht.sub ht.star).div_const 2)

theorem Input.total_limit (h : Input Z 1) :
    Tendsto (fun n ↦ total (fun t ↦ radius n • Z t)) atTop (𝓝 (total Z)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun n ↦ (h.shrink n).energy_int.aestronglyMeasurable) h.norm_int
    (fun n ↦ ae_of_all _ fun t ↦ ?_) (ae_of_all _ fun t ↦ ?_)
  · rw [Real.norm_eq_abs,abs_of_nonneg (energy_nonneg _)]
    exact (energy_le _).trans (pow_le_pow_left₀ (norm_nonneg _) (shrink_norm n (Z t)) 2)
  have he := (radius_mul (Z t)).const_sub 1
  exact he.norm.sub (Complex.continuous_re.continuousAt.tendsto.comp he)

theorem Input.charge_limit (h : Input Z 1) :
    Tendsto (fun n ↦ charge (fun t ↦ radius n • Z t)) atTop (𝓝 (charge Z)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun n ↦ (h.shrink n).slope_int.aestronglyMeasurable) (h.norm_int.const_mul 2)
    (fun n ↦ ae_of_all _ fun t ↦ ?_) (ae_of_all _ fun t ↦ ?_)
  · rw [Real.norm_eq_abs]
    refine (slope_bound _ _).trans ?_
    rw [mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (shrink_norm n (Z t)) 2)
      (by norm_num)
  exact Complex.continuous_re.continuousAt.tendsto.comp <|
    ((radial_phase (Z t)).const_sub 1).mul (radius_mul (Z t)).star

end Causal

end MathPapers.FiniteBandFourierOptimization
