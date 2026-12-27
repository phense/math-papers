-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Sharp
import PaperLib.NumberTheory.LSeries.AnalyticIdentities
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic

/-!
# A spatial test independent of the profile integral

The function 1 - cos(2πx) vanishes at both endpoints. Dividing by the
observed total eliminates the unknown integral and the factor ζ(5).
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter MeasureTheory Topology Set
open scoped ArithmeticFunction.Moebius

def cosine (x : ℝ) := Real.cos (2 * Real.pi * x)
def spatialTest (x : ℝ) := 1 - cosine x

theorem cosine_continuous : Continuous cosine := by unfold cosine; fun_prop

theorem cosine_sum {q : ℕ} (hq : 1 ≤ q) :
    ∑ a ∈ residues q, cosine ((a : ℝ)/q) = (μ q : ℝ) := by
  rcases hq.eq_or_lt with he | hl
  · subst q
    simp [residues,cosine]
  have hr : residues q = (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q) := by
    ext a
    rw [mem_residues,Finset.mem_filter,Finset.mem_Icc]
    by_cases h : a.Coprime q
    · have h₀ : a ≠ 0 := by rintro rfl; simp at h; omega
      have hq' : a ≠ q := by rintro rfl; simp at h; omega
      exact ⟨fun ha ↦ ⟨⟨by omega,ha.1.le⟩,h⟩, fun ha ↦ ⟨by omega,h⟩⟩
    · exact ⟨fun ha ↦ (h ha.2).elim,fun ha ↦ (h ha.2).elim⟩
  have he := congrArg Complex.re (SecondMoment.sum_exp_two_pi_I_coprime_div_eq_moebius hq)
  rw [Complex.re_sum,Complex.intCast_re] at he
  rw [hr, ← he]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [cosine,← Complex.exp_ofReal_mul_I_re]
  push_cast
  ring_nf

theorem cosine_zeta :
    ((∑' q, atom cosine q : ℝ) : ℂ) = (riemannZeta 5)⁻¹ := by
  rw [← PaperLib.ArithmeticFunction.LSeries_moebius (s := 5) (by norm_num),
    Complex.ofReal_tsum, LSeries]
  apply tsum_congr
  intro q
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [atom,LSeries.term_def]
  · have hc : (q : ℂ) ^ (5 : ℂ) = (q : ℂ)^5 := by
      simpa only [Nat.cast_ofNat] using Complex.cpow_natCast (q : ℂ) 5
    rw [atom,cosine_sum hq]
    simp [hq.ne',hc]

theorem cosine_ratio :
    (∑' q, atom cosine q) = 90 / Real.pi^4 * ∑' q, weight q := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,cosine_zeta,weight_zeta,riemannZeta_four]
  push_cast
  rw [div_eq_mul_inv ((Real.pi : ℂ)^4 / 90), ← mul_assoc]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [show (90 : ℂ) / Real.pi^4 * (Real.pi^4 / 90) = 1 by field_simp,one_mul]

theorem spatialTest_sum :
    (∑' q, atom spatialTest q) = (1 - 90 / Real.pi^4) * ∑' q, weight q := by
  have he : ∀ q, atom spatialTest q = weight q - atom cosine q := by
    intro q
    rw [← atom_const,atom,atom,atom]
    simp only [spatialTest,Finset.sum_sub_distrib,sub_div]
  simp only [he]
  rw [weight_summable.tsum_sub (atom_summable cosine_continuous.continuousOn),cosine_ratio]
  ring

theorem Upper.spatial_limit (h : Upper) :
    Tendsto (fun N ↦ mass N spatialTest (Icc 0 1)) atTop (𝓝 ((1 - 90 / Real.pi^4) * C₄)) := by
  have hc : Continuous spatialTest := continuous_const.sub cosine_continuous
  have hp : spatialTest 0 = spatialTest 1 := by simp [spatialTest,cosine,Real.cos_two_pi]
  have ht := h.paired hc.continuousOn
  have he : (∑' q, pair spatialTest q) = 2 * ∑' q, atom spatialTest q := by
    rw [← tsum_mul_left]
    exact tsum_congr (pair_circle hp)
  rw [he,spatialTest_sum] at ht
  rw [total_eq]
  convert ht using 2
  ring

theorem Upper.spatial_ratio (h : Upper) :
    Tendsto (fun N ↦ mass N spatialTest (Icc 0 1) / totalMass N) atTop
      (𝓝 (1 - 90 / Real.pi^4)) := by
  have hc : 0 < C₄ := by
    rw [total_eq]
    exact mul_pos (mul_pos (by norm_num) h.profile.2)
      (weight_summable.tsum_pos weight_nonneg 1 (weight_pos (by decide)))
  have ht := h.spatial_limit.div h.total hc.ne'
  rwa [mul_div_cancel_right₀ _ hc.ne'] at ht

theorem spatial_ratio_of_rh (rh : RiemannHypothesis) :
    Tendsto (fun N ↦ mass N spatialTest (Icc 0 1) / totalMass N) atTop
      (𝓝 (1 - 90 / Real.pi^4)) :=
  (upper_of_rh rh).spatial_ratio

end FareyFourthMoment
