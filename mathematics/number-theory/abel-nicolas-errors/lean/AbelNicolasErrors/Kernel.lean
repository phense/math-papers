-- SPDX-License-Identifier: CC-BY-4.0
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import SignedAbelRemainder.Spectrum

/-! # One-sided exponential integrals on logarithmic time -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval ComplexConjugate
namespace MathPapers.AbelNicolas
noncomputable section

open SignedAbel
open VonKochPrimeError.Single (phase phase_norm phase_continuous)

def kernel (t : ℝ) : ℝ := exp (-(1/2) * t)

lemma kernel_pos (t : ℝ) : 0 < kernel t := exp_pos _

lemma kernel_cont : Continuous kernel := by unfold kernel; fun_prop

lemma kernel_int (w : ℝ) : IntegrableOn kernel (Ioi w) :=
  integrableOn_exp_mul_Ioi (by norm_num : -(1/2:ℝ) < 0) w

lemma kernel_tail (w : ℝ) : (∫ t in Ioi w, kernel t) = 2 * kernel w := by
  unfold kernel
  rw [integral_exp_mul_Ioi (by norm_num : -(1/2:ℝ) < 0)]
  ring

lemma kernel_mass : (∫ t in Ioi (0:ℝ), kernel t) = 2 := by
  rw [kernel_tail]
  simp [kernel]

lemma kernel_moment : (∫ t in Ioi (0:ℝ), t * kernel t) = 4 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (show (0:ℝ) < 2 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num)
  norm_num [← neg_mul] at h
  exact h

lemma kernel_first_int : IntegrableOn (fun t ↦ t * kernel t) (Ioi (0:ℝ)) := by
  by_contra hn
  have h := integral_undef hn
  rw [kernel_moment] at h
  norm_num at h

/-- A direction of 1 uses future data. A direction of -1 uses past data. -/
def recovery (d : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  f u - ∫ t in Ioi (0:ℝ), kernel t * f (u + d*t)

def multiplier (d w : ℝ) : ℂ := 1 - 1 / (1/2 - (w:ℂ)*d*Complex.I)

def shifted (d : ℝ) (F : K → ℝ) (z : K) : ℝ :=
  F z - ∫ t in Ioi (0:ℝ), kernel t * F (orbit (d*t) * z)

lemma shifted_orbit (d : ℝ) (F : K → ℝ) (u : ℝ) :
    shifted d F (orbit u) = recovery d (F ∘ orbit) u := by
  simp only [shifted,recovery,Function.comp_apply,← orbit_add,add_comm u]

private lemma mode_integral (d w : ℝ) :
    (∫ t in Ioi (0:ℝ), (kernel t:ℂ) * phase w (d*t)) =
      1 / (1/2 - (w:ℂ)*d*Complex.I) := by
  let a : ℂ := -(1/2) + (w:ℂ)*d*Complex.I
  have ha : a.re < 0 := by norm_num [a]
  have hid (t : ℝ) : (kernel t:ℂ) * phase w (d*t) = Complex.exp (a*t) := by
    rw [kernel,phase,Complex.ofReal_exp,← Complex.exp_add]
    unfold a
    push_cast
    ring_nf
  simp_rw [hid]
  rw [integral_exp_mul_complex_Ioi ha]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  rw [show a = -(1/2 - (w:ℂ)*d*Complex.I) by unfold a; ring,neg_div_neg_eq]

lemma integrable_bounded_kernel {g : ℝ → ℝ} {M L : ℝ}
    (hm : AEStronglyMeasurable g (volume.restrict (Ioi L)))
    (hg : ∀ t ∈ Ioi L, |g t| ≤ M) :
    IntegrableOn (fun t ↦ kernel t * g t) (Ioi L) := by
  refine ((kernel_int L).mul_const M).mono' (kernel_cont.aestronglyMeasurable.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (kernel_pos t)]
  exact mul_le_mul_of_nonneg_left (hg t ht) (kernel_pos t).le

lemma bound_kernel {g : ℝ → ℝ} {M L : ℝ}
    (hm : AEStronglyMeasurable g (volume.restrict (Ioi L)))
    (hg : ∀ t ∈ Ioi L, |g t| ≤ M) :
    |∫ t in Ioi L, kernel t * g t| ≤ 2 * kernel L * M := by
  rw [← kernel_tail,← integral_mul_const,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (integrable_bounded_kernel hm hg).norm ((kernel_int L).mul_const M) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (kernel_pos t)]
  exact mul_le_mul_of_nonneg_left (hg t ht) (kernel_pos t).le

lemma integrable_shifted (d : ℝ) {F : K → ℝ} (hc : Continuous F) (z : K) :
    IntegrableOn (fun t ↦ kernel t * F (orbit (d*t) * z)) (Ioi (0:ℝ)) := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have h := hc.comp ((orbit_cont.comp ((continuous_const (y := d)).mul continuous_id')).mul
    (continuous_const (y := z)))
  exact integrable_bounded_kernel h.aestronglyMeasurable
    (fun t _ ↦ by simpa only [Real.norm_eq_abs] using hM (orbit (d*t)*z) (mem_univ _))

/-- The factor on a single mode. The summable integral of the norms is
twice the sum of absolute coefficients, independent of the starting phase. -/
theorem shifted_sum {ι : Type*} [Countable ι] {F : K → ℝ} {a : ι → ℂ}
    {χ : ι → K → ℂ} {w : ι → ℝ}
    (ha : Summable fun i ↦ ‖a i‖) (hc : ∀ i, Continuous (χ i))
    (hw : ∀ i, HasFrequency (χ i) (w i))
    (hf : ∀ z, HasSum (fun i ↦ a i * χ i z) (F z : ℂ))
    (d : ℝ) (z : K) :
    HasSum (fun i ↦ multiplier d (w i) * a i * χ i z) (shifted d F z : ℂ) := by
  let g (i : ι) (t : ℝ) := (kernel t:ℂ) * (a i * χ i (orbit (d*t) * z))
  have gn (i : ι) (t : ℝ) : ‖g i t‖ = kernel t * ‖a i‖ := by
    unfold g
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (kernel_pos _).le,
      norm_mul,(hw i).norm (hc i),mul_one]
  have hi (i : ι) : IntegrableOn (g i) (Ioi (0:ℝ)) := by
    have hg : Continuous (g i) := by
      unfold g
      exact (Complex.continuous_ofReal.comp kernel_cont).mul (continuous_const.mul
        ((hc i).comp ((orbit_cont.comp ((continuous_const (y := d)).mul continuous_id')).mul
          (continuous_const (y := z)))))
    exact ((kernel_int 0).mul_const ‖a i‖).mono' hg.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ (gn i t).le)
  have hs : Summable fun i ↦ ∫ t in Ioi (0:ℝ), ‖g i t‖ := by
    simp_rw [gn,integral_mul_const,kernel_mass]
    exact ha.mul_left 2
  have he (t : ℝ) : (∑' i, g i t) = ((kernel t * F (orbit (d*t) * z):ℝ):ℂ) := by
    rw [Complex.ofReal_mul]
    exact ((hf _).mul_left (kernel t:ℂ)).tsum_eq
  have hv := hasSum_integral_of_summable_integral_norm hi hs
  simp_rw [he,integral_complex_ofReal] at hv
  rw [shifted,Complex.ofReal_sub]
  refine ((hf z).sub hv).congr_fun fun i ↦ ?_
  have hi' (t : ℝ) : g i t = ((kernel t:ℂ) * phase (w i) (d*t)) * (a i * χ i z) := by
    unfold g
    rw [show χ i (orbit (d*t) * z) = phase (w i) (d*t) * χ i z from
      congrFun ((hw i).translate (hc i) (d*t)) z]
    ring
  simp only [hi',integral_mul_const,mode_integral,multiplier]
  ring

end
end MathPapers.AbelNicolas
