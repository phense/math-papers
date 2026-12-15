module

public import OneSidedSmoothing.ChordLoss

/-!
# A calibrated lower bound retaining the small-frequency deficit
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace LogModulus

def comparison (μ : Measure ℝ) (b t : ℝ) :=
  kernel μ t - charge 1 b t + b * logLoss μ t

def largePart (b t : ℝ) := b * (1+log t-log b) / t^2

def smallPart (b m t : ℝ) := (b-t) * lossPoly m t

variable {b t : ℝ} {μ : Measure ℝ} {p : ℝ → ℝ}

theorem lower_large (hb : 0 < b) (ht : b < t) (hn : 0 < ‖charFun μ t‖) :
    largePart b t ≤ comparison μ b t := by
  have ht' := hb.trans ht
  have hh := log_le_sub_one_of_pos (div_pos (mul_pos hn ht') hb)
  rw [log_div (by positivity) hb.ne',log_mul hn.ne' ht'.ne'] at hh
  have hk := (le_div_iff₀ hb).mp (le_sub_iff_add_le.mp hh)
  rw [comparison,kernel,charge,logLoss,largePart,ite_eq_right (not_le.mpr ht)]
  field_simp
  linarith

theorem lower_small (hp : Window p) (hb : b ≤ 4) (ht : t ∈ Ioc (0:ℝ) b) :
    smallPart b (first (smooth p)) t ≤ comparison (law (smooth p)) b t := by
  have hl := low_frequency_loss hp (show t ∈ Ioc (0:ℝ) 4 from ⟨ht.1,ht.2.trans hb⟩)
  have hh := log_le_sub_one_of_pos (smooth_ne hp ht.1)
  have ht' := ht.1
  have hb' := ht'.trans_le ht.2
  rw [comparison,kernel,charge,logLoss,smallPart,ite_eq_left ht.2]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hh hb'.le]

theorem large_integral (hb : 0 < b) :
    IntegrableOn (largePart b) (Ioi b) ∧ (∫ t in Ioi b, largePart b t) = 2 := by
  let f (z : ℝ) := -b*(2+log z-log b)/z
  have hd (z : ℝ) (hz : z ∈ Ici b) : HasDerivAt f (largePart b z) z := by
    have hu := (hb.trans_le (mem_Ici.mp hz)).ne'
    convert (((((hasDerivAt_log hu).const_add 2).sub_const (log b)).const_mul
      (-b)).div (hasDerivAt_id' z) hu) using 1
    unfold largePart
    field_simp
    ring
  have ht : Tendsto f atTop (𝓝 0) := by
    have hi (n : ℕ) : Tendsto (fun t : ℝ ↦ (log t)^n / t) atTop (𝓝 0) := by
      simpa only [one_mul,add_zero] using tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero
    have hh := (((hi 0).const_mul (2-log b)).add (hi 1)).const_mul (-b)
    rw [mul_zero,add_zero,mul_zero] at hh
    exact hh.congr fun t ↦ by unfold f; ring
  have hp (z : ℝ) (hz : z ∈ Ioi b) : 0 ≤ largePart b z := by
    have hh := log_le_log hb (mem_Ioi.mp hz).le
    exact div_nonneg (mul_nonneg hb.le (by linarith)) (sq_nonneg _)
  have hi := integrableOn_Ioi_deriv_of_nonneg
    (hd b (mem_Ici.mpr le_rfl)).continuousAt.continuousWithinAt
    (fun z hz ↦ hd z (mem_Ioi.mp hz).le) hp ht
  refine ⟨hi,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht]
  unfold f
  field_simp
  ring

theorem small_integral (hb : 0 < b) (m : ℝ) :
    IntegrableOn (smallPart b m) (Ioc 0 b) ∧
    (∫ t in Ioc 0 b, smallPart b m t) = b^2 * m^2 / 12 * (1-b^2/480) := by
  let f (z : ℝ) := m^2 * (b*z/6-z^2/12-b*z^3/1440+z^4/1920)
  have hd (z : ℝ) : HasDerivAt f (smallPart b m z) z := by
    have h := hasDerivAt_id' z
    convert (((((h.const_mul b).div_const 6).sub ((h.pow 2).div_const 12)).sub
      (((h.pow 3).const_mul b).div_const 1440)).add ((h.pow 4).div_const 1920)).const_mul
      (m^2) using 1
    unfold smallPart lossPoly
    norm_num
    ring
  have hc : Continuous (smallPart b m) := by unfold smallPart lossPoly; fun_prop
  refine ⟨hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self,?_⟩
  rw [← intervalIntegral.integral_of_le hb.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hd z) (hc.intervalIntegrable _ _)]
  unfold f
  ring

end LogModulus

end MathPapers.OneSidedSmoothing
