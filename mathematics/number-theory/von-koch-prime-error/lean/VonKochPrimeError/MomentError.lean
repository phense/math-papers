module

public import VonKochPrimeError.Curvature
public import VonKochPrimeError.Difference
public import VonKochPrimeError.Adaptive
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSums
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# An observable dilation difference of the prime error

The first moment of (p-1) log p gives the unsmoothed error after
subtracting a single integral of theta. The integrated error and
all three transfers cost O(√x) on the original scale.
-/

@[expose] public section
open Real Set Filter Chebyshev Asymptotics
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

def bias (x : ℝ) : ℝ := moment x / x^2 - 1/2

def observed (q x : ℝ) : ℝ := curvature q ⌊x⌋₊ / x^2

theorem observed_eq {q : ℕ} (hq : 1 < q) {x : ℝ} (hx : 1 ≤ x) :
    observed q x = difference q bias x := by
  have hx₀ : 0 < x := by linarith
  have hq₀ : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [observed,curvature_eq hq hx,difference,bias,bias]
  field_simp
  ring

theorem bias_theta_signed (rh : RiemannHypothesis) {x : ℝ} (hx : 200000000 ≤ x) :
    -(5/2 * √x) ≤ theta x - x - x*bias x ∧ theta x - x - x*bias x ≤ 0 := by
  have hx₀ : 0 < x := by linarith
  have he : x * (theta x - x - x*bias x) =
      (∫ t in (0:ℝ)..x, theta t) - x^2/2 + theta x := by
    rw [bias,moment_eq hx₀.le]
    field_simp
    ring
  have hh := theta_gap rh (by linarith : 2 ≤ x)
  have hl := (riesz_loss (by linarith : 2 ≤ x)).1
  have hu := (riesz_gap rh hx).2
  have hs : 30 ≤ √x := by rw [Real.le_sqrt (by norm_num) hx₀.le]; linarith
  have ht := (theta_le_log4_mul_x hx₀.le).trans (mul_le_mul_of_nonneg_right
    (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)] : log 4 ≤ 3) hx₀.le)
  constructor
  · apply le_of_mul_le_mul_left _ hx₀
    linarith [theta_nonneg x]
  · apply nonpos_of_mul_nonpos_right _ hx₀
    linarith [mul_le_mul_of_nonneg_left hs hx₀.le]

theorem bias_theta (rh : RiemannHypothesis) {x : ℝ} (hx : 200000000 ≤ x) :
    |theta x - x - x * bias x| ≤ 5/2 * √x := by
  obtain ⟨hl,hu⟩ := bias_theta_signed rh hx
  exact abs_le.mpr ⟨hl,hu.trans (by positivity)⟩

theorem bias_psi (rh : RiemannHypothesis) {x : ℝ} (hx : 200000000 ≤ x) :
    |psi x - x - x * bias x| ≤ 5/2 * √x := by
  obtain ⟨hl,hu⟩ := bias_theta_signed rh hx
  rw [abs_le]
  refine ⟨by linarith [theta_le_psi x],?_⟩
  linarith [sqrt_nonneg x,
    ExplicitPrimeAbundancy.psi_sub_theta_le_two_point_two_sqrt (by linarith : 750000 ≤ x)]

lemma large_x {x : ℝ} (hx : exp 120 ≤ x) : 200000000 ≤ x := by
  have h := (log_margin ((exp_le_exp.mpr (by norm_num : (80:ℝ) ≤ 120)).trans hx))
  have hs : 20000 ≤ √x := by nlinarith [h.1,h.2.2]
  nlinarith [sq_sqrt (show 0 ≤ x by linarith [h.2.1])]

theorem bias_count (rh : RiemannHypothesis) {x c : ℝ} (hx : exp 120 ≤ x) (hc : |c| ≤ 2) :
    |((⌊x⌋₊.primeCounting:ℝ) - TauCeti.Real.logIntegral x - c)*log x - x*bias x| ≤
      11/4 * √x := by
  have hx' := (exp_le_exp.mpr (by norm_num : (80:ℝ) ≤ 120)).trans hx
  have hu := (log_margin hx').1
  have hl : 0 < log x := by linarith
  have hw : √x / log x ^ 2 * log x ≤ √x / 40 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left (show 40 * log x ≤ log x ^ 2 by nlinarith)
      (sqrt_nonneg x)]
  have he := signed_transfer rh hx' hc
  unfold defect at he
  have h₁ := mul_lt_mul_of_pos_right he.1 hl
  have h₂ := mul_lt_mul_of_pos_right he.2 hl
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hl.ne'] at h₁ h₂
  obtain ⟨ha,hb⟩ := abs_le.mp (bias_theta rh (large_x hx))
  rw [abs_le]
  constructor <;> linarith [sqrt_nonneg x,
    show 0 ≤ √x / log x ^ 2 * log x by positivity]

theorem bias_bound (rh : RiemannHypothesis) {x : ℝ} (hx : exp 120 ≤ x) :
    |bias x| ≤ 1/20 * (log x ^ 2 / √x) := by
  have hx₀ := (exp_pos _).trans_le hx
  have hl := (le_log_iff_exp_le hx₀).mpr hx
  have hψ := (common_saving rh hx (by norm_num : |(0:ℝ)| ≤ 2)).1
  have h₁ : |psi x - x| ≤ √x * (log x ^ 2 / 24) := by
    refine hψ.le.trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))
    exact (sub_le_self _ (by linarith)).trans (div_le_div_of_nonneg_left (sq_nonneg _)
      (by norm_num) (by linarith [pi_gt_three]))
  have h₂ := bias_psi rh (large_x hx)
  have hs : 5/2 * √x ≤ √x * (log x^2 / 120) := by
    rw [mul_comm ((5:ℝ)/2)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sqrt_nonneg x)
  apply le_of_mul_le_mul_left _ hx₀
  have he : x * (1/20 * (log x ^ 2 / √x)) = 1/20 * (√x * log x ^ 2) := by
    have := sqrt_pos_of_pos hx₀
    field_simp
    rw [sq_sqrt hx₀.le]
  rw [he,← abs_of_pos hx₀,← abs_mul,abs_of_pos hx₀]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

theorem bias_zero (rh : RiemannHypothesis) : Tendsto bias atTop (𝓝 0) := by
  have h : bias =O[atTop] (fun x => log x ^ 2 / √x) := by
    refine IsBigO.of_bound (1/20) ?_
    filter_upwards [eventually_ge_atTop (exp 120)] with x hx
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ log x^2/√x)]
    exact bias_bound rh hx
  refine h.trans_tendsto ?_
  simpa only [Real.rpow_two,← sqrt_eq_rpow] using
    (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero

end
end MathPapers.VonKochPrimeError.Single
