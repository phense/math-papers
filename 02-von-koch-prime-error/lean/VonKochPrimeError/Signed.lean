module

public import VonKochPrimeError.Foundation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PerronKernel
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSum
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSums
import PaperLib.NumberTheory.LSeries.ChebyshevPsi1
import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.RamanujanSoldner
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The sign and scale of the Abel remainder

Subtract the integrated oscillation before comparing right derivatives. This keeps
the prime-square term visible even at the discontinuities of the two counting functions.
The estimate of the primitive adapts the argument in Paper 04, ExplicitPsi1Mertens.
-/

public section
open Real MeasureTheory Filter Set
open scoped Topology
namespace MathPapers.VonKochPrimeError

private theorem abs_logDeriv_zeta_neg_one_re_le : |(logDeriv riemannZeta (-1 : ℂ)).re| ≤ 17 := by
  have h0 := Complex.norm_neg_logDeriv_riemannZeta_neg_one_le 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero, abs_zero, zero_add] at h0
  rw [norm_neg] at h0
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  exact (Complex.abs_re_le_norm _).trans (h0.trans (by linarith))
private noncomputable def psi1ErrRH (t : ℝ) : ℝ :=
  (47 / 1000 : ℝ) * t ^ ((3 : ℝ) / 2) + (184 / 100 : ℝ) * t + 18
private theorem tsum_inv_norm_sq_zetaZeroVal_eq_ramanujanTau_of_rh (hRH : RiemannHypothesis) :
    (∑' i : Complex.ZetaZeroIdx, (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹) = Complex.ramanujanTau := by
  have hterm : ∀ i : Complex.ZetaZeroIdx,
      (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ = 2 * ((Complex.zetaZeroVal i)⁻¹).re := by
    intro i
    have hre : (Complex.zetaZeroVal i).re = 1 / 2 := Complex.zetaZeroVal_re_eq_half_of_rh hRH i
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq, hre]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, Complex.tsum_re_inv_zetaZeroVal, Complex.ramanujanTau_def]
  ring

/-- Keep the linear and constant terms of the integrated explicit
formula. Evaluating at two will eliminate the unknown constant. -/
theorem primitive_centered (hRH : RiemannHypothesis) {t : ℝ} (ht : 2 ≤ t) :
    |(∫ s in (0:ℝ)..t, Chebyshev.psi s) - t^2/2 +
      t * log (2 * π) - (logDeriv riemannZeta (-1)).re| ≤
      47/1000 * (t * √t) + 2/t := by
  have ht_pos : 0 < t := by linarith
  have ht1 : 1 < t := by linarith
  rw [PaperLib.LSeries.chebyshev_psi1_explicit_formula ht1]
  have hzero_le : ‖∑' i : Complex.ZetaZeroIdx,
      ((t : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
        (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))‖ ≤
      Complex.ramanujanTau * t ^ ((3 : ℝ) / 2) := by
    have hnorm := norm_tsum_le_tsum_norm (PaperLib.LSeries.summable_psi1_zeroTerm ht_pos).norm
    have hterm : ∀ i : Complex.ZetaZeroIdx,
        ‖((t : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
          (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))‖ ≤
        t ^ ((3 : ℝ) / 2) * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := by
      intro i
      have hre : (Complex.zetaZeroVal i).re = 1 / 2 := Complex.zetaZeroVal_re_eq_half_of_rh hRH i
      have hcpow : ‖(t : ℂ) ^ (Complex.zetaZeroVal i + 1)‖ = t ^ ((3 : ℝ) / 2) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        simp [hre]; norm_num
      rw [norm_div, hcpow, div_eq_mul_inv]
      have hnorm_pos : 0 < ‖Complex.zetaZeroVal i‖ :=
        norm_pos_iff.mpr (Complex.zetaZeroVal_ne_zero i)
      have hinv : (‖Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1)‖)⁻¹ ≤
          (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := by
        rw [norm_mul, sq]
        exact inv_anti₀ (mul_pos hnorm_pos hnorm_pos)
          (mul_le_mul_of_nonneg_left (PaperLib.LSeries.norm_zetaZeroVal_le_norm_add_one i)
            hnorm_pos.le)
      exact mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg ht_pos.le _)
    have htsum := (PaperLib.LSeries.summable_psi1_zeroTerm ht_pos).norm.tsum_le_tsum hterm
      (Complex.summable_zetaZeroVal_inv_norm_sq.mul_left _)
    rw [tsum_mul_left, tsum_inv_norm_sq_zetaZeroVal_eq_ramanujanTau_of_rh hRH, mul_comm] at htsum
    exact hnorm.trans htsum
  have hre_le : |(∑' i : Complex.ZetaZeroIdx,
      ((t : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
        (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re| ≤
      (47 / 1000 : ℝ) * t ^ ((3 : ℝ) / 2) := by
    have htau := Complex.ramanujanTau_lt
    have hrpow_nn : 0 ≤ t ^ ((3 : ℝ) / 2) := Real.rpow_nonneg ht_pos.le _
    exact (Complex.abs_re_le_norm _).trans
      (hzero_le.trans (mul_le_mul_of_nonneg_right htau.le hrpow_nn))
  have htriv := PaperLib.LSeries.abs_trivialZeroTerm_le ht
  rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num,Real.rpow_add ht_pos,
    Real.rpow_one,← sqrt_eq_rpow] at hre_le
  rw [abs_le] at hre_le htriv ⊢
  constructor <;> linarith

/-- Explicit RH bound `|ψ₁(t) - t²/2| ≤ psi1ErrRH t` for all `t ≥ 2`. -/
private theorem abs_psi1_sub_half_sq_le_psi1ErrRH (hRH : RiemannHypothesis) {t : ℝ} (ht : 2 ≤ t) :
    |(∫ s in (0 : ℝ)..t, Chebyshev.psi s) - t ^ 2 / 2| ≤ psi1ErrRH t := by
  have ht_pos : 0 < t := by linarith
  have hc := primitive_centered hRH ht
  have hd : 2/t ≤ 1 := (div_le_one ht_pos).mpr ht
  have hlog2pi : |t * Real.log (2 * Real.pi)| ≤ (184 / 100 : ℝ) * t := by
    have hpos : 0 < t * Real.log (2 * Real.pi) :=
      mul_pos ht_pos (Real.log_pos (by linarith [Real.pi_gt_three]))
    rw [abs_of_pos hpos]
    linarith [mul_le_mul_of_nonneg_left (ExplicitPrimeAbundancy.log_two_pi_lt.trans (by norm_num : (183788:ℝ) / 100000 < 184 / 100)).le ht_pos.le]
  have hzeta := abs_logDeriv_zeta_neg_one_re_le
  unfold psi1ErrRH
  rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num,Real.rpow_add ht_pos,
    Real.rpow_one,← sqrt_eq_rpow]
  rw [abs_le] at hc hlog2pi hzeta ⊢
  constructor <;> linarith

/-- The signed difference left after removing the endpoint in Abel summation. -/
@[expose] noncomputable def defect (x : ℝ) : ℝ :=
  (⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x - (Chebyshev.theta x - x) / log x

private noncomputable def G (x : ℝ) := (∫ t in (0 : ℝ)..x, Chebyshev.psi t) - x^2/2
private noncomputable def F (x : ℝ) := defect x - G x / (x * log x ^ 2)
private noncomputable def scale (x : ℝ) := √x / log x ^ 2

private lemma large {x : ℝ} (h : 100000000 ≤ x) : 16 ≤ log x ∧ 10000 ≤ √x := by
  constructor
  · rw [le_log_iff_exp_le (by linarith)]
    rw [show (16:ℝ) = (16:ℕ) * (1:ℝ) by norm_num, exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le (show exp 1 ≤ 3 by linarith [exp_one_lt_d9]) 16).trans
      (by norm_num; linarith)
  · simpa using sqrt_le_sqrt (show (10000:ℝ)^2 ≤ x by linarith) |>.trans' (sqrt_sq (by norm_num : (0:ℝ) ≤ 10000)).symm.le

private lemma primitive_bound (rh : RiemannHypothesis) {x : ℝ} (hx : 100000000 ≤ x) :
    |G x| ≤ x * √x / 20 := by
  have hx0 : 0 < x := by linarith
  refine (abs_psi1_sub_half_sq_le_psi1ErrRH rh (by linarith : 2 ≤ x)).trans ?_
  unfold psi1ErrRH
  rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hx0, Real.rpow_one, ← sqrt_eq_rpow]
  nlinarith [(large hx).2]

/-- An explicit bound for the integrated Chebyshev error. -/
theorem primitive_control (rh : RiemannHypothesis) {x : ℝ} (hx : 100000000 ≤ x) :
    |(∫ t in (0:ℝ)..x, Chebyshev.psi t) - x^2/2| ≤ x * √x / 20 :=
  primitive_bound rh hx

/-- The contribution of the higher prime powers is already large
enough for the sign of the first Riesz mean. -/
theorem square_bias {x : ℝ} (hx : 100000000 ≤ x) :
    13/20 * √x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  have hs := (large hx).2
  have hh := Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi (by linarith : 0 ≤ x)
  rw [← one_div, ← sqrt_eq_rpow] at hh
  have hlog : log (√x + 2) ≤ 2 * √(√x + 2) := by
    rw [sqrt_eq_rpow (√x + 2)]
    linarith [Real.log_le_rpow_div (by positivity : 0 ≤ √x + 2) (by norm_num : (0:ℝ) < 1/2)]
  have hs' : √(√x + 2) ≤ √x / 90 := by
    rw [sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  have h := Chebyshev.psi_ge' (sqrt_nonneg x)
  nlinarith [Chebyshev.psi_nonneg (x ^ (3:ℝ)⁻¹), Chebyshev.psi_nonneg (x ^ (7:ℝ)⁻¹),
    mul_le_mul_of_nonneg_left (show 69/100 ≤ log 2 by linarith [log_two_gt_d9])
      (show 0 ≤ √x - 1 by linarith)]

lemma defect_eq {x : ℝ} (h : 2 ≤ x) :
    defect x = 2 / log 2 + ∫ t in (2:ℝ)..x, (Chebyshev.theta t - t) / (t * log t ^ 2) := by
  unfold defect
  rw [primeCounting_sub_logIntegral_eq_theta_sub_self h]
  ring

private lemma continuous_F {x : ℝ} (hx : 100000000 ≤ x) :
    ContinuousOn F (Icc 100000000 x) := by
  have h := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_theta_sub_div_mul_log_sq (by linarith : 2 ≤ x)) left_mem_uIcc
  rw [uIcc_of_le (by linarith : 2 ≤ x)] at h
  have hd : ContinuousOn defect (Icc 100000000 x) := by
    refine ((continuousOn_const (c := 2 / log 2)).add (h.mono (Icc_subset_Icc_left (by norm_num : (2:ℝ) ≤ 100000000)))).congr ?_
    exact fun t ht ↦ defect_eq (by linarith [ht.1])
  have hg : Continuous G := PaperLib.LSeries.continuous_psi1.sub (by fun_prop)
  refine hd.sub (hg.continuousOn.div ?_ ?_)
  · exact continuousOn_id.mul ((continuousOn_id.log (fun t ht ↦ by
      change t ≠ 0; linarith [ht.1])).pow 2)
  · intro t ht
    have := (large ht.1).1
    exact mul_ne_zero (by linarith [ht.1]) (pow_ne_zero _ (by linarith))

lemma right_defect {x : ℝ} (hx : 2 ≤ x) :
    HasDerivWithinAt defect ((Chebyshev.theta x - x) / (x * log x ^ 2)) (Ici x) x := by
  have h0 : 0 < x := by linarith
  have h1 : 1 < x := by linarith
  have hl := log_pos h1
  have h := ((hasDerivAt_const x (⌊x⌋₊.primeCounting : ℝ)).sub
    (TauCeti.Real.hasDerivAt_logIntegral h1)).sub
    (((hasDerivAt_const x (Chebyshev.theta x)).sub (hasDerivAt_id' x)).div
      (Real.hasDerivAt_log h0.ne') hl.ne')
  refine (h.hasDerivWithinAt.congr_of_eventuallyEq (f₁ := defect) ?_ rfl).congr_deriv ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (Nat.lt_floor_add_one x))] with y hy hy'
    have hfl : ⌊y⌋₊ = ⌊x⌋₊ := (Nat.floor_eq_iff (h0.le.trans hy)).mpr
      ⟨(Nat.floor_le h0.le).trans hy, hy'⟩
    simp [defect, Chebyshev.theta_eq_sum_Icc, hfl]
  · simp only [Pi.sub_apply]; field_simp
    ring

private noncomputable def slopeF (x : ℝ) :=
  (Chebyshev.theta x - Chebyshev.psi x + G x / x * (1 + 2 / log x)) / (x * log x ^ 2)
private noncomputable def slopeS (x : ℝ) :=
  ((1/2 - 2 / log x) * √x) / (x * log x ^ 2)

private lemma right_F {x : ℝ} (hx : 100000000 ≤ x) :
    HasDerivWithinAt F (slopeF x) (Ici x) x := by
  have h : 0 < x := by linarith
  have hl := log_pos (show 1 < x by linarith)
  have hg := (hasDerivWithinAt_Ioi_iff_Ici.mp (PaperLib.LSeries.hasDerivWithinAt_psi1_Ioi h.le)).sub
    (((hasDerivAt_id' x).pow 2).div_const 2).hasDerivWithinAt
  have hw := (hasDerivAt_id' x).mul ((Real.hasDerivAt_log h.ne').pow 2)
  refine ((right_defect (by linarith : 2 ≤ x)).sub
    (hg.div hw.hasDerivWithinAt (by change x * log x ^ 2 ≠ 0; positivity))).congr_deriv ?_
  simp only [slopeF, G, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

private lemma deriv_scale {x : ℝ} (hx : 100000000 ≤ x) : HasDerivAt scale (slopeS x) x := by
  have h : 0 < x := by linarith
  have hl := log_pos (show 1 < x by linarith)
  refine ((Real.hasDerivAt_sqrt h.ne').div ((Real.hasDerivAt_log h.ne').pow 2)
    (pow_ne_zero _ hl.ne')).congr_deriv ?_
  simp only [slopeS, Pi.pow_apply]
  field_simp
  norm_num [Real.sq_sqrt h.le]
  ring

private lemma slopes (rh : RiemannHypothesis) {x : ℝ} (hx : 100000000 ≤ x) :
    -(61/10) * slopeS x ≤ slopeF x ∧ slopeF x ≤ -(11/10) * slopeS x := by
  have h : 0 < x := by linarith
  have hl := (large hx).1
  have hl' : 0 < log x := by linarith
  have hb : 2 / log x ≤ 1/8 := by rw [div_le_iff₀ hl']; linarith
  have hg : |G x / x| ≤ √x / 20 := by
    rw [abs_div, abs_of_pos h, div_le_iff₀ h]
    linarith [primitive_bound rh hx]
  have hw : |G x / x * (1 + 2 / log x)| ≤ √x / 20 * (1 + 1/8) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + 2 / log x)]
    gcongr
  have hd := ExplicitPrimeAbundancy.psi_sub_theta_le_two_point_two_sqrt (by linarith : 750000 ≤ x)
  have hr := mul_le_mul_of_nonneg_right hb (sqrt_nonneg x)
  have hs := mul_nonneg (by positivity : 0 ≤ 2 / log x) (sqrt_nonneg x)
  unfold slopeF slopeS
  rw [← mul_div_assoc, ← mul_div_assoc]
  constructor <;> apply div_le_div_of_nonneg_right _ (by positivity) <;>
    linarith [(abs_le.mp hw).1, (abs_le.mp hw).2, square_bias hx, sqrt_nonneg x]

private lemma initial (rh : RiemannHypothesis) :
    |F 100000000| ≤ 900000000 ∧ scale 100000000 ≤ 10000 := by
  let a : ℝ := 100000000
  have ha : 100000000 ≤ a := le_rfl
  have hl := (large ha).1
  have hs : √a = 10000 := by norm_num [a, Real.sqrt_eq_iff_eq_sq]
  have hs' : scale a ≤ 10000 := by
    unfold scale
    rw [hs]
    exact div_le_self (by norm_num) (by nlinarith)
  refine ⟨?_, hs'⟩
  have hi : |∫ t in (2:ℝ)..a, (Chebyshev.theta t - t) / (t * log t ^ 2)| ≤ 4 * (a-2) := by
    have h2 : 2 ≤ a := by linarith
    refine (intervalIntegral.abs_integral_le_integral_abs h2).trans ?_
    have he : 4 * (a-2) = ∫ _ in (2:ℝ)..a, (4:ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [he]
    refine intervalIntegral.integral_mono_on h2
      (intervalIntegrable_theta_sub_div_mul_log_sq h2).abs intervalIntegrable_const ?_
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 1/2 ≤ log t := by linarith [log_le_log (by norm_num) ht.1, log_two_gt_d9]
    have hθ : Chebyshev.theta t ≤ 2 * t := (Chebyshev.theta_le_log4_mul_x ht0.le).trans
      (mul_le_mul_of_nonneg_right (by
        rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; push_cast; linarith [log_two_lt_d9]) ht0.le)
    have hl0 : 0 < log t := by linarith
    have hp : 0 < t * log t ^ 2 := by positivity
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
    have hm := mul_le_mul_of_nonneg_left (show 1/4 ≤ log t ^ 2 by nlinarith) ht0.le
    constructor <;> nlinarith [Chebyshev.theta_nonneg t, hm]
  have hc : 2 / log 2 ≤ 4 := by
    rw [div_le_iff₀ (log_pos one_lt_two)]; linarith [log_two_gt_d9]
  have he : 0 < 2 / log 2 := div_pos (by norm_num) (log_pos one_lt_two)
  have hg : |G a / (a * log a ^ 2)| ≤ 10000 := by
    have hp : 0 < a * log a ^ 2 := by
      have : 0 < log a := by linarith
      positivity
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    have g := primitive_bound rh ha
    rw [hs] at g
    dsimp [a] at *
    nlinarith
  change |F a| ≤ _
  rw [F, defect_eq (by linarith), abs_le]
  rw [abs_le] at hg hi
  dsimp [a] at *
  constructor <;> linarith

/-- An elementary margin for absorbing endpoint terms, uniform on the closed ray. -/
theorem log_margin {x : ℝ} (hx : exp 80 ≤ x) :
    80 ≤ log x ∧ 100000000 ≤ x ∧ 30000000000 * log x ^ 2 ≤ √x := by
  have hp := (exp_pos 80).trans_le hx
  have hu := (le_log_iff_exp_le hp).mpr hx
  have h30 : 5000000000000 ≤ exp 30 := by
    rw [show (30:ℝ) = (30:ℕ) * (1:ℝ) by norm_num, exp_nat_mul]
    exact le_trans (by norm_num : (5000000000000:ℝ) ≤ (27/10:ℝ)^30)
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  refine ⟨hu, by linarith [exp_le_exp.mpr (by norm_num : (30:ℝ) ≤ 80)], ?_⟩
  have h := Real.pow_div_factorial_le_exp (log x / 2 - 30) (by linarith) 2
  norm_num [Nat.factorial] at h
  have h' : log x ^ 2 / 128 ≤ exp (log x / 2 - 30) := by nlinarith
  have hs : √x = exp 30 * exp (log x / 2 - 30) := by
    rw [← Real.exp_add, show 30 + (log x / 2 - 30) = log x / 2 by ring,
      ← log_sqrt hp.le, exp_log (by positivity)]
  rw [hs]
  nlinarith [mul_le_mul h30 h' (by positivity) (exp_pos _).le]

private lemma bounds_F (rh : RiemannHypothesis) {x : ℝ} (hx : 100000000 ≤ x) :
    -(61/10) * scale x - 1000000000 ≤ F x ∧ F x ≤ -(11/10) * scale x + 1000000000 := by
  have hc : ContinuousOn scale (Icc 100000000 x) := fun t ht ↦
    (deriv_scale ht.1).continuousAt.continuousWithinAt
  have ha := (abs_le.mp (initial rh).1)
  have hp : 0 ≤ scale 100000000 := by unfold scale; positivity
  have hs := (initial rh).2
  constructor
  · exact image_le_of_deriv_right_le_deriv_boundary
      (f := fun t ↦ -(61/10) * scale t - 1000000000)
      (f' := fun t ↦ -(61/10) * slopeS t)
      ((continuousOn_const.mul hc).sub continuousOn_const)
      (fun t ht ↦ (((deriv_scale ht.1).const_mul _).sub_const _).hasDerivWithinAt)
      (by linarith) (continuous_F hx) (fun t ht ↦ right_F ht.1)
      (fun t ht ↦ (slopes rh ht.1).1) ⟨hx, le_rfl⟩
  · exact image_le_of_deriv_right_le_deriv_boundary (continuous_F hx) (fun t ht ↦ right_F ht.1)
      (B := fun t ↦ -(11/10) * scale t + 1000000000)
      (B' := fun t ↦ -(11/10) * slopeS t)
      (by linarith) ((continuousOn_const.mul hc).add continuousOn_const)
      (fun t ht ↦ (((deriv_scale ht.1).const_mul _).add_const _).hasDerivWithinAt)
      (fun t ht ↦ (slopes rh ht.1).2) ⟨hx, le_rfl⟩

/-- Uniform in the offset. In particular both logarithmic integrals give a
negative remainder of the same order, including at the threshold. -/
theorem signed_transfer (rh : RiemannHypothesis) {x c : ℝ} (hx : exp 80 ≤ x) (hc : |c| ≤ 2) :
    -(25/4) * (√x / log x ^ 2) < defect x - c ∧ defect x - c < -(√x / log x ^ 2) := by
  obtain ⟨hl,ha,hm⟩ := log_margin hx
  have hp : 0 < x := by linarith
  have hl' : 0 < log x := by linarith
  have hs : 30000000000 ≤ √x / log x ^ 2 := (le_div_iff₀ (by positivity)).mpr hm
  have hg : |G x / (x * log x ^ 2)| ≤ (√x / log x ^ 2) / 20 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < x * log x ^ 2), div_le_iff₀ (by positivity)]
    exact (primitive_bound rh ha).trans_eq (by field_simp)
  have hf := bounds_F rh ha
  unfold F scale at hf
  rw [abs_le] at hg hc
  constructor <;> linarith

theorem abs_pv_two : |pvLogIntegral 2| ≤ 2 := by
  have hp := (pvLogIntegral_pos_iff_of_gt_one one_lt_two).mpr
    (by linarith [ramanujanSoldnerConstant_lt])
  rw [abs_of_pos hp]
  exact (strictMonoOn_pvLogIntegral_Ioi_one (show (2:ℝ) ∈ Ioi 1 by norm_num)
    (show exp 1 ∈ Ioi 1 by rw [mem_Ioi]; linarith [exp_one_gt_d9])
    (by linarith [exp_one_gt_d9])).le.trans (by linarith [pvLogIntegral_exp_one_lt])

end MathPapers.VonKochPrimeError
