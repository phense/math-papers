module

public import SignedAbelRemainder.ZeroIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # The x-coordinate integrals, including the discontinuous Chebyshev integrand -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

open VonKochPrimeError.Single
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped ComplexConjugate

open Chebyshev

lemma exp_substitution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℝ} (hx : 2 ≤ x) {f g : ℝ → E}
    (hi : IntervalIntegrable f volume b (log x))
    (h : ∀ t ≥ b, f t = exp t • g (exp t)) :
    IntervalIntegrable g volume 2 x ∧ (∫ t in b..log x, f t) = ∫ y in (2:ℝ)..x, g y := by
  have he : exp b = 2 := exp_log (by norm_num)
  have he' : exp (log x) = x := exp_log (by linarith)
  have hu : b ≤ log x := log_le_log (by norm_num) hx
  have hh : EqOn f (fun t ↦ exp t • (g ∘ exp) t) [[b,log x]] := by
    rw [uIcc_of_le hu]
    exact fun t ht ↦ h t ht.1
  have hint := intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg
    (a := b) (b := log x) (g := g) continuous_exp.continuousOn
    (fun t _ ↦ hasDerivAt_exp t) (fun t _ ↦ (exp_pos t).le)
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (a := b) (b := log x) (g := g) continuous_exp.continuousOn
    (fun t _ ↦ hasDerivAt_exp t) (fun t _ ↦ (exp_pos t).le)
  rw [he,he'] at hint hsub
  exact ⟨hint.mp (IntervalIntegrable.congr (hh.mono uIoc_subset_uIcc) hi),
    (intervalIntegral.integral_congr hh).trans hsub⟩

theorem D_integral (r c : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun y ↦ (theta y - y) / (y * log y ^ r)) volume 2 x ∧
    D r c (log x) = c + ∫ y in (2:ℝ)..x, (theta y - y) / (y * log y ^ r) := by
  have hu : b ≤ log x := log_le_log (by norm_num) hx
  suffices hh : IntervalIntegrable (fun y ↦ (theta y - y) / (y * log y ^ r)) volume 2 x ∧
      weighted r (fun v ↦ theta (exp v) - exp v) (log x) =
        ∫ y in (2:ℝ)..x, (theta y - y) / (y * log y ^ r) from
    ⟨hh.1,congrArg (c + ·) hh.2⟩
  apply exp_substitution hx (diffLocal.mul_wt r _ hu)
  intro t ht
  have hp := b_pos.trans_le ht
  rw [smul_eq_mul,log_exp,wt,rpow_neg hp.le]
  have he := exp_pos t
  have htr := rpow_pos_of_pos hp r
  field_simp

theorem I_integral (r : ℝ) (j : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun y : ℝ ↦ y^(1/(j:ℝ)-1) / log y ^ r) volume 2 x ∧
    I r j (log x) = ∫ y in (2:ℝ)..x, y^(1/(j:ℝ)-1) / log y ^ r := by
  have hu : b ≤ log x := log_le_log (by norm_num) hx
  apply exp_substitution hx (scale_local (speed j) r _ hu)
  intro t ht
  have hp := b_pos.trans_le ht
  have he := exp_pos t
  have htr := rpow_pos_of_pos hp r
  rw [smul_eq_mul,log_exp,rpow_sub_one he.ne',rpow_def_of_pos he,log_exp,scale,
    speed,wt,rpow_neg hp.le,mul_comm (1/(j:ℝ))]
  field_simp

def zeroIntegrand (r : ℝ) (j : ℕ) (i : ZetaZeroIdx) (y : ℝ) : ℂ :=
  (y:ℂ) ^ (zetaZeroVal i / (j:ℂ) - 1) / ((log y ^ r:ℝ):ℂ)

lemma zero_integral (r : ℝ) (j : ℕ) {x : ℝ} (hx : 2 ≤ x) (i : ZetaZeroIdx) :
    IntervalIntegrable (zeroIntegrand r j i) volume 2 x ∧
    zeroTerm r j (log x) i =
      1 / zetaZeroVal i * ∫ y in (2:ℝ)..x, zeroIntegrand r j i y := by
  have hu : b ≤ log x := log_le_log (by norm_num) hx
  have hc : Continuous (fun t ↦ mode i (speed j*t)) := by unfold mode; fun_prop
  have hi := (hc.continuousOn.mul
    (Complex.continuous_ofReal.comp_continuousOn (wt_cont r b_pos hu))).intervalIntegrable
      (μ := volume)
  have he (t : ℝ) (ht : b ≤ t) :
      mode i (speed j*t) * (wt r t:ℂ) = exp t • zeroIntegrand r j i (exp t) := by
    have hp := b_pos.trans_le ht
    have hne := Complex.ofReal_ne_zero.mpr (exp_pos t).ne'
    rw [Complex.real_smul,zeroIntegrand,Complex.cpow_sub _ _ hne,Complex.cpow_one,
      Complex.cpow_def_of_ne_zero hne,← Complex.ofReal_log (exp_pos t).le,log_exp,mode,
      wt,rpow_neg hp.le,Complex.ofReal_inv]
    have hs : zetaZeroVal i * ((speed j*t:ℝ):ℂ) = (t:ℂ) * (zetaZeroVal i/(j:ℂ)) := by
      unfold speed
      push_cast
      ring
    rw [hs]
    have htr := Complex.ofReal_ne_zero.mpr (rpow_pos_of_pos hp r).ne'
    field_simp
  have h := exp_substitution hx (g := zeroIntegrand r j i) hi he
  exact ⟨h.1,congrArg (1 / zetaZeroVal i * ·) h.2⟩

theorem Z_integral (rh : RiemannHypothesis) (r : ℝ) {j : ℕ} (hj : 0 < j) {x : ℝ} (hx : 2 ≤ x) :
    HasSum (fun i ↦ 1 / zetaZeroVal i * ∫ y in (2:ℝ)..x, zeroIntegrand r j i y)
      (Z r j (log x):ℂ) ∧
    Summable (fun i ↦ ‖1 / zetaZeroVal i * ∫ y in (2:ℝ)..x, zeroIntegrand r j i y‖) := by
  have he := (Z_series rh r hj (show b ≤ log x from log_le_log (by norm_num) hx)).1
  have h := he.congr_fun (fun i ↦ (zero_integral r j hx i).2.symm)
  exact ⟨h,h.summable.norm⟩

end
end MathPapers.SignedAbel
