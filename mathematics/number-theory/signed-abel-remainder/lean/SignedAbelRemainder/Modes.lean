module

public import SignedAbelRemainder.Weighted
public import VonKochPrimeError.GapSeries
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Complex.RealDeriv

/-! # The absolutely convergent wave and the differentiable difference of primitives -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

open VonKochPrimeError.Single
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped ComplexConjugate

/-- The zero index remembers repetitions. -/
def amp (k : ℕ) (i : ZetaZeroIdx) : ℂ := 1 / zetaZeroVal i ^ (k+2)

def mode (i : ZetaZeroIdx) (s : ℝ) : ℂ := Complex.exp (zetaZeroVal i * s)

def response (c : ZetaZeroIdx → ℂ) (s : ℝ) : ℂ := ∑' i, c i * mode i s

/-- Bₖ(s) = exp(s/2) Aₖ(s) on RH. -/
def B (k : ℕ) (s : ℝ) : ℝ := (response (amp k) s).re

def C (s : ℝ) : ℝ := (response waveCoeff s).re

def A (k : ℕ) (s : ℝ) : ℝ := (∑' i, amp k i * phase (ordinate i) s).re

lemma amp_norm (k : ℕ) (i : ZetaZeroIdx) :
    ‖amp k i‖ = (‖zetaZeroVal i‖ ^ k)⁻¹ * (‖zetaZeroVal i‖ ^ 2)⁻¹ := by
  rw [amp,norm_div,norm_one,norm_pow,pow_add,one_div,mul_inv]

lemma zero_large (rh : RiemannHypothesis) (i : ZetaZeroIdx) : 4 < ‖zetaZeroVal i‖ := by
  have hp := norm_pos_iff.mpr (Complex.zetaZeroVal_ne_zero i)
  have he := Complex.summable_zetaZeroVal_inv_norm_sq.le_tsum i (fun j _ ↦ by positivity)
  rw [zero_square_mass rh] at he
  have ht := he.trans_lt Complex.ramanujanTau_lt
  rw [← one_div,div_lt_iff₀ (by positivity)] at ht
  nlinarith

lemma amp_le (rh : RiemannHypothesis) (k : ℕ) (i : ZetaZeroIdx) :
    ‖amp k i‖ ≤ (‖zetaZeroVal i‖ ^ 2)⁻¹ := by
  rw [amp_norm]
  exact mul_le_of_le_one_left (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [zero_large rh i])))

lemma amp_summable (rh : RiemannHypothesis) (k : ℕ) : Summable (fun i ↦ ‖amp k i‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (amp_le rh k)
    Complex.summable_zetaZeroVal_inv_norm_sq

lemma A_series (k : ℕ) (s : ℝ) :
    (A k s:ℂ) = ∑' i, amp k i * phase (ordinate i) s := by
  apply Complex.conj_eq_iff_re.mp
  rw [Complex.conj_tsum]
  refine Eq.trans ?_ (Complex.zetaZeroConj.tsum_eq
    (fun i ↦ amp k i * phase (ordinate i) s))
  refine tsum_congr fun i ↦ ?_
  simp only [map_mul,phase_conj,amp,map_div₀,map_one,map_pow,ordinate,
    Complex.zetaZeroVal_zetaZeroConj,Complex.conj_im]

lemma phase_sum (rh : RiemannHypothesis) (k : ℕ) (s : ℝ) :
    HasSum (fun i ↦ amp k i * phase (ordinate i) s) (A k s:ℂ) := by
  rw [A_series]
  exact (Summable.of_norm_bounded (amp_summable rh k)
    (fun i ↦ by rw [norm_mul,phase_norm,mul_one])).hasSum

lemma A_bound (rh : RiemannHypothesis) (k : ℕ) (s : ℝ) :
    |A k s| ≤ Complex.ramanujanTau := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,A_series]
  refine (norm_tsum_le_tsum_norm (phase_sum rh k s).summable.norm).trans ?_
  simp_rw [norm_mul,phase_norm,mul_one]
  rw [← zero_square_mass rh]
  exact (amp_summable rh k).tsum_le_tsum (amp_le rh k) Complex.summable_zetaZeroVal_inv_norm_sq

lemma mode_eq (rh : RiemannHypothesis) (i : ZetaZeroIdx) (s : ℝ) :
    mode i s = (exp (s/2):ℂ) * phase (ordinate i) s := by
  rw [mode, phase,zero_split rh i,Complex.ofReal_exp,← Complex.exp_add]
  push_cast
  ring_nf

lemma mode_norm (rh : RiemannHypothesis) (i : ZetaZeroIdx) (s : ℝ) :
    ‖mode i s‖ = exp (s/2) := by
  rw [mode_eq rh,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]

lemma response_eq (rh : RiemannHypothesis) (c : ZetaZeroIdx → ℂ) (s : ℝ) :
    response c s = (exp (s/2):ℂ) * ∑' i, c i * phase (ordinate i) s := by
  rw [response,← tsum_mul_left]
  exact tsum_congr fun i ↦ by rw [mode_eq rh,mul_left_comm]

lemma response_sum (rh : RiemannHypothesis) {c : ZetaZeroIdx → ℂ}
    (hc : Summable (fun i ↦ ‖c i‖)) (s : ℝ) :
    HasSum (fun i ↦ c i * mode i s) (response c s) :=
  (Summable.of_norm_bounded (hc.mul_right (exp (s/2)))
    (fun i ↦ by rw [norm_mul,mode_norm rh])).hasSum

lemma response_cont (rh : RiemannHypothesis) {c : ZetaZeroIdx → ℂ}
    (hc : Summable (fun i ↦ ‖c i‖)) : Continuous (response c) := by
  simp_rw [funext (response_eq rh c)]
  exact (by fun_prop : Continuous (fun s : ℝ ↦ (exp (s/2):ℂ))).mul
    (continuous_tsum (fun i ↦ continuous_const.mul (phase_continuous (ordinate i))) hc
      (fun i t ↦ by rw [norm_mul,phase_norm,mul_one]))

lemma B_cont (rh : RiemannHypothesis) (k : ℕ) : Continuous (B k) :=
  Complex.continuous_re.comp (response_cont rh (amp_summable rh k))

lemma C_cont (rh : RiemannHypothesis) : Continuous C :=
  Complex.continuous_re.comp (response_cont rh waveCoeff_summable)

lemma B_eq (rh : RiemannHypothesis) (k : ℕ) (s : ℝ) : B k s = exp (s/2)*A k s := by
  rw [B,response_eq rh,Complex.re_ofReal_mul,A]

lemma B_complex (rh : RiemannHypothesis) (k : ℕ) (s : ℝ) :
    (B k s:ℂ) = response (amp k) s := by
  rw [B_eq rh,Complex.ofReal_mul,A_series,response_eq rh]

lemma mode_deriv (i : ZetaZeroIdx) (s : ℝ) :
    HasDerivAt (mode i) (mode i s * zetaZeroVal i) s := by
  refine (((hasDerivAt_id' s).ofReal_comp.const_mul (zetaZeroVal i)).cexp).congr_deriv ?_
  simp [mode]

/-- A derivative may be taken when its coefficient sequence is also summable. -/
theorem response_deriv (rh : RiemannHypothesis) {c d : ZetaZeroIdx → ℂ}
    (hc : Summable (fun i ↦ ‖c i‖)) (hd : Summable (fun i ↦ ‖d i‖))
    (h : ∀ i, c i * zetaZeroVal i = d i) (s : ℝ) :
    HasDerivAt (fun t ↦ (response c t).re) (response d s).re s := by
  have hs : s ∈ Iio (s+1) := by simp
  have ht : HasDerivAt (response c) (response d s) s := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun i t ↦ c i * mode i t) (g' := fun i t ↦ d i * mode i t)
      (hd.mul_right (exp ((s+1)/2))) isOpen_Iio isPreconnected_Iio ?_ ?_ hs
      (response_sum rh hc s).summable hs
    · intro i t _
      exact ((mode_deriv i t).const_mul _).congr_deriv (by rw [← h i]; ring)
    · intro i t ht
      rw [norm_mul,mode_norm rh]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (div_le_div_of_nonneg_right (le_of_lt ht) (by norm_num))) (norm_nonneg _)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ht

/-- Only the difference B₀−C is differentiated term by term. -/
theorem difference_deriv (rh : RiemannHypothesis) (s : ℝ) :
    HasDerivAt (fun t ↦ B 0 t - C t) (C s) s := by
  have hc : Summable (fun i ↦ ‖amp 0 i - waveCoeff i‖) :=
    ((amp_summable rh 0).of_norm.sub waveCoeff_summable.of_norm).norm
  have he : (fun t ↦ B 0 t - C t) = fun t ↦ (response (fun i ↦ amp 0 i - waveCoeff i) t).re := by
    funext t
    unfold B C response
    simp_rw [sub_mul]
    rw [((response_sum rh (amp_summable rh 0) t).summable.tsum_sub
      (response_sum rh waveCoeff_summable t).summable),Complex.sub_re]
  rw [he]
  refine response_deriv rh hc waveCoeff_summable ?_ s
  intro i
  have h0 := Complex.zetaZeroVal_ne_zero i
  have h1 := PaperLib.LSeries.zetaZeroVal_add_one_ne_zero i
  simp only [amp,waveCoeff,Nat.zero_add]
  field_simp
  ring

lemma B_succ_deriv (rh : RiemannHypothesis) (k : ℕ) (s : ℝ) :
    HasDerivAt (B (k+1)) (B k s) s := by
  refine response_deriv rh (amp_summable rh (k+1)) (amp_summable rh k) ?_ s
  intro i
  have h0 := Complex.zetaZeroVal_ne_zero i
  rw [amp,amp,show k+1+2 = k+2+1 by omega,pow_succ]
  field_simp

end
end MathPapers.SignedAbel
