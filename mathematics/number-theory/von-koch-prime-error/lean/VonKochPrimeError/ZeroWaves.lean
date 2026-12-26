module

public import VonKochPrimeError.PrimePowers
public import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
public import PaperLib.NumberTheory.LSeries.ChebyshevPsi1
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# An absolutely convergent wave for the first prime integral

Zeros are indexed with multiplicity. On the critical line the
coefficient of each phase is 1/(ρ(ρ+1)). Its absolute sum is bounded
by the reciprocal square mass, uniformly in logarithmic time.
-/

@[expose] public section
open Real Set Filter Chebyshev MeasureTheory
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped Topology ComplexConjugate

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

lemma countable_indices : Countable ZetaZeroIdx := by
  refine countable_univ_iff.mp
    (Complex.summable_zetaZeroVal_inv_norm_sq.countable_support.mono ?_)
  intro i _
  exact inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (Complex.zetaZeroVal_ne_zero i)))

def phase (γ t : ℝ) : ℂ := Complex.exp (((γ*t:ℝ):ℂ)*Complex.I)

lemma phase_norm (γ t : ℝ) : ‖phase γ t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phase_add (γ s t : ℝ) : phase γ (s+t) = phase γ s * phase γ t := by
  rw [phase,phase,phase,← Complex.exp_add]
  push_cast
  ring_nf

lemma phase_sub (γ s t : ℝ) : phase γ (s-t) = phase γ s / phase γ t := by
  rw [phase,phase,phase,← Complex.exp_sub]
  push_cast
  ring_nf

lemma phase_continuous (γ : ℝ) : Continuous (phase γ) := by unfold phase; fun_prop

def ordinate (i : ZetaZeroIdx) : ℝ := (zetaZeroVal i).im

def waveCoeff (i : ZetaZeroIdx) : ℂ := 1 / (zetaZeroVal i * (zetaZeroVal i+1))

def wave (t : ℝ) : ℂ := ∑' i, waveCoeff i * phase (ordinate i) t

theorem waveCoeff_norm (i : ZetaZeroIdx) :
    ‖waveCoeff i‖ ≤ (‖zetaZeroVal i‖ ^ 2)⁻¹ := by
  have hn := norm_pos_iff.mpr (Complex.zetaZeroVal_ne_zero i)
  rw [waveCoeff,norm_div,norm_one,one_div,norm_mul,sq]
  exact inv_anti₀ (mul_pos hn hn) (mul_le_mul_of_nonneg_left
    (PaperLib.LSeries.norm_zetaZeroVal_le_norm_add_one i) hn.le)

theorem waveCoeff_summable : Summable (fun i => ‖waveCoeff i‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) waveCoeff_norm
    Complex.summable_zetaZeroVal_inv_norm_sq

theorem wave_summable (t : ℝ) : Summable (fun i => waveCoeff i * phase (ordinate i) t) :=
  Summable.of_norm_bounded waveCoeff_summable (fun i => by rw [norm_mul,phase_norm,mul_one])

theorem wave_continuous : Continuous wave :=
  continuous_tsum (fun i => continuous_const.mul (phase_continuous (ordinate i)))
    waveCoeff_summable (fun i t => by rw [norm_mul,phase_norm,mul_one])

theorem zero_square_mass (rh : RiemannHypothesis) :
    (∑' i, (‖zetaZeroVal i‖ ^ 2)⁻¹) = Complex.ramanujanTau := by
  have h (i : ZetaZeroIdx) :
      (‖zetaZeroVal i‖ ^ 2)⁻¹ = 2 * ((zetaZeroVal i)⁻¹).re := by
    rw [Complex.inv_re,Complex.normSq_eq_norm_sq,Complex.zetaZeroVal_re_eq_half_of_rh rh]
    ring
  simp_rw [h]
  rw [tsum_mul_left,Complex.tsum_re_inv_zetaZeroVal,Complex.ramanujanTau_def]
  ring

theorem wave_bound (rh : RiemannHypothesis) (t : ℝ) :
    ‖wave t‖ ≤ Complex.ramanujanTau := by
  refine (norm_tsum_le_tsum_norm (wave_summable t).norm).trans ?_
  simp_rw [norm_mul,phase_norm,mul_one]
  rw [← zero_square_mass rh]
  exact waveCoeff_summable.tsum_le_tsum waveCoeff_norm Complex.summable_zetaZeroVal_inv_norm_sq

lemma zero_split (rh : RiemannHypothesis) (i : ZetaZeroIdx) :
    zetaZeroVal i = 1/2 + (ordinate i:ℂ)*Complex.I := by
  rw [← Complex.re_add_im (zetaZeroVal i),Complex.zetaZeroVal_re_eq_half_of_rh rh]
  unfold ordinate
  push_cast
  rfl

theorem primitive_wave (rh : RiemannHypothesis) (t : ℝ) :
    (∑' i, ((exp t:ℂ) ^ (zetaZeroVal i + 1)) /
      (zetaZeroVal i * (zetaZeroVal i + 1))) =
      ((exp t * exp (t/2):ℝ):ℂ) * wave t := by
  rw [wave,← tsum_mul_left]
  refine tsum_congr fun i => ?_
  have he : (exp t:ℂ) ^ (zetaZeroVal i + 1) =
      ((exp t * exp (t/2):ℝ):ℂ) * phase (ordinate i) t := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (exp_pos _).ne'),
      ← Complex.ofReal_log (exp_pos t).le,log_exp,phase,zero_split rh i,
      Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
    push_cast
    ring_nf
  rw [he,waveCoeff]
  ring

theorem riesz_expansion (rh : RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 2 ≤ exp t →
      let x := exp t
      |x^2/2 - riesz x - (x*x^((1:ℝ)/2))*(2/3+(wave t).re) -
        3/4*(x*x^((1:ℝ)/3))| ≤ B * (x*x^((3:ℝ)/10)) := by
  obtain ⟨B,hB,h⟩ := riesz_powers rh
  let L := log (2*π)
  let d := (logDeriv riemannZeta (-1)).re
  refine ⟨B+|L|+|d|+1,by positivity,fun t ht => ?_⟩
  let x := exp t
  have hp := exp_pos t
  have hx : 1 < x := one_lt_two.trans_le ht
  have he := h x ht
  have hv := PaperLib.LSeries.chebyshev_psi1_explicit_formula hx
  rw [primitive_wave rh t,Complex.re_ofReal_mul,
    exp_half,sqrt_eq_rpow] at hv
  rw [hv] at he
  have ha := (PaperLib.LSeries.abs_trivialZeroTerm_le ht).trans ((div_le_one hp).mpr ht)
  have hg : x ≤ x*x^((3:ℝ)/10) := le_mul_of_one_le_right hp.le (one_le_rpow hx.le (by norm_num))
  have hl : |x*L| ≤ |L| * (x*x^((3:ℝ)/10)) := by
    rw [abs_mul,abs_of_pos hp,mul_comm x]
    exact mul_le_mul_of_nonneg_left hg (abs_nonneg _)
  have hd : |d| ≤ |d| * (x*x^((3:ℝ)/10)) := le_mul_of_one_le_right (abs_nonneg _) (hx.le.trans hg)
  have hw := hx.le.trans hg
  rw [abs_le] at he ha hl
  dsimp only [x,L,d] at *
  rw [abs_le]
  constructor <;> linarith [le_abs_self (logDeriv riemannZeta (-1)).re,
    neg_le_abs (logDeriv riemannZeta (-1)).re]

/-- Leading terms of the derivative of the unscaled deficit. -/
def leading (t : ℝ) : ℝ :=
  exp (-(1/2)*t) * (4/3 + 2*(wave t).re) + 3/2 * exp (-(2/3)*t)

lemma leading_continuous : Continuous leading := by
  have hc := Complex.continuous_re.comp wave_continuous
  unfold leading
  exact Continuous.add (Continuous.mul (by fun_prop)
    (continuous_const.add (continuous_const.mul hc))) (by fun_prop)

lemma power_decay (t a : ℝ) : exp t ^ a / exp t = exp ((a-1)*t) := by
  rw [← rpow_sub_one (exp_pos t).ne',rpow_def_of_pos (exp_pos t),log_exp,mul_comm]

/-- In particular the error decays faster than the cube term. -/
theorem derivative_expansion (rh : RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 2 ≤ exp t →
      |1 - accumulate rate t - leading t| ≤ B * exp (-(7/10)*t) := by
  obtain ⟨B,hB,h⟩ := riesz_expansion rh
  refine ⟨2*B,by positivity,fun t ht => ?_⟩
  have hp := exp_pos t
  have hx := h t ht
  dsimp only at hx
  rw [rate_eq,leading,show -(1/2:ℝ) = 1/2-1 by ring,show -(2/3:ℝ) = 1/3-1 by ring,
    show -(7/10:ℝ) = 3/10-1 by ring,← power_decay,← power_decay,← power_decay]
  rw [abs_le] at hx ⊢
  constructor <;> field_simp <;> linarith

end
end MathPapers.VonKochPrimeError.Single
