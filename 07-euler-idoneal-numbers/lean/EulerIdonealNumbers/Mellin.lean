module

public import EulerIdonealNumbers.Gaussian
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Quadratic
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import Mathlib.Tactic.FieldSimp

/-!
# Mellin transform of the ideal Gaussian

The variable x is u² in the paper. The factor 2 matches the normalization
of the complex gamma factor in the completed Hecke L-function.
-/

@[expose] public section

namespace MathPapers.EulerIdonealNumbers.Central

open NumberField MeasureTheory Set Complex
open scoped nonZeroDivisors Real
noncomputable section

def traceSum (K : Type) [Field K] [NumberField K] (b x : ℝ) : ℂ :=
  2 * (idealSum K b (Real.sqrt x) : ℂ)

def rate (b : ℝ) := π / (Real.exp b)^2

variable (K : Type) [Field K] [NumberField K]

theorem mellin_traceSum (b : ℝ) {s : ℂ} (hs : 1 < s.re) :
    mellin (traceSum K b) s = 2 * Gamma s / (rate b : ℂ)^s * dedekindZeta K s := by
  have : Countable (Ideal (𝓞 K))⁰ := by
    apply Set.countable_univ_iff.mp
    exact (summable_weight (K := K) b 1 zero_lt_one).countable_support.mono
      fun _ _ ↦ (Real.exp_pos _).ne'
  let n (I : (Ideal (𝓞 K))⁰) : ℝ := Ideal.absNorm I.val
  have hn (I : (Ideal (𝓞 K))⁰) : 0 < n I := Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)
  have hc : 0 < rate b := by unfold rate; positivity
  have hsum : Summable (fun I ↦ ‖(2:ℂ)‖ / (rate b * n I)^s.re) := by
    refine ((TauCeti.summable_absNorm_rpow_ideal_iff (K := K)).mpr hs
      |>.mul_left (‖(2:ℂ)‖ / rate b ^ s.re)).congr fun I ↦ ?_
    rw [Real.mul_rpow hc.le (hn I).le, Real.rpow_neg (Nat.cast_nonneg _) _, ← div_eq_mul_inv,
      ← div_div]
  have hF (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) :
      HasSum (fun I ↦ (2:ℂ) * Real.exp (-(rate b * n I) * x)) (traceSum K b x) := by
    have hu := Real.sqrt_pos.mpr (show 0 < x from hx)
    have h := (Complex.summable_ofReal.mpr (summable_weight (K := K) b _ hu)).hasSum.mul_left 2
    rw [traceSum,idealSum,Complex.ofReal_tsum]
    convert h using 1
    funext I
    simp only [weight,rate,n,div_pow,Real.sq_sqrt hx.le]
    congr 3
    ring
  have hm := hasSum_mellin (fun I ↦ Or.inr (mul_pos hc (hn I))) (zero_lt_one.trans hs) hF hsum
  have ht := (TauCeti.summable_idealTerm_one_iff (K := K) |>.mpr hs).hasSum
  rw [TauCeti.dedekindZeta_eq_LSeries_normCoeff_one, (TauCeti.regroupByNorm K ht).LSeries_eq]
  refine hm.unique ?_
  convert ht.mul_left (2 * Gamma s / (rate b : ℂ)^s) using 1
  funext I
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le (hn I).le, TauCeti.idealTerm_def]
  simp only [n, Complex.ofReal_natCast, Pi.one_apply]
  ring

theorem traceSum_converges (b : ℝ) : MellinConvergent (traceSum K b) 2 := by
  by_contra hn
  have hz : mellin (traceSum K b) 2 = 0 := integral_undef hn
  have hs : 1 < (2:ℂ).re := by norm_num
  rw [mellin_traceSum K b hs] at hz
  have hc : 0 < rate b := by unfold rate; positivity
  exact mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero
    (Gamma_ne_zero_of_re_pos (zero_lt_one.trans hs))) (by
      rw [Ne, cpow_eq_zero_iff, not_and_or]; exact Or.inl (ofReal_ne_zero.mpr hc.ne')))
    (TauCeti.dedekindZeta_ne_zero_of_one_lt_re hs) hz

end
end MathPapers.EulerIdonealNumbers.Central
