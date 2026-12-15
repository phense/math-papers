module

public import OneSidedSmoothing.PrimeInfimum
public import PaperLib.NumberTheory.LSeries.ChebyshevPsi1

/-!
# Unit differences of the integrated zero sum
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

open Complex (ZetaZeroIdx zetaZeroVal)
open PaperLib.LSeries

def zetaTerm (x : ℝ) (i : ZetaZeroIdx) :=
  (x : ℂ) ^ (zetaZeroVal i + 1) / (zetaZeroVal i * (zetaZeroVal i + 1))

def zetaSecant (x s : ℝ) (i : ZetaZeroIdx) := zetaTerm (x+s) i - zetaTerm x i

def zeroPart (x : ℝ) := (∑' i, zetaTerm x i).re

def secantSum (x s r : ℝ) :=
  ∑' i, zetaSecant x s i * (r : ℂ) ^ zetaZeroVal i

variable {x r s : ℝ}

theorem Side.between (hs : Side s) : -1 ≤ s ∧ s ≤ 1 := abs_le.mp hs.abs.le

theorem Side.summable (hs : Side s) (hx : 1 < x) :
    Summable (zetaSecant x s) :=
  (summable_psi1_zeroTerm (by linarith [hs.between.1] : 0 < x+s)).sub
    (summable_psi1_zeroTerm (by linarith : 0 < x))

theorem secant_integral (x s : ℝ) (i : ZetaZeroIdx) :
    zetaSecant x s i = (∫ t in x..x+s, (t : ℂ) ^ zetaZeroVal i) / zetaZeroVal i := by
  have hr := (Complex.zetaZeroVal_mem_criticalStrip i).1
  rw [integral_cpow (Or.inl (by linarith : -1 < (zetaZeroVal i).re)),zetaSecant,
    zetaTerm,zetaTerm,← sub_div,div_div,mul_comm (zetaZeroVal i + 1)]

theorem Side.secant_norm (hs : Side s) (hx : 1 < x)
    (hRH : RiemannHypothesis) (i : ZetaZeroIdx) :
    ‖zetaSecant x s i‖ ≤ (√x+1) / ‖zetaZeroVal i‖ := by
  have hh : ‖∫ t in x..x+s, (t : ℂ)^zetaZeroVal i‖ ≤ (√x+1) * |x+s-x| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht ↦ ?_)
    have ht' : 0 < t := lt_trans (lt_min (by linarith) (by linarith [hs.between.1])) ht.1
    have hu : t ≤ x+1 := ht.2.trans (max_le (by linarith) (by linarith [hs.between.2]))
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht',Complex.zetaZeroVal_re_eq_half_of_rh hRH,
      ← Real.sqrt_eq_rpow,Real.sqrt_le_left (by positivity)]
    nlinarith [sqrt_nonneg x,sq_sqrt (by linarith : 0 ≤ x)]
  rw [add_sub_cancel_left,hs.abs,mul_one] at hh
  rw [secant_integral,norm_div]
  exact div_le_div_of_nonneg_right hh (norm_nonneg _)

theorem term_mul (hx : 0 < x) (hr : 0 < r) (i : ZetaZeroIdx) :
    zetaTerm (x*r) i / (r : ℂ) = zetaTerm x i * (r : ℂ) ^ zetaZeroVal i := by
  have h : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [zetaTerm,zetaTerm,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hx.le hr.le,
    Complex.cpow_add _ _ h, Complex.cpow_one]
  field_simp

theorem Side.secant_identity (hs : Side s) (hx : 1 < x) (hr : 0 < r) :
    (zeroPart ((x+s)*r) - zeroPart (x*r)) / r = (secantSum x s r).re := by
  have ha := zero_lt_one.trans hx
  have hb : 0 < x+s := by linarith [hs.between.1]
  have hi : Summable (zetaTerm ((x+s)*r)) := summable_psi1_zeroTerm (mul_pos hb hr)
  have hj : Summable (zetaTerm (x*r)) := summable_psi1_zeroTerm (mul_pos ha hr)
  have he : ((∑' i, zetaTerm ((x+s)*r) i) - ∑' i, zetaTerm (x*r) i) / (r : ℂ)
      = secantSum x s r := by
    rw [← hi.tsum_sub hj,← tsum_div_const,secantSum]
    refine tsum_congr fun i ↦ ?_
    rw [sub_div,term_mul hb hr,term_mul ha hr,zetaSecant,sub_mul]
  rw [← he,Complex.div_ofReal_re, Complex.sub_re]
  rfl

end Prime

end MathPapers.OneSidedSmoothing
