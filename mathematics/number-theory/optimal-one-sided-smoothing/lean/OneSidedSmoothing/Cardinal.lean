module

public import OneSidedSmoothing.Angular
public import Mathlib.Analysis.Fourier.PoissonSummation

/-!
# The cardinal triangle and its squared Fourier multiplier
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


def tent (x : ℝ) : ℝ := max (1-|x|) 0

def factor (t : ℝ) : ℝ :=
  if t = 0 then 1 else ‖1-wave t 1‖^2/t^2

theorem tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_right _ _

theorem tent_zero {x : ℝ} (h : 1 ≤ |x|) : tent x = 0 := max_eq_right (by linarith)

theorem tent_cont : Continuous tent := by unfold tent; fun_prop

theorem factor_nonneg (t : ℝ) : 0 ≤ factor t := by unfold factor; split <;> positivity

theorem factor_le (t : ℝ) (ht : t ≠ 0) : factor t ≤ 4/t^2 := by
  rw [factor,ite_eq_right ht]
  gcongr
  have hh : ‖1-wave t 1‖ ≤ 1+1 := by simpa using norm_sub_le 1 (wave t 1)
  nlinarith [norm_nonneg (1-wave t 1)]

def piece (c s : ℂ) (x : ℝ) := Complex.exp (c*x)*(1+s*x)

def antideriv (c s : ℂ) (x : ℝ) :=
  Complex.exp (c*x) * ((1+s*x)/c - s/c^2)

theorem antideriv_deriv {c : ℂ} (hc : c ≠ 0) (s : ℂ) (x : ℝ) :
    HasDerivAt (antideriv c s) (piece c s x) x := by
  have hd := (hasDerivAt_id' x).ofReal_comp
  convert ((hd.const_mul c).cexp).mul
    ((((hd.const_mul s).const_add 1).div_const c).sub_const (s/c^2)) using 1
  · rfl
  simp only [piece,Complex.ofReal_one]
  field_simp
  ring

theorem piece_integral (c s : ℂ) (a b : ℝ) :
    (∫ x in a..b, piece c s x) =
      if c = 0 then (b:ℂ)-a+s*(b^2-a^2)/2 else antideriv c s b - antideriv c s a := by
  split
  · next hc =>
    subst c
    simp only [piece,zero_mul,Complex.exp_zero,one_mul]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((show Continuous (fun x : ℝ ↦ s * (x:ℂ)) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal,integral_id]
    rw [Complex.real_smul]
    push_cast
    ring
  · next hc =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ antideriv_deriv hc s x)
      ((show Continuous (piece c s) by unfold piece; fun_prop).intervalIntegrable _ _)

theorem hat_tent_split (t : ℝ) :
    hat tent t = (∫ x in (-1:ℝ)..0, piece (t*Complex.I) 1 x) +
      (∫ x in (0:ℝ)..1, piece (t*Complex.I) (-1) x) := by
  let f (x : ℝ) := wave t x * (tent x:ℂ)
  have hc : Continuous f := by
    have := tent_cont
    unfold f wave
    fun_prop
  have hs : ∀ x ∉ Ioc (-1:ℝ) 1, f x = 0 := by
    intro x hn
    have h : 1 ≤ |x| := by
      by_contra! h
      exact hn ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
    simp [f,tent_zero h]
  change (∫ x, f x) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-1:ℝ) 1)
    hs,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1)]
  congr 1
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)] at hx
    have he : tent x = 1+x := by
      rw [tent,abs_of_nonpos hx.2,max_eq_left (by linarith [hx.1])]
      ring
    simp [f,wave,he,piece, mul_right_comm (t:ℂ) Complex.I (x:ℂ)]
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    have he : tent x = 1-x := by
      rw [tent,abs_of_nonneg hx.1,max_eq_left (by linarith [hx.2])]
    simp [f,wave,he,piece, mul_right_comm (t:ℂ) Complex.I (x:ℂ),sub_eq_add_neg]

theorem hat_tent (t : ℝ) : hat tent t = factor t := by
  rw [hat_tent_split,piece_integral,piece_integral]
  by_cases ht : t = 0
  · subst t
    norm_num [factor]
  have hc : (t:ℂ)*Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have he : ((‖1-wave t 1‖^2:ℝ):ℂ) =
      2-Complex.exp (t*Complex.I)-Complex.exp (-(t*Complex.I)) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sub,map_one,wave_conj]
    have hi := Complex.exp_add (t*Complex.I) (-(t*Complex.I))
    rw [add_neg_cancel,Complex.exp_zero] at hi
    simp only [wave,Complex.ofReal_one,mul_one,Complex.ofReal_neg,neg_mul]
    linear_combination -hi
  rw [ite_eq_right hc,ite_eq_right hc,factor,ite_eq_right ht,Complex.ofReal_div,he]
  simp only [antideriv,Complex.ofReal_one,Complex.ofReal_zero,Complex.ofReal_neg,
    mul_zero,mul_one,mul_neg,Complex.exp_zero,Complex.ofReal_pow]
  have ht' := Complex.ofReal_ne_zero.mpr ht
  field_simp
  ring_nf
  simp [Complex.I_sq]

end Histogram

end MathPapers.OneSidedSmoothing
