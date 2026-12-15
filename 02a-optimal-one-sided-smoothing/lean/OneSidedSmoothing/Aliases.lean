module

public import OneSidedSmoothing.Cardinal
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Poisson summation with nonnegative weights on each frequency class
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram

open Asymptotics

def freq (t : ℝ) (k : ℤ) := t - 2*π*k

def modulate (t x : ℝ) : ℂ := wave t x * (tent x:ℂ)

theorem modulate_transform (t s : ℝ) :
    𝓕 (modulate t) s = (factor (t-2*π*s):ℂ) := by
  rw [← hat_tent,Real.fourier_eq',hat]
  congr 1
  funext x
  rw [modulate,smul_eq_mul,← mul_assoc,wave,wave,← Complex.exp_add,Real.inner_apply]
  push_cast
  ring_nf

theorem modulate_decay (t : ℝ) :
    modulate t =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-(2:ℝ))) := by
  refine isBigO_iff.mpr ⟨0,?_⟩
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with x hx
  rw [Real.norm_eq_abs] at hx
  simp [modulate,tent_zero hx]

theorem freq_far (t : ℝ) {x : ℝ} (hx : |t|+1 ≤ |x|) :
    |x| ≤ |t-2*π*x| := by
  have he := abs_add_le (2*π*x-t) t
  rw [sub_add_cancel,abs_mul,abs_of_pos (by positivity : 0 < 2*π),abs_sub_comm] at he
  nlinarith [Real.pi_gt_three, abs_nonneg x,abs_nonneg t]

theorem factor_summable (t : ℝ) : Summable (fun k : ℤ ↦ factor (freq t k)) := by
  have he : (fun x : ℝ ↦ factor (t-2*π*x)) =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-(2:ℝ))) := by
    refine isBigO_iff.mpr ⟨4,?_⟩
    filter_upwards [tendsto_norm_cocompact_atTop.eventually
      (eventually_ge_atTop (|t|+1))] with x hx
    rw [Real.norm_eq_abs] at hx
    have hh := freq_far t hx
    have hx' : 0 < |x| := by linarith [abs_nonneg t]
    have hn := abs_pos.mp (hx'.trans_le hh)
    rw [Real.norm_of_nonneg (factor_nonneg _),Real.norm_of_nonneg (by positivity :
      0 ≤ |x|^(-(2:ℝ))), Real.rpow_neg (abs_nonneg _),Real.rpow_two,← div_eq_mul_inv]
    refine (factor_le _ hn).trans ?_
    rw [← sq_abs (t-2*π*x)]
    gcongr
  exact summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ) < 2))
    (he.comp_tendsto Int.tendsto_coe_cofinite)

theorem freq_wave (t : ℝ) (k : ℤ) (x : ℝ) :
    fourier k ((-x : ℝ) : UnitAddCircle) * wave t x = wave (freq t k) x := by
  rw [fourier_coe_apply,wave,wave,← Complex.exp_add,freq]
  push_cast
  ring_nf

theorem cardinal_sum (t x : ℝ) :
    (∑' j : ℤ, wave t j * (tent (x-j):ℂ)) =
      ∑' k : ℤ, (factor (freq t k):ℂ) * wave (freq t k) x := by
  have hs : Summable (fun k : ℤ ↦ 𝓕 (modulate t) k) := by
    apply (factor_summable t).of_norm_bounded
    intro k
    rw [modulate_transform,Complex.norm_real,Real.norm_of_nonneg (factor_nonneg _)]
    exact le_rfl
  have hc : Continuous (modulate t) := by
    have := tent_cont
    unfold modulate wave
    fun_prop
  have he := congrArg (fun z : ℂ ↦ z * wave t x)
    (Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc
      (by norm_num : (1:ℝ) < 2) (modulate_decay t) hs (-x))
  simp only [← tsum_mul_right] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply tsum_congr
    intro j
    rw [modulate,mul_right_comm,← wave_add,neg_add_cancel_comm]
    rw [show -x+(j:ℝ) = -(x-j) by ring,tent,tent,abs_neg]
  · apply tsum_congr
    intro k
    rw [mul_assoc,modulate_transform,freq_wave]
    rfl

theorem partition_unity (t : ℝ) : ∑' k : ℤ, factor (freq t k) = 1 := by
  have he := cardinal_sum t 0
  rw [tsum_eq_single (0:ℤ)] at he
  · simp only [Int.cast_zero,wave_zero,zero_sub,show tent (-0) = 1 by simp [tent],
      Complex.ofReal_one,mul_one,← Complex.ofReal_tsum] at he
    exact Complex.ofReal_injective (by simpa using he.symm)
  · intro j hj
    have hh : (1:ℝ) ≤ |0-(j:ℝ)| := by
      rw [zero_sub,abs_neg]
      exact_mod_cast Int.one_le_abs hj
    rw [tent_zero hh,Complex.ofReal_zero,mul_zero]

theorem freq_periodic (t : ℝ) (k j : ℤ) :
    wave (freq t k) j = wave t j := by
  rw [wave,wave,freq]
  push_cast
  rw [show ((t:ℂ)-2*↑π*k)*j*Complex.I =
    t*j*Complex.I + (↑(-(k*j):ℤ):ℂ)*(2*↑π*Complex.I) by push_cast; ring,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

end Histogram

end MathPapers.OneSidedSmoothing
