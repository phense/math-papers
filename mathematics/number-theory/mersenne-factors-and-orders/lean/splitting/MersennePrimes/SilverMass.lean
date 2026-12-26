module

public import MersennePrimes.SilverPairs
import Mathlib.Tactic

/-! A weighted dyadic estimate with every distinct divisor charged separately. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

variable {n m k a b d p q r i j l N R K X L M Z e Q B v Y : ℕ} {S T P U V : Finset ℕ}
variable {c h t u s z D w A δ x y ε β : ℝ} {f g : ℕ → ℝ} {F : ℝ → ℝ}

@[expose] def silverCharge (p : ℕ) (h : ℝ) :=
  ((silverFactors p h).card:ℝ) * (log p / p)

theorem silverCharge_nonneg (p : ℕ) (h : ℝ) : 0 ≤ silverCharge p h := by
  unfold silverCharge
  have : 0 ≤ log (p:ℝ) := Real.log_natCast_nonneg p
  positivity

theorem silverWeight (hx : 2 ≤ x) (h : ℝ) :
    (∑ p ∈ orderDyad x, silverCharge p h) ≤
      (∑ p ∈ orderDyad x, ((silverFactors p h).card:ℝ)) * (2 * log x / x) := by
  have hx₀ : 0 < x := by linarith
  rw [sum_mul]
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  obtain ⟨_,hl,hu⟩ := (mem_orderDyad hx₀.le).mp hp
  refine (div_le_div_of_nonneg_left (log_natCast_nonneg p) hx₀ hl.le).trans ?_
  apply div_le_div_of_nonneg_right _ hx₀.le
  calc
    _ ≤ log (2*x) := log_le_log (hx₀.trans hl) hu
    _ = log 2 + log x := log_mul (by norm_num) hx₀.ne'
    _ ≤ _ := by linarith [log_le_log (by norm_num) hx]

theorem silverDepth (hx : 2 ≤ x) (hh : 0 ≤ h) (hs : 2*h ≤ jointSlice) :
    (⌊(2*x)^h⌋₊:ℝ) ≤ jointDepth x := by
  have hx₀ : 1 ≤ x := by linarith
  refine (Nat.floor_le (Real.rpow_nonneg (by linarith : 0 ≤ 2*x) h)).trans ?_
  calc
    _ ≤ (x^2)^h := rpow_le_rpow (by linarith) (by nlinarith) hh
    _ = x^(2*h) := by rw [Real.rpow_mul (by linarith : 0 ≤ x),Real.rpow_two]
    _ ≤ _ := rpow_le_rpow_of_exponent_le hx₀ hs

theorem silverScale (hx : 2 ≤ x) (hh : 0 ≤ h) (ht : 3/2 ≤ (2*x)^h)
    (hA : 0 < A) :
    A*(x/(log x)^2)*(log ⌊(2*x)^h⌋₊+1)*(2*log x/x) ≤
      4*A*(1+1/log (3/2))*h := by
  have hx₀ : 0 < x := by linarith
  have hl := log_pos (by linarith : 1 < x)
  have hc := log_pos (by norm_num : (1:ℝ) < 3/2)
  have hv := jointLog_floor ht
  rw [log_rpow (by positivity),log_mul (by norm_num) hx₀.ne'] at hv
  have hb : log ⌊(2*x)^h⌋₊ + 1 ≤ (1+1/log (3/2))*(h*(2*log x)) :=
    hv.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by linarith [log_le_log (by norm_num) hx]) hh) (by positivity))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ A*(x/(log x)^2))) (by positivity : 0 ≤ 2*log x/x)).trans_eq ?_
  field_simp
  ring

end MersennePrimes
