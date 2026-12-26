module

public import MersennePrimes.SilverShort
import Mathlib.Tactic

/-! A second power increment in the loss of the truncated logarithmic sum. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

variable {n m k a b d p q r i j l N R K X L M Z e Q B v Y : ℕ} {S T P U V : Finset ℕ}
variable {c h t u s z D w A δ x y ε β : ℝ} {f g : ℕ → ℝ} {F : ℝ → ℝ}

theorem silverFormula (hp : p.Prime) (hh : 0 ≤ h) (hs : h ≤ 1) :
    silverHeight p h - silverRead (mersenne p) (silverHeight p h) =
      ∑ q ∈ silverFactors p h, (silverHeight p h - log q) := by
  have hm := one_lt_mersenne.mpr hp.one_lt
  have he : 1 ∈ (mersenne p).divisors := Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
  have hl : 0 ≤ silverHeight p h := mul_nonneg (by positivity) (log_natCast_nonneg p)
  rw [silverRead,← add_sum_erase _ _ he,ArithmeticFunction.moebius_apply_one,
    Int.cast_one,one_mul,Nat.cast_one,log_one,sub_zero,max_eq_left hl,sub_add_cancel_left,
    ← sum_neg_distrib,silverShort hp hs,sum_filter]
  refine sum_congr rfl fun d hd => ?_
  split_ifs with hle
  · have hu : d.Prime :=
      (Nat.mem_primeFactors.mp (mem_filter.mp
        (show d ∈ silverFactors p h from (silverShort hp hs).symm ▸
          mem_filter.mpr ⟨hd,hle⟩)).1).1
    rw [ArithmeticFunction.moebius_apply_prime hu,Int.cast_neg,Int.cast_one,
      neg_one_mul,neg_neg,max_eq_left (sub_nonneg.mpr hle)]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hle)),mul_zero,neg_zero]

theorem silverLoss (hp : p.Prime) (hh : 0 ≤ h) (hs : h ≤ 1) :
    0 ≤ (silverHeight p h - silverRead (mersenne p) (silverHeight p h))/p ∧
    (silverHeight p h - silverRead (mersenne p) (silverHeight p h))/p ≤
      h * silverCharge p h := by
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [silverFormula hp hh hs]
  constructor
  · refine div_nonneg (sum_nonneg fun q hq => sub_nonneg.mpr ?_) hp₀.le
    rw [silverShort hp hs] at hq
    exact (mem_filter.mp hq).2
  calc
    _ ≤ (∑ _q ∈ silverFactors p h, h*log p)/p := by
      refine div_le_div_of_nonneg_right (sum_le_sum fun q hq => ?_) hp₀.le
      have hu := (cofactorIndex_eq hp (mem_filter.mp hq).1).2.1
      have hv := log_le_log hp₀ (Nat.cast_le.mpr hu.le)
      unfold silverHeight
      linarith
    _ = _ := by rw [sum_const,nsmul_eq_mul,silverCharge]; ring

end MersennePrimes
