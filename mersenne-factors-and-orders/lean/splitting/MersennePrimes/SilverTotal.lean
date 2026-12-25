module

public import MersennePrimes.SilverLoss
public import MersennePrimes.TidalLog
import Mathlib.Tactic

/-! The accumulated error through a fixed first power interval is quadratic in its width. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

variable {n m k a b d p q r i j l N R K X L M Z e Q B v Y : ℕ} {S T P U V : Finset ℕ}
variable {c h t u s z D w A δ x y ε β : ℝ} {f g : ℕ → ℝ} {F : ℝ → ℝ}

@[expose] def silverTotal (h : ℝ) (N : ℕ) :=
  ∑ p ∈ N.primesLE, silverRead (mersenne p) (silverHeight p h) / p

theorem silverTotal_eq (N : ℕ) (h : ℝ) :
    (1+h)*(∑ p ∈ N.primesLE, log p/p) - silverTotal h N =
      ∑ p ∈ N.primesLE, (silverHeight p h - silverRead (mersenne p) (silverHeight p h))/p := by
  simp only [silverTotal,silverHeight,mul_sum,← sum_sub_distrib,sub_div,mul_div_assoc]

theorem silverCost (hw : WeightedUpper) (hi : SiftEstimate)
    (hh : PrimeHarmonicEstimate) (hd : JointDensity) (ht : JointMean) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → 2*h ≤ jointSlice →
      ∀ᶠ N : ℕ in atTop,
        0 ≤ (1+h)*(∑ p ∈ N.primesLE, log p/p) - silverTotal h N ∧
        (1+h)*(∑ p ∈ N.primesLE, log p/p) - silverTotal h N ≤ C*h^2*log N := by
  obtain ⟨C,hC,hc⟩ := silverGlobal hw hi hh hd ht
  refine ⟨C,hC,?_⟩
  intro h he hs
  have hu : h ≤ 1 := by linarith [jointSlice_range.2]
  filter_upwards [hc h he hs] with N hn
  rw [silverTotal_eq]
  refine ⟨sum_nonneg fun p hp =>
    (silverLoss (Nat.prime_of_mem_primesLE hp) he.le hu).1,?_⟩
  refine (sum_le_sum fun p hp =>
    (silverLoss (Nat.prime_of_mem_primesLE hp) he.le hu).2).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hn he.le).trans_eq (by ring)

end MersennePrimes
