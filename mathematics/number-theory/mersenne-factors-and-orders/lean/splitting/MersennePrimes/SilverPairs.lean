module

public import MersennePrimes.JointReal
import Mathlib.Tactic

/-! Keep every small prime divisor, including simultaneous hits at one exponent. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

variable {n m k a b d p q r i j l N R K X L M Z e Q B v Y : ℕ} {S T P U V : Finset ℕ}
variable {c h t u s z D w A δ x y ε β : ℝ} {f g : ℕ → ℝ} {F : ℝ → ℝ}

@[expose] def silverFactors (p : ℕ) (h : ℝ) :=
  (mersenne p).primeFactors.filter fun q : ℕ => (q:ℝ) ≤ (p:ℝ)^h * p

theorem silverCover (hp : p.Prime) (hh : 0 ≤ h) (hx : (p:ℝ) ≤ x) :
    (silverFactors p h).card ≤ ((Icc 1 ⌊x^h⌋₊).filter fun m =>
      p*m+1 ∈ (mersenne p).primeFactors).card := by
  apply card_le_card_of_injOn (cofactorIndex p)
  · intro q hq
    obtain ⟨hd,hb⟩ := mem_filter.mp hq
    obtain ⟨hm,_,he⟩ := cofactorIndex_eq hp hd
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,Nat.le_floor ?_⟩,by rwa [he]⟩
    have hu : (0:ℝ) < p := by exact_mod_cast hp.pos
    refine le_trans ?_ (rpow_le_rpow hu.le hx hh)
    apply (mul_le_mul_iff_left₀ hu).mp
    rw [mul_comm _ (p:ℝ)]
    exact le_trans (by exact_mod_cast (show p*cofactorIndex p q ≤ q by omega)) hb
  · intro q hq r hr he
    have ha := (cofactorIndex_eq hp (mem_filter.mp hq).1).2.2
    have hb := (cofactorIndex_eq hp (mem_filter.mp hr).1).2.2
    rw [he] at ha
    exact ha.symm.trans hb

theorem silverPairs (hx : 0 ≤ x) (hh : 0 ≤ h) :
    (∑ p ∈ orderDyad x, ((silverFactors p h).card:ℝ)) ≤
      ∑ m ∈ Icc 1 ⌊(2*x)^h⌋₊, ((jointPairs m x).card:ℝ) := by
  calc
    _ ≤ ∑ p ∈ orderDyad x, ((((Icc 1 ⌊(2*x)^h⌋₊).filter fun m =>
        p*m+1 ∈ (mersenne p).primeFactors).card):ℝ) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp',_,hu⟩ := (mem_orderDyad hx).mp hp
      exact Nat.cast_le.mpr (silverCover hp' hh hu)
    _ = _ := by
      simp only [jointPairs,← sum_boole]
      rw [sum_comm]

end MersennePrimes
