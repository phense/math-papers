module

public import MersennePrimes.SilverPrefix
import Mathlib.Tactic

/-! A bound uniform in the size of a fixed positive exponent increment. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

variable {n m k a b d p q r i j l N R K X L M Z e Q B v Y : ℕ} {S T P U V : Finset ℕ}
variable {c h t u s z D w A δ x y ε β : ℝ} {f g : ℕ → ℝ} {F : ℝ → ℝ}

theorem silverGlobal (hw : WeightedUpper) (hi : SiftEstimate)
    (hh : PrimeHarmonicEstimate) (hd : JointDensity) (ht : JointMean) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → 2*h ≤ jointSlice →
      ∀ᶠ N : ℕ in atTop, (∑ p ∈ N.primesLE, silverCharge p h) ≤ C*h*log N := by
  obtain ⟨B,hB,hb⟩ := silverDyad hw hi hh hd ht
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨2*B/log 2,by positivity,?_⟩
  intro h he hs
  have ht := silverPrefix (f := fun p => silverCharge p h)
    (fun p => silverCharge_nonneg p h) (by positivity : 0 < B*h) (hb h he hs)
  filter_upwards [ht] with N hn
  exact hn.trans_eq (by ring)

end MersennePrimes
