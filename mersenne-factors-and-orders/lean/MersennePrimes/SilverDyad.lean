module

public import MersennePrimes.SilverMass
import Mathlib.Tactic

/-! The multiplicity cost is at most linear in a fixed power increment. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

variable {n m k a b d p q r i j l N R K X L M Z e Q B v Y : ℕ} {S T P U V : Finset ℕ}
variable {c h t u s z D w A δ x y ε β : ℝ} {f g : ℕ → ℝ} {F : ℝ → ℝ}

theorem silverDyad (hw : WeightedUpper) (hi : SiftEstimate)
    (hh : PrimeHarmonicEstimate) (hd : JointDensity) (ht : JointMean) :
    ∃ B : ℝ, 0 < B ∧ ∀ h : ℝ, 0 < h → 2*h ≤ jointSlice →
      ∀ᶠ x : ℝ in atTop, (∑ p ∈ orderDyad x, silverCharge p h) ≤ B*h := by
  obtain ⟨A,hA,hp⟩ := jointPairs_mass hw hi hh hd ht
  have hc := log_pos (by norm_num : (1:ℝ) < 3/2)
  refine ⟨4*A*(1+1/log (3/2)),by positivity,?_⟩
  intro h hh hs
  have hz := (tendsto_rpow_atTop hh).eventually (eventually_ge_atTop (3/2))
  filter_upwards [hp,hz,eventually_ge_atTop 2] with x ha hx hx₂
  have hx₀ : 0 < x := by linarith
  have hl := log_pos (by linarith : 1 < x)
  have he : 3/2 ≤ (2*x)^h :=
    hx.trans (rpow_le_rpow hx₀.le (by linarith) hh.le)
  have hk : 1 ≤ ⌊(2*x)^h⌋₊ := Nat.le_floor (by push_cast; linarith)
  refine (silverWeight hx₂ h).trans ?_
  have hb := (silverPairs hx₀.le hh.le).trans (ha _ hk (silverDepth hx₂ hh.le hs))
  exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 2*log x/x)).trans
    (silverScale hx₂ hh.le he hA)

end MersennePrimes
