module

public import MersennePrimes.SilverTotal
import Mathlib.Tactic

/-! The true truncated logarithmic sum has unit right derivative on the logarithmic scale. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

variable {n m k a b d p q r i j l N R K X L M Z e Q B v Y : ℕ} {S T P U V : Finset ℕ}
variable {c h t u s z D w A δ x y ε β : ℝ} {f g : ℕ → ℝ} {F : ℝ → ℝ}

theorem silverLaw (hw : WeightedUpper) (hi : SiftEstimate)
    (hh : PrimeHarmonicEstimate) (hd : JointDensity) (ht : JointMean)
    (hD : TidalInput D) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → 2*h ≤ jointSlice →
      ∀ᶠ N : ℕ in atTop,
        |silverTotal h N - (1+h)*log N| ≤ C*h^2*log N := by
  obtain ⟨C,hC,hc⟩ := silverCost hw hi hh hd ht
  refine ⟨C+1,by positivity,?_⟩
  intro h he hs
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hc h he hs,ht.eventually (eventually_ge_atTop ((1+h)*D/h^2)),
    eventually_ge_atTop 2] with N hn hl hN
  have hu : (1+h)*D ≤ log N*h^2 := (div_le_iff₀ (by positivity)).mp hl
  have hb := mul_le_mul_of_nonneg_left (hD N hN) (show 0 ≤ 1+h by positivity)
  rw [← abs_of_nonneg (by positivity : 0 ≤ 1+h),← abs_mul] at hb
  have hp := hb.trans (by rwa [abs_of_nonneg (by positivity : 0 ≤ 1+h)] :
    |1+h| * D ≤ log N*h^2)
  have hg := log_natCast_nonneg N
  rw [abs_le] at hp ⊢
  constructor <;> linarith [hn.1,hn.2,show 0 ≤ C*h^2*log N by positivity]

end MersennePrimes
