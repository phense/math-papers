module

public import MersennePrimes.CoveTotient
import Mathlib.Tactic

/-! A positive proportion above the totient baseline at the basic period. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

theorem coveDensity_subset {B : ℕ} (ht : 3 ≤ B) :
    (range B.factorial).filter
      (fun n ↦ B.factorial.gcd n ∈ insert 1 (coveSurvivors B)) ⊆ covePeriod B := by
  intro n hn
  obtain ⟨hl,hh⟩ := mem_filter.mp hn
  have hb : B.factorial.gcd n ≤ B := by
    rcases mem_insert.mp hh with he|he
    · omega
    exact (coveSurvivors_mem.mp he).1
  have hp : 0 < n := by
    by_contra! h
    rw [show n = 0 by omega,Nat.gcd_zero_right] at hb
    exact (Nat.lt_factorial_self ht).not_ge hb
  refine mem_filter.mpr ⟨hl,covePeriod_good hp rfl ?_⟩
  rcases mem_insert.mp hh with he|he
  · rw [he,show mersenne 1 = 1 by decide]
    exact Nat.coprime_one_left _
  exact covePeriod_prime he

theorem coveDensity {B : ℕ} (ht : 3 ≤ B) :
    (B.factorial.totient:ℝ)*(1+coveHarmonic B) ≤ (covePeriod B).card := by
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card (coveDensity_subset ht)))
  have hn : 1 ∉ coveSurvivors B := fun h ↦ Nat.not_prime_one (coveSurvivors_mem.mp h).2.1
  rw [← sum_card_fiberwise_eq_card_filter _ _ (fun n ↦ B.factorial.gcd n),sum_insert hn,
    coveTotient_one,Nat.cast_add,Nat.cast_sum,mul_add,mul_one,coveHarmonic,mul_sum]
  exact add_le_add_right (sum_le_sum fun _ hp ↦ coveTotient_share hp) _

theorem coveDensity_gain (hs : CovePowerShare) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ B : ℕ in atTop,
      (B.factorial.totient:ℝ)*(1+η) ≤ (covePeriod B).card := by
  obtain ⟨η,hη,hh⟩ := coveGain hs
  refine ⟨η,hη,?_⟩
  filter_upwards [hh,eventually_ge_atTop 3] with B he ht
  exact (mul_le_mul_of_nonneg_left (add_le_add_right he _) (by positivity)).trans
    (coveDensity ht)

end MersennePrimes
