module

public import MersennePrimes.JointScreen
public import MersennePrimes.RadicalChoice
import Mathlib.Tactic

/-! The moduli and degrees used by all subsets up to the common sieve level. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

theorem jointScreen_level {m : ℕ} {z : ℝ} (hz : 0 ≤ z)
    {D : Finset ℕ} (hD : D ∈ choiceLevel (jointScreen m z) (z^10)) :
    0 < ∏ p ∈ D, p ∧ m.Coprime (∏ p ∈ D, p) ∧ ((∏ p ∈ D, p : ℕ):ℝ) ≤ z^10 := by
  obtain ⟨hh,hu⟩ := mem_filter.mp hD
  have hp (p : ℕ) (h : p ∈ D) := (mem_jointScreen hz).mp (mem_powerset.mp hh h)
  refine ⟨prod_pos fun p h ↦ (hp p h).1.pos,Nat.coprime_prod_right_iff.mpr ?_,hu⟩
  exact fun p h ↦ ((hp p h).1.coprime_iff_not_dvd.mpr (hp p h).2.2.2).symm

theorem jointLevel_degree {m t j d : ℕ} (h : radicalChoice m t j) (hm : 0 < m)
    {z : ℝ} (hz : (m:ℝ) ≤ z) (hu : (d:ℝ) ≤ z^10) :
    ((m*d:ℕ):ℝ) ≤ z^11 ∧ ((m*d).totient:ℝ)*t ≤ z^12 := by
  have h₀ := (Nat.cast_nonneg m).trans hz
  have ht := Nat.le_of_dvd hm ((dvd_mul_right t j).trans h.2.2.1)
  have he : ((m*d:ℕ):ℝ) ≤ z^11 := by
    rw [Nat.cast_mul,show z^11 = z*z^10 by ring]
    exact mul_le_mul hz hu (Nat.cast_nonneg _) h₀
  refine ⟨he,?_⟩
  rw [show z^12 = z^11*z by ring]
  exact mul_le_mul ((Nat.cast_le.mpr (Nat.totient_le _)).trans he)
    ((Nat.cast_le.mpr ht).trans hz) (Nat.cast_nonneg _) (by positivity)

end MersennePrimes
