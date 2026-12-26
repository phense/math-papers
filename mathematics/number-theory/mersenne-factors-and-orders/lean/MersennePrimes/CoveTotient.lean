module

public import MersennePrimes.CovePeriod
import Mathlib.Tactic

/-! Counting the classes for prime gcd allows a direct argument in the basic period. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

theorem coveTotient_mul {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p*m).totient ≤ p*m.totient := by
  by_cases hd : p ∣ m
  · have hh := Nat.totient_gcd_mul_totient_mul p m
    rw [Nat.gcd_eq_left hd] at hh
    exact le_of_mul_le_mul_left (by rw [hh]; exact le_of_eq (by ring))
      (Nat.totient_pos.mpr hp.pos)
  rw [Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hd)]
  exact Nat.mul_le_mul_right _ (Nat.totient_le _)

theorem coveTotient_share {p B : ℕ} (hp : p ∈ coveSurvivors B) :
    (B.factorial.totient:ℝ)*(1/(p:ℝ)) ≤
      (((range B.factorial).filter (fun n ↦ B.factorial.gcd n = p)).card:ℝ) := by
  obtain ⟨hl,ht,_⟩ := coveSurvivors_mem.mp hp
  have hd := Nat.dvd_factorial ht.pos hl
  have he := coveTotient_mul ht (B.factorial/p)
  rw [Nat.mul_div_cancel' hd] at he
  rw [← Nat.totient_div_of_dvd hd,← mul_div_assoc,mul_one,
    div_le_iff₀' (by exact_mod_cast ht.pos : (0:ℝ) < p)]
  exact_mod_cast he

theorem coveTotient_one (B : ℕ) :
    ((range B.factorial).filter (fun n ↦ B.factorial.gcd n = 1)).card =
      B.factorial.totient := by
  simpa only [Nat.div_one] using (Nat.totient_div_of_dvd (one_dvd B.factorial)).symm

end MersennePrimes
