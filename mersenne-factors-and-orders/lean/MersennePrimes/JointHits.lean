module

public import MersennePrimes.JointEstimate
public import MersennePrimes.JointLocal
public import MersennePrimes.JointScreen
import Mathlib.Tactic

/-! The same model coefficient at every subset of sieving primes. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

open scoped Classical

@[expose] def jointMain (x M : ℝ) (m t : ℕ) :=
  max (x*M/((m.totient:ℝ)*t)) 0

theorem jointHits_eq {m d : ℕ} (hc : m.Coprime d) (r : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    weightedHits (Nat.primesLE ⌊3*x⌋₊) (jointWeight m r f x) d =
      jointPrimeTheta (m*d) r f x := by
  rw [weightedHits,jointPrimeTheta,sum_filter]
  refine sum_congr rfl fun q _ ↦ ?_
  by_cases hh : d ∣ q-1 <;> simp [jointWeight,jointTest_mul hc,hh]

theorem jointWeight_nonneg (m r : ℕ) {f : ℝ → ℝ} {F x : ℝ} (hf : jointBump f F)
    (hx : 2 ≤ x) (q : ℕ) (hq : q ∈ Nat.primesLE ⌊3*x⌋₊) :
    0 ≤ jointWeight m r f x q :=
  (jointWeight_bound m r hf (Nat.prime_of_mem_primesLE hq)
    ((Nat.le_floor_iff (by linarith)).mp (Nat.le_of_mem_primesLE hq))).1

theorem jointHits_error {m t j d : ℕ} (h : radicalChoice m t j) (hm : 2 < m)
    (hd : 0 < d) (hc : m.Coprime d) {f : ℝ → ℝ} {F M C x : ℝ} (hf : jointBump f F)
    (he : JointEnvelope f M C) (hx : 2 ≤ x) (hu : ((m*d:ℕ):ℝ) ≤ √(3*x)) :
    |weightedHits (Nat.primesLE ⌊3*x⌋₊) (jointWeight m (t*j) f x) d -
        jointMain x M m t/d.totient| ≤ C*x^(1-jointLoss)*(((m*d).totient:ℝ)*t) := by
  have hn := hm.trans_le (Nat.le_mul_of_pos_right m hd)
  have ht := he m t j (m*d) h hn (dvd_mul_right _ _) x hx hu
  rw [jointHits_eq hc,jointMain]
  have hs : 0 ≤ jointPrimeTheta (m*d) (t*j) f x :=
    sum_nonneg (jointWeight_nonneg _ _ hf hx)
  have hv : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have ha : x*M/(((m*d).totient:ℝ)*t) = x*M/((m.totient:ℝ)*t)/d.totient := by
    rw [Nat.totient_mul hc,Nat.cast_mul,div_div]
    ring
  rw [ha] at ht
  rcases le_total 0 (x*M/((m.totient:ℝ)*t)) with h₁ | h₁
  · rwa [max_eq_left h₁]
  rw [max_eq_right h₁,zero_div,sub_zero,abs_of_nonneg hs]
  refine le_trans ?_ ht
  refine le_trans ?_ (le_abs_self _)
  linarith only [div_nonpos_of_nonpos_of_nonneg h₁ hv.le]

end MersennePrimes
