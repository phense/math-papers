module

public import MersennePrimes.Fibers
import Mathlib.Tactic

/-! A quantitative gap for the p-th power map on all residues. -/

public section
noncomputable section
namespace MersennePrimes

theorem composite_exponent_ge {p : ℕ} (hp : p.Prime) (hc : ¬ (mersenne p).Prime) :
    11 ≤ p := by
  by_contra! h
  interval_cases p <;> norm_num at hp <;> norm_num [mersenne] at hc

theorem divisor_size {p d : ℕ} (hp : p.Prime) (ho : Odd p) (hd : 1 < d)
    (h : d ∣ mersenne p) : 2*p + 1 ≤ d := by
  have hq := Nat.minFac_prime hd.ne'
  have hu := two_mul_dvd_sub_one hp ho hq ((Nat.minFac_dvd d).trans h)
  have hl := Nat.le_of_dvd (show 0 < d.minFac - 1 by have := hq.one_lt; omega) hu
  have := Nat.minFac_le (show 0 < d by omega)
  omega

private theorem product_bound {p u v A B : ℕ} (hp : 0 < p) (hu : 2*p ≤ u)
    (hv : 2*p ≤ v) (ha : p*A ≤ u) (hb : p*B ≤ v) :
    p*(p+1)*((A+1)*(B+1)) + 2 ≤ 2*((u+1)*(v+1)) + p*(p+1) := by
  have hl : p*(u+v) ≤ u*v := by
    nlinarith only [Nat.mul_le_mul_right v hu, Nat.mul_le_mul_left u hv]
  have hc : (p+1)*(u*v+p*(u+v)) ≤ 2*p*(u*v+u+v) := by
    obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hl
    nlinarith only [hw, congrArg (p * ·) hw, Nat.mul_le_mul_right w hp]
  have he : p*p*((A+1)*(B+1)) ≤ u*v+p*(u+v)+p*p := by
    nlinarith only [Nat.mul_le_mul ha hb, Nat.mul_le_mul_left p ha, Nat.mul_le_mul_left p hb]
  apply Nat.le_of_mul_le_mul_left _ hp
  nlinarith only [Nat.mul_le_mul_left (p+1) he, hc]

theorem support_composite {p : ℕ} (hp : p.Prime) (hc : ¬ (mersenne p).Prime) :
    p*(p+1)*supportSize p (mersenne p) + 2 ≤ 2 * mersenne p := by
  have ho : Odd p := Nat.odd_iff.mpr <| hp.eq_two_or_odd.resolve_left (by have := composite_exponent_ge hp hc; omega)
  obtain ⟨a, b, ha, hb, hab, he⟩ := split_composite hp hc
  have ha' : a ∣ mersenne p := he ▸ dvd_mul_right _ _
  have hb' : b ∣ mersenne p := he ▸ dvd_mul_left _ _
  have hu := divisor_size hp ho ha ha'
  have hv := divisor_size hp ho hb hb'
  have hA := support_bound hp ha ha'
  have hB := support_bound hp hb hb'
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  have ht := product_bound hp.pos (Nat.le_of_succ_le_succ hu) (Nat.le_of_succ_le_succ hv)
    (Nat.le_of_succ_le_succ hA) (Nat.le_of_succ_le_succ hB)
  rw [← support_coprime hp.pos (Nat.succ_pos _) (Nat.succ_pos _) hab, he, mul_add, mul_one] at ht
  omega

end MersennePrimes
