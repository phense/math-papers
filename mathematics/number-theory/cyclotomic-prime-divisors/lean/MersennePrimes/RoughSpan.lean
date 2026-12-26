module

public import MersennePrimes.RoughParts
import Mathlib.Tactic

/-! Remove the least prime of each squarefree divisor in a short multiplicative interval. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

@[expose] def roughCofactor (d : ℕ) := d/d.minFac

theorem roughCofactor_mul (d : ℕ) : roughCofactor d*d.minFac = d :=
  Nat.div_mul_cancel (Nat.minFac_dvd d)

theorem roughCofactor_dvd (d : ℕ) : roughCofactor d ∣ d :=
  ⟨d.minFac,(roughCofactor_mul d).symm⟩

theorem roughSpan_fiber {η X D T L : ℝ} (hx : 0 ≤ X) (hD : 1 ≤ D) (ht : 0 ≤ T)
    (h : ∀ V : ℝ, X^η ≤ V → ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ V < p ∧ (p:ℝ) ≤ V*T) → ∑ p ∈ S, 1/(p:ℝ) ≤ L)
    {A : Finset ℕ} (ha : ∀ d ∈ A, d ∈ roughParts η X ∧ D < d ∧ (d:ℝ) ≤ D*T)
    {v : ℕ} (hv : 0 < v) (hc : ∀ d ∈ A, roughCofactor d = v) :
    ∑ d ∈ A, 1/(d:ℝ) ≤ 1/(v:ℝ)*L := by
  let V := max (X^η) (D/v)
  have he (d : ℕ) (hd : d ∈ A) : v*d.minFac = d := by rw [← hc d hd,roughCofactor_mul]
  have hi : Set.InjOn Nat.minFac (↑A : Set ℕ) := by
    intro a ha b hb he'
    exact (he a ha).symm.trans (by rw [he',he b hb])
  have hs : ∑ p ∈ A.image Nat.minFac, 1/(p:ℝ) ≤ L := by
    refine h V (le_max_left _ _) _ ?_
    intro p hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    obtain ⟨hd',hl,hu⟩ := ha d hd
    have hp := Nat.minFac_prime (show d ≠ 1 by
      exact (show 1 < d by exact_mod_cast hD.trans_lt hl).ne')
    have he' : (v:ℝ)*d.minFac = d := by exact_mod_cast he d hd
    refine ⟨hp,max_lt (((mem_roughParts hx).mp hd').2.2.2 _ hp (Nat.minFac_dvd d))
      ((div_lt_iff₀' (by positivity)).mpr (by rw [he']; exact hl)),?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)
    rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity),he']
    exact hu
  rw [sum_image hi] at hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1/(v:ℝ)))
  rw [mul_sum]
  exact sum_le_sum fun d hd ↦ le_of_eq (by rw [one_div_mul_one_div,← Nat.cast_mul,he d hd])

theorem roughSpan_mass {η t ε : ℝ} (hη : 0 < η) (ht : 0 ≤ t) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℝ, 1 ≤ D → ∀ A : Finset ℕ,
      (∀ d ∈ A, d ∈ roughParts η X ∧ D < d ∧ (d:ℝ) ≤ D*X^t) →
        ∑ d ∈ A, 1/(d:ℝ) ≤ exp (1/η+1)*(t/η+ε) := by
  filter_upwards [roughParts_mass hη,primeSpan_uniform hη ht he,
    eventually_gt_atTop 0] with X hu h hx D hd A ha
  have hh : ∀ d ∈ A, roughCofactor d ∈ roughParts η X := fun d h ↦
    roughParts_dvd hx.le (ha d h).1 (roughCofactor_dvd d)
  rw [← sum_fiberwise_of_maps_to hh (fun d ↦ 1/(d:ℝ))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ t/η+ε))
  rw [sum_mul]
  apply sum_le_sum
  intro v hv
  refine roughSpan_fiber hx.le hd (by positivity) h (fun d h ↦ ha d (mem_filter.mp h).1)
    ((mem_roughParts hx.le).mp hv).1 (fun _ h ↦ (mem_filter.mp h).2)

end MersennePrimes
