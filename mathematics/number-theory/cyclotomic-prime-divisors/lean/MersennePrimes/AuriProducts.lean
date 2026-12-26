module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-! Separate divisor products on coprime inputs by the multiplication map. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

theorem divisors_coprime_image {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : a.Coprime b) :
    (a.divisors ×ˢ b.divisors).image (fun t ↦ t.1*t.2) = (a*b).divisors := by
  ext d
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,ht,rfl⟩ := mem_image.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp ht
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hu)
      (Nat.dvd_of_mem_divisors hv),mul_ne_zero ha hb⟩
  intro h
  exact mem_image.mpr ⟨(d.gcd a,d.gcd b),mem_product.mpr ⟨Nat.mem_divisors.mpr
    ⟨Nat.gcd_dvd_right _ _,ha⟩,Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hb⟩⟩,
    (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).mpr (Nat.dvd_of_mem_divisors h)⟩

theorem divisors_coprime_prod {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : a.Coprime b)
    {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ d ∈ (a*b).divisors, f d = ∏ u ∈ a.divisors, ∏ v ∈ b.divisors, f (u*v) := by
  rw [← divisors_coprime_image ha hb hc,prod_image,prod_product]
  exact card_image_iff.mp (by rw [divisors_coprime_image ha hb hc,card_product,
    Nat.Coprime.card_divisors_mul hc])

end MersennePrimes
