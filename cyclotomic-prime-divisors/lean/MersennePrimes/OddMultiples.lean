module

public import MersennePrimes.RoughPairIndices
import Mathlib.Tactic

/-! Switch the sieve even when the complement carries extra powers of two. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

@[expose] def oddTestMultiples (η X : ℝ) (d : ℕ) :=
  (orderDyad X).filter fun q ↦ 2*d ∣ q-1 ∧ ∀ l ∈ sevenTests (X^η), ¬ l ∣ q-1

theorem oddTestMultiples_cover {η X : ℝ} (hx : 8 ≤ X) (hu : η ≤ 1) {z : ℕ}
    (hz : (z:ℝ) ≤ X^η) {d : ℕ} (hd : 0 < d) :
    oddTestMultiples η X d ⊆ (roughPairForms d z (X/d)).image (fun k ↦ 2*d*k+1) := by
  intro q hq
  obtain ⟨h,⟨k,hk⟩,hs⟩ := mem_filter.mp hq
  have hx0 : 0 < X := by linarith
  obtain ⟨hp,hl,hr⟩ := (mem_orderDyad hx0.le).mp h
  have he : 2*d*k+1 = q := by have := hp.one_lt; omega
  have he' : (2:ℝ)*d*k+1 = q := by exact_mod_cast he
  have hk0 := Nat.pos_of_dvd_of_pos (show k ∣ q-1 from ⟨2*d,by rw [hk,mul_comm]⟩)
    (by have := hp.one_lt; omega : 0 < q-1)
  have hky : (k:ℝ) ≤ X/d := by rw [le_div_iff₀ (by positivity),mul_comm]; linarith
  refine mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨hk0,Nat.le_floor hky⟩,?_⟩,he⟩
  rw [he,Nat.twoStepSiftingProd_def,Nat.coprime_prod_right_iff]
  intro p hpp
  obtain ⟨hi,hp',hn⟩ := mem_filter.mp hpp
  have hle : (p:ℝ) ≤ X^η := (Nat.cast_le.mpr (mem_Icc.mp hi).2).trans hz
  have hne : p ≠ 2 := by rintro rfl; exact hn (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have h3 : 3 ≤ p := by have := hp'.two_le; omega
  have hw := (mem_sevenTests (by positivity : 0 ≤ X^η)).mpr ⟨hp',h3,hle⟩
  rw [Nat.coprime_comm,hp'.coprime_iff_not_dvd,hp'.dvd_mul]
  rintro (ha|ha)
  · exact hs p hw (ha.trans ⟨2*d,by rw [hk,mul_comm]⟩)
  · have hh : (p:ℝ) < q := (hle.trans
      (Real.rpow_le_self_of_one_le (by linarith : 1 ≤ X) hu)).trans_lt hl
    exact hh.ne (Nat.cast_inj.mpr ((Nat.prime_dvd_prime_iff_eq hp' hp).mp ha))

theorem oddTestMultiples_upper {η a : ℝ} (ha : 0 < a) (ha' : a ≤ η) (hu : η ≤ 1) :
    ∀ᶠ X : ℝ in atTop, ∀ d : ℕ, 0 < d → freeThrough (X^η) d → X^a ≤ X/d →
      ((oddTestMultiples η X d).card:ℝ) ≤ (257/a^2)*(X/(log X)^2)*(1/(d:ℝ)) := by
  filter_upwards [roughPair_uniform ha,eventually_ge_atTop (8:ℝ)] with X he hx d hd hf hy
  obtain ⟨z,_,hz,h⟩ := he
  have hle := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) ha'
  refine (Nat.cast_le.mpr ((card_le_card (oddTestMultiples_cover hx hu
    (hz.trans hle) hd)).trans card_image_le)).trans ?_
  exact (h d (freeThrough_mono hle hf) _ hy).trans_eq (by ring)

end MersennePrimes
