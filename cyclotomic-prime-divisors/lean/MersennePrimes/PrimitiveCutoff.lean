module

public import MersennePrimes.PrimitiveClasses
import Mathlib.Tactic

/-! Use one strict real cutoff on the index in both classes. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

@[expose] def primitiveClass (b : Bool) (X : ℝ) :=
  (((Finset.range ⌈X⌉₊).filter fun n : ℕ ↦
    0 < n ∧ (if b then n%8 = 4 else n%8 ≠ 4)).image primitiveValue).filter
    fun v : ℕ ↦ (if b then 3 else 2) ≤ v.primeFactors.card

theorem mem_primitiveClass {b : Bool} {X : ℝ} {v : ℕ} :
    v ∈ primitiveClass b X ↔
      (∃ n : ℕ, 0 < n ∧ (n:ℝ) < X ∧ (if b then n%8 = 4 else n%8 ≠ 4) ∧
        v = primitiveValue n) ∧ (if b then 3 else 2) ≤ v.primeFactors.card := by
  simp only [primitiveClass,mem_filter,mem_image,mem_range,Nat.lt_ceil]
  constructor
  · rintro ⟨⟨n,⟨hn,hp,hb⟩,rfl⟩,hc⟩
    exact ⟨⟨n,hp,hn,hb,rfl⟩,hc⟩
  rintro ⟨⟨n,hp,hn,hb,rfl⟩,hc⟩
  exact ⟨⟨n,⟨hn,hp,hb⟩,rfl⟩,hc⟩

theorem primitiveClass_false :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      c*X^(1/2+δ) ≤ ((primitiveClass false X).card:ℝ) := by
  obtain ⟨η,δ,c,_,_,hd,_,hc,h⟩ := many_primitive_values
  refine ⟨δ,c,hd,hc,?_⟩
  filter_upwards [h 0 zero_lt_one] with X he
  obtain ⟨V,hv,hw⟩ := he
  refine hv.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro v hv
  obtain ⟨n,q,he,hv',_,h2,_⟩ := hw v hv
  obtain ⟨_,hn,h1,ho,_⟩ := he
  have h8 : n%8 ≠ 4 := by obtain ⟨k,hk⟩ := ho; omega
  exact mem_primitiveClass.mpr ⟨⟨n,by omega,hn,h8,hv'⟩,h2⟩

theorem primitiveClass_true :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      c*X^(1/2+δ) ≤ ((primitiveClass true X).card:ℝ) := by
  obtain ⟨η,δ,c,_,_,hd,_,hc,h⟩ := many_primitive_four_values
  refine ⟨δ,c/(2:ℝ)^(1/2+δ),hd,by positivity,?_⟩
  filter_upwards [(tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2)).eventually
    (h 0 zero_lt_one),eventually_gt_atTop 0] with X he hx
  simp only [id_eq] at he
  obtain ⟨V,hv,hw⟩ := he
  rw [Real.div_rpow hx.le (by norm_num),← mul_div_assoc, mul_div_right_comm] at hv
  refine hv.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro v hv
  obtain ⟨n,q,he,hv',_,h3,_⟩ := hw v hv
  obtain ⟨_,hn,h1,ho,_⟩ := he
  have h8 : 4*n%8 = 4 := by obtain ⟨k,hk⟩ := ho; omega
  have hi : ((4*n:ℕ):ℝ) < X := by push_cast; linarith
  exact mem_primitiveClass.mpr ⟨⟨4*n,by omega,hi,h8,hv'⟩,h3⟩

end MersennePrimes
