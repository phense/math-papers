module

public import MersennePrimes.PoolIndices
public import MersennePrimes.IntrinsicIndex
import Mathlib.Tactic

/-! Count normalized cyclotomic values rather than witnesses or indices. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem poolWitness_injective {η δ θ X : ℝ} {m n q r : ℕ}
    (h : poolWitness η δ θ X m q) (h' : poolWitness η δ θ X n r)
    (he : primitiveValue m = primitiveValue n) : m = n := by
  obtain ⟨_,_,hm,_,_,_,_,hc,hp,_,_,_,_,_,hd,_⟩ := h
  obtain ⟨_,_,hn,_,_,_,_,hc',_⟩ := h'
  rw [primitiveValue_of_coprime hc,primitiveValue_of_coprime hc'] at he
  by_contra hmn
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes
    (cyclotomic_distinct_coprime (by omega : 0 < m) (by omega : 0 < n) hc hc' hmn)
      hd (he ▸ hd))

theorem many_primitive_values :
    ∃ η δ c : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < c ∧
      ∀ θ : ℝ, θ < 1 → ∀ᶠ X : ℝ in atTop, ∃ V : Finset ℕ,
        c*X^(1/2+δ) ≤ (V.card:ℝ) ∧ ∀ v ∈ V, ∃ n q, poolWitness η δ θ X n q ∧
          v = primitiveValue n ∧ v = Nat.cyclotomicEval n 2 ∧ 2 ≤ v.primeFactors.card ∧
          ∀ p : ℕ, p.Prime → p ∣ v → Nat.IsZsigmondyPrime 2 n p := by
  obtain ⟨η,δ,c,hη,hu,hd,hd',hc,h⟩ := many_primitive_pairs
  refine ⟨η,δ,c,hη,hu,hd,hd',hc,fun θ ht ↦ ?_⟩
  filter_upwards [h θ ht] with X he
  obtain ⟨I,hi,hw⟩ := he
  refine ⟨I.image primitiveValue,?_,fun v hv ↦ ?_⟩
  · have hin : Set.InjOn primitiveValue ↑I := by
      intro m hm n hn heq
      obtain ⟨q,hq⟩ := hw m hm
      obtain ⟨r,hr⟩ := hw n hn
      exact poolWitness_injective hq hr heq
    rwa [card_image_of_injOn hin]
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
  obtain ⟨q,hq⟩ := hw n hn
  have hh := poolWitness_primitive hq
  have hk := (poolWitness_card hq).1
  refine ⟨n,q,hq,rfl,?_⟩
  obtain ⟨_,_,_,_,_,_,_,hc,_⟩ := hq
  rw [primitiveValue_of_coprime hc]
  exact ⟨rfl,hk,hh⟩

end MersennePrimes
