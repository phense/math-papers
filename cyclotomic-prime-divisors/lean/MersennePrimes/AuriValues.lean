module

public import MersennePrimes.AuriData
public import MersennePrimes.IntrinsicIndex
import Mathlib.Tactic

/-! Count distinct normalized values at four times an odd index. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem fourWitness_injective {η δ θ X : ℝ} {m n q r : ℕ}
    (h : fourWitness η δ θ X m q) (h' : fourWitness η δ θ X n r)
    (he : primitiveValue (4*m) = primitiveValue (4*n)) : m = n := by
  obtain ⟨_,_,hm,_,_,_,_,hc,hp,_,_,_,_,_,hz,_⟩ := h
  obtain ⟨_,_,hn,_,_,_,_,hc',_⟩ := h'
  rw [primitiveValue_of_coprime hc,primitiveValue_of_coprime hc'] at he
  by_contra hmn
  have hd := hz.dvd_cyclotomicEval
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes
    (cyclotomic_distinct_coprime (by omega : 0 < 4*m) (by omega : 0 < 4*n)
      hc hc' (by omega)) hd (he ▸ hd))

theorem many_primitive_four_values :
    ∃ η δ c : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < c ∧
      ∀ θ : ℝ, θ < 1 → ∀ᶠ X : ℝ in atTop, ∃ V : Finset ℕ,
        c*X^(1/2+δ) ≤ (V.card:ℝ) ∧ ∀ v ∈ V, ∃ n q, fourWitness η δ θ X n q ∧
          v = primitiveValue (4*n) ∧ v = Nat.cyclotomicEval (4*n) 2 ∧
          3 ≤ v.primeFactors.card ∧
          ∀ p : ℕ, p.Prime → p ∣ v → Nat.IsZsigmondyPrime 2 (4*n) p := by
  obtain ⟨η,δ,c,hη,hu,hd,hd',hc,h⟩ := five_indices_lower
  refine ⟨η,δ,c,hη,hu,hd,hd',hc,fun θ ht ↦ ?_⟩
  filter_upwards [h,four_witness hη hd hd' ht] with X hi hw
  let f : ℕ → ℕ := fun n ↦ primitiveValue (4*n)
  refine ⟨(fiveIndices η δ X).image f,?_,fun v hv ↦ ?_⟩
  · have hin : Set.InjOn f ↑(fiveIndices η δ X) := by
      intro m hm n hn heq
      obtain ⟨q,hq⟩ := hw m hm
      obtain ⟨r,hr⟩ := hw n hn
      exact fourWitness_injective hq hr heq
    rwa [card_image_of_injOn hin]
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
  obtain ⟨q,hq⟩ := hw n hn
  refine ⟨n,q,hq,rfl,?_⟩
  obtain ⟨_,_,hn,_,_,_,_,hc,_,_,_,_,_,_,_,hk,_⟩ := hq
  unfold f
  rw [primitiveValue_of_coprime hc]
  exact ⟨rfl,hk,fun _ ↦ cyclotomic_primitive (by omega) hc⟩

end MersennePrimes
