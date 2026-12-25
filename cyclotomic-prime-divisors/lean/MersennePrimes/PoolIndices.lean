module

public import MersennePrimes.PrimitivePairData
import Mathlib.Tactic

/-! Many rough squarefree orders with two distinct primitive divisors at base two. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem many_primitive_pairs :
    ∃ η δ c : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < c ∧
      ∀ θ : ℝ, θ < 1 → ∀ᶠ X : ℝ in atTop, ∃ I : Finset ℕ,
        c*X^(1/2+δ) ≤ (I.card:ℝ) ∧
        ∀ n ∈ I, ∃ q, poolWitness η δ θ X n q := by
  obtain ⟨η,δ,c,hη,hu,hd,hd',hc,h⟩ := primitive_indices_lower
  refine ⟨η,δ,c,hη,hu,hd,hd',hc,fun θ ht ↦ ?_⟩
  filter_upwards [h,primitive_pool_witness hη hd hd' ht] with X he hw
  refine ⟨(primitivePool η δ X).image factorOrder,he,fun n hn ↦ ?_⟩
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
  exact ⟨q,hw _ hq⟩

theorem poolWitness_card {η δ θ X : ℝ} {n q : ℕ} (h : poolWitness η δ θ X n q) :
    2 ≤ (Nat.cyclotomicEval n 2).primeFactors.card ∧
    2 ≤ (primitiveLayer n).card := by
  obtain ⟨_,_,hn,_,_,_,_,hc,hp,_,_,_,_,_,hd,_,r,hr,hdr,hne⟩ := h
  rw [← cyclotomic_layer (by omega : 0 < n) hc,and_self]
  have hv := Nat.cyclotomicEval_ne_zero (n := n) (by decide : 1 < (2:ℕ))
  exact Finset.one_lt_card.mpr ⟨r,Nat.mem_primeFactors.mpr ⟨hr,hdr,hv⟩,
    q,Nat.mem_primeFactors.mpr ⟨hp,hd,hv⟩,hne⟩

end MersennePrimes
