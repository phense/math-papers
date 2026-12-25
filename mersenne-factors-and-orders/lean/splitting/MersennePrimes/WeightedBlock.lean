import MersennePrimes.WeightedUpper
import ArtinPrimitiveRoots.Sieve.Block

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
namespace MersennePrimes
open scoped Classical NumberField
open Real Finset Filter Topology

open scoped Classical in
theorem weightedUpper_full : WeightedUpper := by
  intro C
  obtain ⟨K,hK,_,h⟩ := ArtinPrimitiveRoots.Sieve.lem_block (1/3) C (by norm_num)
  refine ⟨K,hK,?_⟩
  intro A w hw z hz P hp X g hX hg hc
  let bad (p q : ℕ) := p ∣ q-1
  have he := (h ℕ A w hw z hz P hp bad X g hX hg hc).2
  have hs (inst : DecidablePred (fun q ↦ ∀ p ∈ P, ¬bad p q)) :
      (∑ q ∈ @Finset.filter ℕ _ inst A, w q) = weightedSift A P w := by
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext q
    simp only [mem_filter,bad]
  have ht (D : Finset ℕ) (inst : DecidablePred (fun q ↦ ∀ p ∈ D, bad p q)) (hd : D ⊆ P) :
      (∑ q ∈ @Finset.filter ℕ _ inst A, w q) = weightedHits A w (∏ p ∈ D, p) := by
    refine Eq.trans ?_ (weightedHits_prod A w (D := D) (fun p h ↦ (hp p (hd h)).1)).symm
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext q
    simp only [mem_filter,bad]
  rw [hs] at he
  refine he.trans (le_of_eq ?_)
  refine congrArg (fun y : ℝ ↦ K*(X*∏ p ∈ P, (1-g p)) + K*y) ?_
  refine sum_congr rfl fun D hD ↦ ?_
  exact congrArg (fun y : ℝ ↦ |y-X*∏ p ∈ D, g p|)
    (ht D _ (mem_powerset.mp (mem_filter.mp hD).1))

end MersennePrimes
