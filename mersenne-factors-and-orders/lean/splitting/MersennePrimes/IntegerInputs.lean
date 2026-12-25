import MersennePrimes.ChoiceSieve
import ArtinPrimitiveRoots.Sieve.Block
import ArtinPrimitiveRoots.Sieve.Density.B_DENSITY.Arithmetic

/-! Independent inputs for the integer sieve in Lean 4.34.1. -/

noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem harmonic_from_artin : PrimeHarmonicEstimate := by
  obtain ⟨M,h⟩ :=
    ArtinPrimitiveRoots.Proofs.b_density_sol.exists_tendsto_primeReciprocalMertens_error
  refine ⟨M,?_⟩
  filter_upwards [h.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with y hy
  rw [Nat.primesLE_eq_filter_Icc_two]
  simp only [Real.dist_eq,sub_zero,
    ArtinPrimitiveRoots.Proofs.b_density_sol.primeReciprocalSumLE] at hy
  exact hy.le

open scoped Classical in
theorem choiceUpper_from_artin : ChoiceUpper := by
  intro C
  obtain ⟨K,hK,_,h⟩ := ArtinPrimitiveRoots.Sieve.lem_block (1/3) C (by norm_num)
  refine ⟨K,hK,fun N z hz P hp R hr hc ↦ ?_⟩
  let bad (p n : ℕ) := n%p ∈ R p
  have he := (h ℕ (range N) (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) z hz P hp
    bad N (choiceWeight R) (Nat.cast_nonneg _) hr hc).2
  have hs (inst : DecidablePred (fun n ↦ ∀ p ∈ P, ¬bad p n)) :
      @Finset.filter ℕ _ inst (range N) = choiceSift R P N := by
    ext n
    simp only [mem_filter,choiceSift,bad]
  have ht (D : Finset ℕ) (inst : DecidablePred (fun n ↦ ∀ p ∈ D, bad p n)) :
      @Finset.filter ℕ _ inst (range N) = choiceHits R D N := by
    ext n
    simp only [mem_filter,choiceHits,bad]
  simpa only [sum_const,nsmul_eq_mul,mul_one,hs,ht,choiceLevel] using he

theorem sift_from_artin : SiftEstimate :=
  siftEstimate_of_choice choiceUpper_from_artin harmonic_from_artin

end MersennePrimes
