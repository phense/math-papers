module

public import MersennePrimes.PrimitivePool
import Mathlib.Tactic

/-! Count distinct orders on any surviving subset of the gap set. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem pool_projection {η δ : ℝ} (hη : 0 < η) (hu : η ≤ 1) (hd : δ ≤ 1/4) :
    ∀ᶠ X : ℝ in atTop, ∀ Q ⊆ sevenGap η δ X, (Q.card:ℝ) ≤
      ((Q.image factorOrder).card:ℝ)*((257/η^2)*(X/(log X)^2)*(1/X^(1/2+δ))) := by
  filter_upwards [seven_fiber_bound hη hu hd] with X hb Q hQ
  have hc : ∀ q ∈ Q, factorOrder q ∈ Q.image factorOrder := fun q h ↦ mem_image_of_mem _ h
  have hs := sum_fiberwise_of_maps_to hc (fun _ ↦ (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hs
  rw [← hs,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun d h ↦ ?_
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hQ))).trans
    (hb d (image_mono factorOrder hQ h))

theorem primitive_indices_lower :
    ∃ η δ c : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < c ∧
      ∀ᶠ X : ℝ in atTop, c*X^(1/2+δ) ≤ (((primitivePool η δ X).image factorOrder).card:ℝ) := by
  obtain ⟨η,δ,c,hη,hu,hd,hd',hc,h⟩ := primitive_pool_lower
  let K := 257/η^2
  have hk : 0 < K := by unfold K; positivity
  refine ⟨η,δ,c/K,hη,hu,hd,hd',by positivity,?_⟩
  filter_upwards [h,pool_projection hη hu hd',eventually_gt_atTop 1] with X he hb hx
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  apply le_of_mul_le_mul_right _ (by positivity : 0 < K*(X/(log X)^2)*(1/X^(1/2+δ)))
  exact (le_of_eq (show c/K*X^(1/2+δ)*(K*(X/(log X)^2)*(1/X^(1/2+δ))) =
    c*(X/(log X)^2) by field_simp)).trans (he.trans (hb _ (filter_subset _ _)))

end MersennePrimes
