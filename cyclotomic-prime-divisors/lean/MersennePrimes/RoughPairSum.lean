module

public import MersennePrimes.RoughPairSwitch
public import MersennePrimes.RoughSpan
import Mathlib.Tactic

/-! Control any fixed narrow interval of divisors, uniformly in its left endpoint. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

@[expose] def roughSlice (η X D T : ℝ) :=
  (roughParts η X).filter fun d : ℕ ↦ D < d ∧ (d:ℝ) ≤ D*T

@[expose] def sevenSlice (η X D T : ℝ) :=
  (roughSlice η X D T).biUnion (sevenMultiples η X)

theorem seven_slice_sum {η a t ε : ℝ} (ha : 0 < a) (ha' : a ≤ η) (hu : η ≤ 1)
    (ht : 0 ≤ t) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℝ, 1 ≤ D → D*X^t ≤ X^(1-a) →
      ((sevenSlice η X D (X^t)).card:ℝ) ≤
        (257/a^2)*exp (1/η+1)*(t/η+ε)*(X/(log X)^2) := by
  filter_upwards [seven_multiples_upper ha ha' hu,roughSpan_mass (ha.trans_le ha') ht he,
    eventually_gt_atTop 1] with X hb hm hx D hD hU
  have hx0 := zero_lt_one.trans hx
  let A := roughSlice η X D (X^t)
  have hc := hm D hD A (fun _ hd ↦ mem_filter.mp hd)
  unfold sevenSlice
  refine (Nat.cast_le (α := ℝ) |>.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ d ∈ A, (257/a^2)*(X/(log X)^2)*(1/(d:ℝ)) := by
      refine sum_le_sum fun d hd ↦ ?_
      obtain ⟨h,_,hh⟩ := mem_filter.mp hd
      obtain ⟨hd,_,_,hf⟩ := (mem_roughParts hx0.le).mp h
      refine hb d hd hf ?_
      have he := hh.trans hU
      rw [Real.rpow_sub hx0,Real.rpow_one,le_div_iff₀ (by positivity)] at he
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact he
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hc (by positivity :
        0 ≤ (257/a^2)*(X/(log X)^2))).trans_eq (by ring)

theorem seven_slice_small {η c : ℝ} (hη : 0 < η) (hu : η ≤ 1) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧ ∀ᶠ X : ℝ in atTop, ∀ D : ℝ, 1 ≤ D →
      D*X^(2*δ) ≤ X^(3/4:ℝ) →
      ((sevenSlice η X D (X^(2*δ))).card:ℝ) ≤ c*(X/(log X)^2) := by
  let a := min η (1/4:ℝ)
  let K := (257/a^2)*exp (1/η+1)
  have ha : 0 < a := lt_min hη (by norm_num)
  have hk : 0 < K := by unfold K; positivity
  let ε := c/(2*K)
  have he : 0 < ε := by unfold ε; positivity
  let δ := min (1/4:ℝ) (ε*η/2)
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hd' : 2*δ/η ≤ ε := by
    rw [div_le_iff₀ hη]
    linarith [show δ ≤ ε*η/2 from min_le_right _ _]
  have hK : K*(2*δ/η+ε) ≤ c := by
    refine (mul_le_mul_of_nonneg_left (add_le_add_left hd' ε) hk.le).trans_eq ?_
    unfold ε
    field_simp
    ring
  refine ⟨δ,hd,min_le_left _ _,?_⟩
  filter_upwards [seven_slice_sum ha (min_le_left _ _) hu (by positivity : 0 ≤ 2*δ) he,
    eventually_gt_atTop 1] with X hh hx D hD hU
  have heq : 3/4 ≤ 1-a := by linarith [show a ≤ 1/4 from min_le_right _ _]
  exact (hh D hD (hU.trans (Real.rpow_le_rpow_of_exponent_le hx.le heq))).trans
    (mul_le_mul_of_nonneg_right hK (div_nonneg (by linarith) (sq_nonneg _)))

end MersennePrimes
