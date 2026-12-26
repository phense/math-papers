module

public import MersennePrimes.KummerBounds
import Mathlib.Tactic

/-! A uniform gain in the generating function of the number of order factors. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem orderDiscount_dyad {R : ℝ} (hi : SplittingEstimate R) (hf : SiftEstimate)
    (hh : PrimeHarmonicEstimate) {a s : ℝ} (ha : 0 < a) (hu : a < R/2)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∑ q ∈ orderDyad X, orderDiscount s q ≤ K*(X/log X)*((log X)^(-((1-s)*(R-2*a)))) := by
  obtain ⟨A,B,hA,hB,h⟩ := divisorDiscount_sum hf hh hi.2.1 ha hu hs hs'
  obtain ⟨C,hC,h'⟩ := splitDyad_sum hi ha
  refine ⟨A+B+C,by positivity,?_⟩
  filter_upwards [h,h',tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1] with X ht ht' hl hx
  have hx0 := zero_lt_one.trans hx
  have hl0 := log_pos hx
  have he : X/(log X)^2 ≤ X/log X * ((log X)^(-((1-s)*(R-2*a)))) := by
    calc
      _ = X/log X * ((log X)^(-(1:ℝ))) := by
        rw [Real.rpow_neg hl0.le,Real.rpow_one]
        field_simp
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl ?_)
          (by positivity)
        nlinarith [hi.2.1,mul_nonneg hs (show 0 ≤ R-2*a by linarith)]
  refine (orderDiscount_sum hx0.le hs hs' (S := testBand R a X)
    (fun _ hl ↦ (mem_testBand.mp hl).1)).trans ?_
  refine (add_le_add ht ht').trans ?_
  exact (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hB.le))
    (mul_le_mul_of_nonneg_left he hC.le)).trans_eq (by ring)

theorem orderDiscount_select {R b s : ℝ} (hb : 0 ≤ b) (hs : s < 1)
    (h : b < (1-s)*R) :
    ∃ a : ℝ, 0 < a ∧ a < R/2 ∧ b < (1-s)*(R-2*a) := by
  have he := sub_pos.mpr hs
  have hh : b/(1-s) < R := (div_lt_iff₀ he).mpr (by linarith)
  refine ⟨(R-b/(1-s))/4,by linarith,?_,?_⟩
  · linarith [div_nonneg hb he.le]
  · rw [mul_comm,← div_lt_iff₀ he]
    linarith

end MersennePrimes
