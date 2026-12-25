module

public import MersennePrimes.KummerTail
public import MersennePrimes.DivisorTests
import Mathlib.Tactic

/-! Summation of the splitting and subsieve bounds on one dyadic interval. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem splitDyad_sum {R : ℝ} (hi : SplittingEstimate R) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∑ l ∈ testBand R a X, ((splitDyad l X).card:ℝ) ≤ C*(X/(log X)^2) := by
  obtain ⟨_,hR,C,hC,N,hN⟩ := hi
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hN,(testLimit_atTop ha).eventually (eventually_ge_atTop (N:ℝ)),
    splitCost_band R ha,testLimit_remainder (by linarith : R-a < 1),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1] with X he hn hb hr hlx hx
  have hx0 := zero_lt_one.trans hx
  calc
    _ ≤ ∑ l ∈ testBand R a X, C*(X/((l:ℝ)*(l-1:ℝ)*log X)+X^(1-(1/1000000:ℝ))) := by
      refine sum_le_sum fun l hl ↦ ?_
      obtain ⟨hp,hlo,hhi⟩ := mem_testBand.mp hl
      exact he l hp (by exact_mod_cast hn.trans hlo.le) (hhi.trans
        (testLimit_mono (sub_le_self R ha.le) hlx))
    _ ≤ C*(X/(log X)^2+X/(log X)^2) := by
      rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add hb
        ((mul_le_mul_of_nonneg_right (testBand_card R a X) (by positivity)).trans hr)) hC.le
    _ = _ := by ring

theorem divisorDiscount_sum (hi : SiftEstimate) (hh : PrimeHarmonicEstimate)
    {R a s : ℝ} (hR : R ≤ 1) (ha : 0 < a) (hu : a < R/2) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ X : ℝ in atTop,
      ∑ q ∈ orderDyad X, divisorDiscount s (testBand R a X) q ≤
        A*(X/log X)*((log X)^(-((1-s)*(R-2*a)))) + B*(X/(log X)^2) := by
  obtain ⟨A,B,hA,hB,he⟩ := hi
  refine ⟨A*exp (2*(1-s)),B,by positivity,hB,?_⟩
  filter_upwards [he,testBand_product hh ha hu hs hs',
    (testLimit_atTop ha).eventually (eventually_ge_atTop 3),
    testLimit_subpower (by linarith : R-a < 1) (by norm_num : (0:ℝ) < 1/50),
    eventually_gt_atTop 1] with X hi' hp hn hsize hx
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  have h := discounted_sieve hs hs' (testBand R a X) (orderDyad X) (A*(X/log X))
    (B*(X/(log X)^2)) (fun l ↦ 1/(l:ℝ)) (by
      intro T hT
      apply hi'
      intro l h
      obtain ⟨h₁,h₂,h₃⟩ := mem_testBand.mp (hT h)
      exact ⟨h₁,by exact_mod_cast hn.trans h₂.le,h₃.trans hsize⟩)
  exact h.trans (add_le_add_left ((mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ A*(X/log X))).trans_eq (by ring)) _)

end MersennePrimes
