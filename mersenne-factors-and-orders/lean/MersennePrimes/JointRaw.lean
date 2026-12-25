module

public import MersennePrimes.JointScreened
public import MersennePrimes.JointModel
import Mathlib.Tactic

/-! A bound for the full splitting set without a sieve on the predecessor. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

open scoped Classical

theorem jointRaw_weight {m r : ℕ} (hd : r ∣ m) {f : ℝ → ℝ} {F x : ℝ}
    (hf : jointBump f F) (hl : ∀ t ∈ Set.Icc (1:ℝ) 2, 1 ≤ f t) (hx : 2 ≤ x) :
    ((splitDyad m x).card:ℝ)*log x ≤ jointPrimeTheta m r f x := by
  have hx₀ : 0 < x := by linarith
  calc
    _ = ∑ _q ∈ splitDyad m x, log x := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ q ∈ splitDyad m x, jointWeight m r f x q := by
      refine sum_le_sum fun q hq ↦ ?_
      obtain ⟨hp,hs⟩ := mem_filter.mp hq
      obtain ⟨_,ha,hb⟩ := (mem_orderDyad hx₀.le).mp hp
      rw [jointWeight,ite_eq_left (jointTest_of_split hs hd)]
      have he := hl ((q:ℝ)/x) ⟨(one_le_div hx₀).mpr ha.le,(div_le_iff₀ hx₀).mpr hb⟩
      exact (log_le_log hx₀ ha.le).trans (le_mul_of_one_le_right
        (log_nonneg (by linarith)) he)
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun q h _ ↦
        jointWeight_nonneg m r hf hx q h)
      intro q hq
      obtain ⟨hp,_,hb⟩ := (mem_orderDyad hx₀.le).mp (mem_filter.mp hq).1
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (by linarith),hp⟩

theorem jointRaw_main {m t j : ℕ} (h : radicalChoice m t j) (hm : 2 < m)
    {f : ℝ → ℝ} {F M C x : ℝ} (hf : jointBump f F)
    (hl : ∀ t ∈ Set.Icc (1:ℝ) 2, 1 ≤ f t) (he : JointEnvelope f M C) (hC : 0 < C)
    (hx : 2 ≤ x) (hu : (m:ℝ) ≤ √(3*x)) :
    ((splitDyad m x).card:ℝ)*log x ≤
      4*|M| * x*jointRatio m/(m:ℝ)^2 + C*x^(1-jointLoss)*(m:ℝ)^2 := by
  have hm₀ : 0 < m := by omega
  have hx₀ : 0 < x := by linarith
  have hh := he m t j m h hm (dvd_refl _) x hx hu
  have h₁ := (le_max_left _ _).trans (jointMain_bound h hm₀ hx₀.le M)
  have ht := Nat.le_of_dvd hm₀ ((dvd_mul_right t j).trans h.2.2.1)
  have h₂ : (m.totient:ℝ)*t ≤ (m:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul (Nat.cast_le.mpr (Nat.totient_le m)) (Nat.cast_le.mpr ht)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine (jointRaw_weight h.2.2.1 hf hl hx).trans ?_
  have h₃ := (abs_le.mp hh).2.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  linarith only [h₁,h₃]

end MersennePrimes
