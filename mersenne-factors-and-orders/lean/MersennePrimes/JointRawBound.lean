module

public import MersennePrimes.JointRaw
import Mathlib.Tactic

/-! Put the unsieved main term and error under one inverse-square majorant. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem jointRaw_cost {x : ℝ} (hx : 1 < x) (hl : 1 ≤ log x)
    (hu : x^(1-jointLoss)*(jointDepth x)^24 ≤ x/(log x)^2)
    {m : ℕ} (hm : 0 < m) (hz : (m:ℝ) ≤ (jointDepth x)^2) {C : ℝ} (hC : 0 < C) (M : ℝ) :
    4*|M| * x*jointRatio m/(m:ℝ)^2 + C*x^(1-jointLoss)*(m:ℝ)^2 ≤
      (4*|M| +C)*x*((jointRatio m)^2/(m:ℝ)^2) := by
  have hx₀ := zero_lt_one.trans hx
  have hl₀ := log_pos hx
  have hr := jointRatio_pos hm
  have hz₀ := (jointDepth_range hx.le).1
  have h₁ : x^(1-jointLoss)*(m:ℝ)^2 ≤ x*((jointRatio m)^2/(m:ℝ)^2) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc]
    have hc : (m:ℝ)^2*(m:ℝ)^2 ≤ (jointDepth x)^24 := by
      calc
        _ ≤ ((jointDepth x)^2)^2*((jointDepth x)^2)^2 := by gcongr
        _ = (jointDepth x)^8 := by ring
        _ ≤ _ := pow_le_pow_right₀ hz₀ (by decide)
    exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans (hu.trans
      ((div_le_self hx₀.le (one_le_pow₀ hl)).trans
        (le_mul_of_one_le_right hx₀.le (one_le_pow₀ hr))))
  have h₂ : jointRatio m ≤ (jointRatio m)^2 := by nlinarith
  rw [add_mul,add_mul,mul_assoc C (x^(1-jointLoss)),mul_assoc C x]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left h₁ hC.le)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by positivity)) (sq_nonneg _)

theorem jointRaw_uniform (hd : JointDensity) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop, ∀ m : ℕ, 2 < m → (m:ℝ) ≤ (jointDepth x)^2 →
      ((splitDyad m x).card:ℝ)*log x ≤ B*x*((jointRatio m)^2/(m:ℝ)^2) := by
  obtain ⟨f,F,M,C,hf,hl,hC,he⟩ := hd
  refine ⟨4*|M| +C,by positivity,?_⟩
  filter_upwards [jointDepth_error,eventually_ge_atTop 2,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hu hx hv m hm hz
  have hm₀ : 0 < m := by omega
  have hx₁ : 1 < x := by linarith
  obtain ⟨t,j,h⟩ := radicalChoice_exists hm₀
  obtain ⟨hz₁,_,hs⟩ := jointDepth_range hx₁.le
  have hh := hz.trans ((pow_le_pow_right₀ hz₁ (by decide : 2 ≤ 11)).trans hs)
  exact (jointRaw_main h hm hf hl he hC hx hh).trans (jointRaw_cost hx₁ hv hu hm₀ hz hC M)

end MersennePrimes
