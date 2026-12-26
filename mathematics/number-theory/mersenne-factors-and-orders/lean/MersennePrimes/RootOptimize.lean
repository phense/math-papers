module

public import MersennePrimes.RootBudget
import Mathlib.Tactic

/-! Optimize the coefficient of the lower-order term in the estimate of the root count. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

@[expose] def rootMain := log 2/2

@[expose] def rootCorrection := rootMain*(1-log rootMain)/2

theorem rootMain_pos : 0 < rootMain := half_pos (log_pos (by norm_num : (1:ℝ)<2))

theorem rootCorrection_le {c : ℝ} (hc : 0 < c) : rootCorrection ≤ (c-rootMain*log c)/2 := by
  have hb := rootMain_pos
  have h := log_le_sub_one_of_pos (div_pos hc hb)
  rw [log_div hc.ne' hb.ne'] at h
  have he := mul_le_mul_of_nonneg_right h hb.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hb.ne'] at he
  unfold rootCorrection
  linarith

theorem rootCount_second_order {C : ℝ} (hC : rootCorrection < C) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      log (rootCount p) < rootMain*p+C*(p/log p) := by
  refine root_budget_general rootMain_pos ?_
  unfold rootCorrection at hC
  unfold rootMain at hC ⊢
  linarith

theorem primeFactors_second_order {C : ℝ} (hC : rootCorrection < C) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      ((mersenne p).primeFactors.card:ℝ) < rootMain*(p/log p)+C*(p/(log p)^2) := by
  filter_upwards [rootCount_second_order hC] with p hh hp
  have hl := log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  have he := hh hp
  rw [rootCount_formula hp,Nat.cast_pow,log_pow] at he
  apply lt_of_mul_lt_mul_right _ hl.le
  exact he.trans_eq (by field_simp)

theorem rootCount_half {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → (rootCount p:ℝ) < (2:ℝ)^((1/2+ε)*p) := by
  let C := rootCorrection + 1
  have hc : rootCorrection < C := lt_add_one _
  have ht : Tendsto (fun p : ℕ ↦ C/log p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [rootCount_second_order hc,ht.eventually
    (gt_mem_nhds (mul_pos he (log_pos (by norm_num : (1:ℝ)<2))))] with p hh h hp
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hk : 0 < (rootCount p:ℝ) := by rw [rootCount_formula hp,Nat.cast_pow]; positivity
  rw [← log_lt_log_iff hk (by positivity),log_rpow (by norm_num : (0:ℝ)<2)]
  refine (hh hp).trans ?_
  unfold rootMain
  have hu := mul_lt_mul_of_pos_right h hp0
  change C/log p*p < ε*log 2*p at hu
  rw [div_mul_eq_mul_div] at hu
  rw [← mul_div_assoc]
  linarith

end MersennePrimes
