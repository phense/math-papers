module

public import MersennePrimes.PrimaryCutoff
import Mathlib.Tactic

/-! Compare the exact logarithm of a Mersenne value with all its small primary components. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem mersenne_total_log {p : ℕ} (hp : 0 < p) :
    ((p:ℝ)-1)*log 2 ≤ log (mersenne p) ∧ log (mersenne p) < (p:ℝ)*log 2 := by
  have he : 2^p = 2^(p-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hp]
  have hm := mersenne_pos.mpr hp
  have hlo : (2:ℝ)^(p-1) ≤ mersenne p := by
    exact_mod_cast (show 2^(p-1) ≤ mersenne p by unfold mersenne; omega)
  have hhi : (mersenne p:ℝ) < (2:ℝ)^p := by
    exact_mod_cast (show mersenne p < 2^p from Nat.sub_lt (by positivity) one_pos)
  have ha := log_le_log (by positivity) hlo
  have hb := log_lt_log (Nat.cast_pos.mpr hm) hhi
  rw [log_pow,Nat.cast_sub hp,Nat.cast_one] at ha
  rw [log_pow] at hb
  exact ⟨ha,hb⟩

theorem mersenne_total_limit :
    Tendsto (fun p : ℕ ↦ log (mersenne p) / (p:ℝ)) atTop (𝓝 (log 2)) := by
  have he : Tendsto (fun p : ℕ ↦ log 2 / (p:ℝ)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := he.const_sub (log 2)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with p hp
    have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
    rw [le_div_iff₀ hp',sub_mul,div_mul_cancel₀ _ hp'.ne']
    linarith [(mersenne_total_log hp).1]
  · filter_upwards [eventually_gt_atTop 0] with p hp
    rw [div_le_iff₀ (Nat.cast_pos.mpr hp),mul_comm]
    exact (mersenne_total_log hp).2.le

theorem primaryMass_relative {c R : ℝ} (hc : 0 < c) (hR : 2*c < R*log 2) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ Y : ℝ, Y ≤ c*(p:ℝ)^2 →
      primaryMass p Y < R*log (mersenne p) := by
  obtain ⟨C,hC,hC'⟩ := exists_between hR
  filter_upwards [primaryMass_quadratic hc hC,
    (mersenne_total_limit.const_mul R).eventually (lt_mem_nhds hC')] with p hh hl hp Y hy
  rw [← mul_div_assoc,lt_div_iff₀ (Nat.cast_pos.mpr hp.pos)] at hl
  exact (hh hp Y hy).trans hl

theorem primaryPart_large {c : ℝ} (hc : 0 < c) (hu : 2*c < log 2) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∃ q ∈ (mersenne p).primeFactors,
      c*(p:ℝ)^2 < primaryPart p q := by
  filter_upwards [primaryMass_relative (R := 1) hc (by simpa using hu)] with p hh hp
  by_contra! h
  have he := hh hp _ le_rfl
  rw [one_mul,primaryMass,primarySet,filter_true_of_mem h,primaryMass_total hp.pos] at he
  exact (lt_irrefl _ he)

end MersennePrimes
