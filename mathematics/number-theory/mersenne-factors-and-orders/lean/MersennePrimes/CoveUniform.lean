module

public import MersennePrimes.CoveSample
import Mathlib.Tactic

/-! Natural density and a uniform improvement beyond a fixed multiple of the period. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

theorem coveUniform_error {B N : ℕ} (hb : 3 ≤ B) (hn : 0 < N) :
    |coveSample B N / N - coveRate B| ≤ (B.factorial:ℝ)/N := by
  have ht : 0 < (N:ℝ) := by positivity
  rw [div_sub' ht.ne',abs_div,abs_of_pos ht]
  exact div_le_div_of_nonneg_right (coveSample_error hb N)
    ht.le

theorem coveUniform_density {B : ℕ} (hb : 3 ≤ B) :
    Tendsto (fun N : ℕ ↦ coveSample B N / N) atTop (𝓝 (coveRate B)) := by
  have hh : Tendsto (fun N : ℕ ↦ (B.factorial:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hh)
  filter_upwards [eventually_gt_atTop 0] with N hn
  rw [Real.dist_eq]
  exact coveUniform_error hb hn

theorem coveUniform (hs : CovePowerShare) (hm : CoveMertens) :
    ∃ c : ℝ, exp (-eulerMascheroniConstant) < c ∧
      ∀ᶠ B : ℕ in atTop, ∀ N : ℕ, B*B.factorial ≤ N →
        c < coveSample B N / N * log B := by
  obtain ⟨d,hd,hh⟩ := coveLimit hs hm
  obtain ⟨c,hl,hu⟩ := exists_between hd
  refine ⟨c,hl,?_⟩
  have ht : Tendsto (fun B : ℕ ↦ log B/B) atTop (𝓝 0) := by
    simpa only [Function.comp_def,rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
  filter_upwards [hh,eventually_ge_atTop 3,ht.eventually (gt_mem_nhds (sub_pos.mpr hu))]
    with B he hb hx N hn
  have hf := Nat.factorial_pos B
  have hp : 0 < B := by omega
  have hn' := lt_of_lt_of_le (Nat.mul_pos hp hf) hn
  have hk : (B.factorial:ℝ)/N ≤ 1/B := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast hn
  have hr := (abs_le.mp ((coveUniform_error hb hn').trans hk)).1
  have hz := log_nonneg (show (1:ℝ) ≤ B by exact_mod_cast (show 1 ≤ B by omega))
  have hg := mul_le_mul_of_nonneg_right hr hz
  rw [neg_mul,div_mul_eq_mul_div,one_mul] at hg
  change log B/B < d-c at hx
  linarith

end MersennePrimes
