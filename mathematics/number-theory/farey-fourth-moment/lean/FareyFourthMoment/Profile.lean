-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Numerators
public import FareyFourthMoment.Scale
import Mathlib.Tactic

/-!
# The one-sided Farey profile

On a bounded interval each summand can be written using max(t,m).
The elementary count by numerator gives a quantitative approximation even at the jumps.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter Topology Finset

theorem profile_finite {t : ℝ} {K : ℕ} (ht : t ≤ K) :
    F t = (∑ m ∈ Icc 1 K, (m.totient : ℝ) * (1 / (m : ℝ) - 1 / max t (m : ℝ))) -
      3 / Real.pi ^ 2 * t := by
  rw [F]
  congr 1
  calc
    _ = ∑ m ∈ Icc 1 ⌊t⌋₊, (m.totient : ℝ) * (1 / (m : ℝ) - 1 / max t (m : ℝ)) := by
      refine sum_congr rfl fun m hm ↦ ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hm
      rw [max_eq_left ((Nat.le_floor_iff' (Nat.ne_of_gt hl)).mp hu)]
    _ = _ := by
      refine sum_subset (Icc_subset_Icc le_rfl (Nat.floor_le_of_le ht)) ?_
      intro m hm hm'
      have hl := (mem_Icc.mp hm).1
      have hh : t ≤ m := le_of_not_ge fun h ↦ hm' (mem_Icc.mpr ⟨hl,Nat.le_floor h⟩)
      simp [max_eq_right hh]

theorem continuous_F : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨K,hK⟩ := exists_nat_gt x
  let f (t : ℝ) := (∑ m ∈ Icc 1 K, (m.totient : ℝ) *
    (1 / (m : ℝ) - 1 / max t (m : ℝ))) - 3 / Real.pi ^ 2 * t
  have hc : Continuous f := by
    refine Continuous.sub (continuous_finsetSum _ fun m hm ↦ ?_) (by fun_prop)
    have hmp : (0 : ℝ) < m := by exact_mod_cast (mem_Icc.mp hm).1
    have hu : ∀ t : ℝ, max t (m : ℝ) ≠ 0 :=
      fun t ↦ (hmp.trans_le (le_max_right t (m : ℝ))).ne'
    exact continuous_const.mul (continuous_const.sub
      (continuous_const.div (continuous_id.max continuous_const) hu))
  refine hc.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hK] with t ht
  exact profile_finite (le_of_lt ht)

private lemma card_error {N : ℕ} (hN : 1 ≤ N) :
    |(Rat.fareyCount N 1 : ℝ) - 3 / Real.pi ^ 2 * (N : ℝ)^2| ≤
      N * (2 * (Real.log N + 1) + 2) := by
  have he := Nat.abs_sum_totient_Ioc_sub_le hN (le_refl (0 : ℝ)) zero_le_one le_rfl
  rw [Rat.fareyCount_one, Nat.cast_sum, show Icc 1 N = Ioc 0 N by ext; simp [Nat.succ_le_iff]]
  simpa using he

theorem zero_arc_raw {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : 0 ≤ t) (htN : t ≤ N) :
    |U N (t/N) - F t| ≤ (t*(t+1) + t * (2 * (Real.log N + 1) + 2)) / N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have he := profile_count_error hN ht htN
  have hc := mul_le_mul_of_nonneg_left (card_error hN) (div_nonneg ht hn.le)
  rw [← abs_of_nonneg (div_nonneg ht hn.le), ← abs_mul, abs_of_nonneg (div_nonneg ht hn.le),
    ← mul_assoc, div_mul_cancel₀ _ hn.ne'] at hc
  rw [U, Rat.fareyDiscrepancy_def, div_sub' hn.ne', abs_div, abs_of_pos hn]
  refine div_le_div_of_nonneg_right ?_ hn.le
  let R := (Rat.fareyCount N (t/N) : ℝ) - N * (F t + 3 / Real.pi ^ 2 * t)
  let A := (t / N) * ((Rat.fareyCount N 1 : ℝ) - 3 / Real.pi ^ 2 * (N : ℝ)^2)
  have heq : (Rat.fareyCount N (t/N) : ℝ) - t/N * Rat.fareyCount N 1 - N * F t = R - A := by
    dsimp [R,A]
    field_simp
    ring
  rw [heq]
  exact (abs_sub _ _).trans (add_le_add he hc)

private lemma log_H (N : ℕ) :
    Real.log (N : ℝ) ≤ 2 * H N ^ 8 := by
  have h := Real.log_le_rpow_div (Nat.cast_nonneg N) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [H, ← Real.rpow_mul_natCast (Nat.cast_nonneg N),
    show (1 / 16 : ℝ) * (8 : ℕ) = 1 / 2 by norm_num]
  linarith

theorem zero_arc {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (H N)) :
    |U N (t/N) - F t| ≤ 10 / H N ^ 4 := by
  refine (zero_arc_raw hN ht.1 (ht.2.trans (H_le hN))).trans ?_
  have hp := H_pos hN
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have h := H_ge hN
  have ht1 := ht.1
  have ht2 := ht.2
  have hl := log_H N
  have hl0 := Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N)
  have he : t*(t+1) + t * (2 * (Real.log N + 1) + 2) ≤ 10 * H N ^ 12 := by
    calc
      _ ≤ H N * (H N + 1) + H N * (2 * (2 * H N ^ 8 + 1) + 2) := by gcongr
      _ = H N ^ 2 + 5 * H N + 4 * H N ^ 9 := by ring
      _ ≤ _ := by
        linarith [pow_le_pow_right₀ h (by decide : 2 ≤ 12),
          pow_le_pow_right₀ h (by decide : 9 ≤ 12),
          show H N ≤ H N ^ 12 by simpa using pow_le_pow_right₀ h (by decide : 1 ≤ 12)]
  rw [div_le_div_iff₀ hn (by positivity)]
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ H N ^ 4)).trans_eq (by
    rw [mul_assoc, ← pow_add, show 12 + 4 = (16 : ℕ) by decide, H_pow])

theorem profile_limit {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ ↦ U N (t/N)) atTop (𝓝 (F t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hv : Tendsto (fun N ↦ 10 / H N ^ 4) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using (H_inverse_power 4 (by decide)).const_mul 10
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hv
  filter_upwards [eventually_ge_atTop 1, H_tendsto.eventually (eventually_ge_atTop t)] with N hN htN
  rw [Real.norm_eq_abs]
  exact zero_arc hN ⟨ht, htN⟩

theorem Control.profile_bound (b : Control) {t : ℝ} (ht : 0 ≤ t) : |F t| ≤ 4 * b.C := by
  refine le_of_tendsto (profile_limit ht).abs ?_
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop t)] with N hN htN
  exact b.uniform hN ⟨by positivity, div_le_one_of_le₀ htN (by positivity)⟩

end FareyFourthMoment
