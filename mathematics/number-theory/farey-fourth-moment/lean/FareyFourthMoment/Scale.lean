-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Minor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# The order-dependent window
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter Topology

def H (N : ℕ) := (N : ℝ) ^ (1 / 16 : ℝ)

theorem H_tendsto : Tendsto H atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp tendsto_natCast_atTop_atTop

theorem H_ge {N : ℕ} (hN : 1 ≤ N) : 1 ≤ H N :=
  Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)

theorem H_pos {N : ℕ} (hN : 1 ≤ N) : 0 < H N := zero_lt_one.trans_le (H_ge hN)

theorem H_pow (N : ℕ) : H N ^ 16 = (N : ℝ) := by
  rw [H, ← Real.rpow_mul_natCast (Nat.cast_nonneg N), show (1 / 16 : ℝ) * (16 : ℕ) = 1 by norm_num,
    Real.rpow_one]

theorem H_le {N : ℕ} (hN : 1 ≤ N) : H N ≤ N := by
  simpa only [H, Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN : (1 : ℝ) ≤ N)
      (by norm_num : (1 / 16 : ℝ) ≤ 1)

theorem H_sq_le {N : ℕ} (hN : 1 ≤ N) : H N ^ 2 ≤ N :=
  (pow_le_pow_right₀ (H_ge hN) (by decide : 2 ≤ 16)).trans_eq (H_pow N)

theorem H_gap {N : ℕ} (h : 2 ≤ H N) : 2 * H N ^ 2 < N := by
  have hp : 1 ≤ H N := by linarith
  calc
    _ < H N ^ 4 := by nlinarith [show 4 ≤ H N ^ 2 by nlinarith, sq_nonneg (H N ^ 2 - 2)]
    _ ≤ H N ^ 16 := pow_le_pow_right₀ hp (by decide)
    _ = _ := H_pow N

theorem H_width : Tendsto (fun N ↦ H N / (N : ℝ)) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 15 / 16)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  change (N : ℝ) ^ (-(15/16 : ℝ)) = H N / N
  rw [show -(15/16 : ℝ) = 1/16 - 1 by norm_num,
    Real.rpow_sub (by positivity), Real.rpow_one]
  rfl

theorem H_saving (N : ℕ) : saving (H N) = (N : ℝ) ^ (-(1/60 : ℝ)) := by
  rw [saving, H, ← Real.rpow_mul (by positivity)]
  norm_num

theorem H_major {N : ℕ} (hN : 1 ≤ N) :
    saving ((N : ℝ) / H N) = 1 / H N ^ 4 := by
  have hp := H_pos hN
  have he : (N : ℝ) / H N = H N ^ 15 := by
    rw [div_eq_iff hp.ne', ← pow_succ, H_pow]
  rw [he, saving, Real.rpow_neg (by positivity), one_div, ← Real.rpow_natCast_mul hp.le,
    show (15 : ℕ) * (4/15 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]

theorem H_inverse_power (k : ℕ) (hk : 0 < k) :
    Tendsto (fun N ↦ 1 / H N ^ k) atTop (𝓝 0) := by
  simp only [one_div]
  exact (tendsto_pow_atTop hk.ne' |>.comp H_tendsto).inv_tendsto_atTop

/-- Uniform power saving outside the arcs, including the centers and the outer edges. -/
theorem Control.minor_bound (b : Control) {N : ℕ} (hN : 1 ≤ N)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (ha : Away N (H N) x) :
    |Rat.fareyDiscrepancy N x| ≤ 17 * b.C * (N : ℝ) ^ (59 / 60 : ℝ) := by
  have he := b.minor (H_ge hN) (H_le hN) (H_sq_le hN) hx ha
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  rw [H_saving, U, abs_div, abs_of_pos hp, div_le_iff₀ hp] at he
  refine he.trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add_one hp.ne', show -(1/60 : ℝ) + 1 = 59/60 by norm_num]

theorem minor_sup_of_rh (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ x ∈ Set.Icc (0 : ℝ) 1, Away N (H N) x →
      |Rat.fareyDiscrepancy N x| ≤ C * (N : ℝ) ^ (59/60 : ℝ) := by
  obtain ⟨b⟩ := control_of_rh rh
  have := b.pos
  exact ⟨17 * b.C, by positivity, fun _ hN _ hx ha ↦ b.minor_bound hN hx ha⟩

end FareyFourthMoment
