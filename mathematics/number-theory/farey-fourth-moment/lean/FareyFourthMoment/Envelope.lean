-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Kernel
public import FareyFourthMoment.Truncation
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# A fourth-power summable envelope for Mertens sums

Writing t = 2^(1/4), the j-th bound is r(j) t^(3j) for all integers through
2^(j+1). A power estimate with exponent strictly below 3/4 suffices.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open PaperLib.ArithmeticFunction FareyFourthMoment.Dyadic

structure Envelope where
  r : ℕ → ℝ
  nonneg : ∀ j, 0 ≤ r j
  summable : Summable (fun j ↦ r j ^ 4)
  bound : ∀ j n : ℕ, n ≤ 2^(j+1) → |mertens (n : ℝ)| ≤ r j * scale j ^ 3

def Cancellation : Prop := Nonempty Envelope

theorem Dyadic.scale_cube (j : ℕ) :
    scale j ^ 3 = ((2 : ℝ) ^ j) ^ (3 / 4 : ℝ) := by
  rw [← scale_fourth j, ← Real.rpow_natCast (scale j) 4,
    ← Real.rpow_mul (scale_pos j).le, show ((4 : ℕ) : ℝ) * (3/4) = (3 : ℕ) by norm_num,
    Real.rpow_natCast]

theorem cancellation_of_power {θ C : ℝ} (hθ : 0 ≤ θ) (hlt : θ < 3/4) (hc : 0 ≤ C)
    (h : ∀ n : ℕ, 1 ≤ n → |mertens (n : ℝ)| ≤ C * (n : ℝ)^θ) : Cancellation := by
  let d := (2 : ℝ) ^ (θ - 3/4)
  have hd : 0 < d := Real.rpow_pos_of_pos (by norm_num) _
  have hd' : d < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨⟨fun j ↦ C * (2 : ℝ)^θ * d^j, fun _ ↦ by positivity, ?_, ?_⟩⟩
  · have hg := summable_geometric_of_lt_one (pow_nonneg hd.le 4)
      (pow_lt_one₀ hd.le hd' (by decide : (4 : ℕ) ≠ 0))
    refine (hg.mul_left ((C * (2 : ℝ)^θ)^4)).congr fun j ↦ ?_
    rw [mul_pow (C * (2 : ℝ)^θ) (d^j), ← pow_mul, Nat.mul_comm, pow_mul]
  · intro j n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · rw [Nat.cast_zero, mertens_zero, abs_zero]
      exact mul_nonneg (by positivity) (pow_nonneg (scale_pos _).le _)
    refine (h n hn').trans ?_
    calc
      _ ≤ C * ((2 : ℝ)^(j+1))^θ := by
        gcongr
        exact_mod_cast hn
      _ = _ := by
        rw [scale_cube, pow_succ, Real.mul_rpow (by positivity) (by norm_num)]
        have he : d^j * ((2 : ℝ)^j)^(3/4 : ℝ) = ((2 : ℝ)^j)^θ := by
          unfold d
          rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm (θ - 3/4),
            Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
            ← Real.rpow_add (by positivity), sub_add_cancel]
        rw [mul_assoc (C * (2 : ℝ)^θ), he]
        ring

theorem cancellation_of_rh (rh : RiemannHypothesis) : Cancellation := by
  obtain ⟨b⟩ := control_of_rh rh
  exact cancellation_of_power (by norm_num : (0 : ℝ) ≤ 3/5) (by norm_num) b.pos.le
    (fun n _ ↦ b.bound n)

theorem Envelope.power_bound (b : Envelope) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, |mertens (n : ℝ)| ≤ C * (n : ℝ) ^ (3/4 : ℝ) := by
  let S := ∑' j, b.r j ^ 4
  have hs : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  refine ⟨1 + S,by linarith,?_⟩
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow (by norm_num : (3/4 : ℝ) ≠ 0)]
  let j := Nat.log 2 n
  have hj : 2^j ≤ n := Nat.pow_log_le_self _ hn.ne'
  have hu : n ≤ 2^(j+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hr : b.r j ≤ 1 + S := by
    have he : b.r j ^ 4 ≤ S := b.summable.le_tsum j (fun _ _ ↦ by positivity)
    rcases le_total (b.r j) 1 with h | h
    · linarith
    have h' : b.r j ≤ b.r j ^ 4 := by
      simpa only [pow_one] using pow_le_pow_right₀ h (by decide : 1 ≤ 4)
    linarith
  refine (b.bound j n hu).trans ?_
  rw [scale_cube]
  have hr' := b.nonneg j
  gcongr
  exact_mod_cast hj

end FareyFourthMoment
