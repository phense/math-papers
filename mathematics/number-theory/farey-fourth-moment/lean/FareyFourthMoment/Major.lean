-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Geometry
public import FareyFourthMoment.Decay
import Mathlib.Tactic

/-!
# A signed profile on every half arc

The common transfer bound is applied at R = N/H. Reflection costs at most
one normalized jump, also when the evaluation point is a Farey fraction.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment

def wave (i : Index) (t : ℝ) : ℝ := if i.2.2 then -(F t / i.1) else F t / i.1

theorem wave_fourth (i : Index) (t : ℝ) : wave i t ^ 4 = F t ^ 4 / (i.1 : ℝ) ^ 4 := by
  unfold wave
  split <;> ring

theorem Control.wave_bound (b : Control) {i : Index} (hq : 0 < i.1)
    {t : ℝ} (ht : 0 ≤ t) : |wave i t| ≤ 4 * b.C := by
  have hq' : (1 : ℝ) ≤ i.1 := by exact_mod_cast hq
  have he := (div_le_self (abs_nonneg (F t)) hq').trans (b.profile_bound ht)
  unfold wave
  split <;> simpa only [abs_neg, abs_div, Nat.abs_cast] using he

theorem Control.major_point (b : Control) {N : ℕ} (hN : 1 ≤ N)
    {i : Index} (hi : i ∈ windows N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (H N)) :
    |U N (point N i t) - wave i t| ≤ 23 * b.C / H N ^ 4 := by
  obtain ⟨hq,hqh,ha,hc⟩ := (mem_windows hN).mp hi
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hq' : (1 : ℝ) ≤ i.1 := by exact_mod_cast hq
  have hqp : (0 : ℝ) < i.1 := by linarith
  have hp := H_pos hN
  have hr : 1 ≤ (N : ℝ) / H N := (one_le_div hp).mpr (H_le hN)
  have hrN : (N : ℝ) / H N ≤ N := div_le_self hn.le (H_ge hN)
  have hqR : (i.1 : ℝ) ≤ N / ((N : ℝ) / H N) := by
    rwa [div_div_eq_mul_div, mul_div_cancel_left₀ _ hn.ne']
  have ht0 := ht.1
  have htR : t/N ≤ 1 / ((N : ℝ) / H N) := by
    rw [div_div_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right ht.2 hn.le
  have hm := base_mem hN ha ht
  have he := b.transfer hr hrN hq hc hqR hm (mul_div_cancel₀ _ hqp.ne') (by positivity) htR
  have hu := b.tiny hr hrN
  rw [H_major hN] at he hu
  have h0 : |U N (t/N) / i.1 - F t / i.1| ≤ 10 * b.C / H N ^ 4 := by
    rw [← sub_div, abs_div, Nat.abs_cast]
    refine ((div_le_self (abs_nonneg _) hq').trans (zero_arc hN ht)).trans ?_
    exact div_le_div_of_nonneg_right (by linarith [b.ge]) (by positivity)
  have hf := reflect_U hN hm
  rw [point_eq hN hi, wave]
  rw [abs_le] at he h0 hf ⊢
  have hpos : 0 < b.C / H N ^ 4 := div_pos b.pos (by positivity)
  simp only [div_eq_mul_inv] at he hu h0 hf hpos ⊢
  split <;> constructor <;> linarith

end FareyFourthMoment
