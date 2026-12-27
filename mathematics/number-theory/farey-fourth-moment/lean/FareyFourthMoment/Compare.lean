-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Wide
import Mathlib.Tactic

/-!
# Comparing the two fourth-power densities

After factoring the fourth powers, the remaining quadratic terms can be
integrated separately at their own orders.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Set

structure UnitTest (g : ℝ → ℝ) : Prop where
  cont : ContinuousOn g (Icc 0 1)
  size : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ 1
  variation : ∀ x ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, |g x-g z| ≤ dist x z

theorem unitTest_const : UnitTest (fun _ ↦ 1) :=
  ⟨continuousOn_const,fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩

variable {N : ℕ} {S : ℝ}

theorem Fast.double_power (b : Fast) (hN : 1 ≤ N) :
    ((2*N : ℕ) : ℝ)^(-b.r) ≤ (N : ℝ)^(-b.r) :=
  Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hN)
    (by exact_mod_cast (show N ≤ 2*N by omega)) (neg_nonpos.mpr b.r_pos.le)

theorem Fast.double_height (b : Fast) (w : Wide N S) (v : Wide (2*N) S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) :
    |U (2*N) (t/(↑(2*N : ℕ) : ℝ)) - U N (t/N)| ≤ 7 * (N : ℝ)^(-b.r) := by
  have he : t / (↑(2*N : ℕ) : ℝ) = t / (N : ℝ) / 2 := by push_cast; ring
  have hs : t/(N : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 (by positivity),div_le_one_of_le₀ (ht.2.trans w.frame.le) (by positivity)⟩
  have hy := (div_le_div_of_nonneg_right ht.2 (by positivity : 0 ≤ (↑(2*N : ℕ) : ℝ))).trans v.width
  rw [he] at hy ⊢
  have hn : (1 : ℝ) ≤ (↑(2*N : ℕ) : ℝ) := by exact_mod_cast v.frame.hn
  refine (double_zero w.frame.hn hs).trans ((log_cost hn hy).trans ?_)
  exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hn
    (by linarith [b.hi] : -(1/3 : ℝ) ≤ -b.r)).trans (b.double_power w.frame.hn)) (by norm_num)

theorem Fast.double_square (b : Fast) (w : Wide N S) (v : Wide (2*N) S)
    {i : Index} (hi : i ∈ windowsAt S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) :
    |U (2*N) (point (2*N) i t)^2 - U N (point N i t)^2| ≤ 2500*b.C^2 * (N : ℝ)^(-b.r) := by
  have hc := b.pos
  have hq : (1 : ℝ) ≤ i.1 := by exact_mod_cast (w.frame.mem_windows.mp hi).1
  have h₁ := b.window_square w hi ht
  have h₂ := (b.window_square v hi ht).trans (mul_le_mul_of_nonneg_left
    (b.double_power w.frame.hn) (by positivity))
  let a := U (2*N) (t/((2*N : ℕ) : ℝ)) / i.1
  let c := U N (t/N) / i.1
  have ha : |a| ≤ 4*b.C := by
    rw [show a = U (2*N) (t/((2*N : ℕ) : ℝ)) / i.1 from rfl,abs_div,Nat.abs_cast]
    exact (div_le_self (abs_nonneg _) hq).trans (b.uniform v.frame.hn
      ⟨div_nonneg ht.1 (by positivity),div_le_one_of_le₀ (ht.2.trans v.frame.le) (by positivity)⟩)
  have hc' : |c| ≤ 4*b.C := by
    unfold c
    rw [abs_div,Nat.abs_cast]
    exact (div_le_self (abs_nonneg _) hq).trans (b.uniform w.frame.hn
      ⟨div_nonneg ht.1 (by positivity),div_le_one_of_le₀ (ht.2.trans w.frame.le) (by positivity)⟩)
  have hd : |a-c| ≤ 7*(N : ℝ)^(-b.r) := by
    unfold a c
    rw [← sub_div,abs_div,Nat.abs_cast]
    exact (div_le_self (abs_nonneg _) hq).trans (b.double_height w v ht)
  have he : |a^2-c^2| ≤ 56*b.C^2*(N : ℝ)^(-b.r) := by
    rw [show a^2-c^2 = (a-c)*(a+c) by ring,abs_mul]
    refine (mul_le_mul hd ((abs_add_le a c).trans (add_le_add ha hc')) (abs_nonneg _)
      (by positivity)).trans ?_
    have hl : b.C ≤ b.C^2 := by nlinarith [b.ge]
    rw [show 7*(N : ℝ)^(-b.r) * (4*b.C+4*b.C) = 56*b.C*(N : ℝ)^(-b.r) by ring]
    gcongr
  change |U (2*N) (point (2*N) i t)^2 - a^2| ≤ _ at h₂
  change |U N (point N i t)^2 - c^2| ≤ _ at h₁
  rw [abs_sub_comm] at h₁
  refine (abs_sub_le _ (a^2) _).trans ((add_le_add h₂
    ((abs_sub_le _ (c^2) _).trans (add_le_add he h₁))).trans ?_)
  linarith [show 0 ≤ b.C^2*(N : ℝ)^(-b.r) by positivity]

private theorem weighted_difference {a c u z D B : ℝ} (hu : |u| ≤ 1) (hz : |u-z| ≤ 2*D)
    (hd : 0 ≤ D) (hb : 0 ≤ B) (hc : c^2 ≤ 16*B)
    (he : |a^2-c^2| ≤ 2500*B*D) :
    |u*a^4 - z*c^4| ≤ 2600*B*D*(a^2+c^2) := by
  rw [show u*a^4 - z*c^4 = u*(a^2-c^2)*(a^2+c^2) + (u-z)*c^2*c^2 by ring]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_of_nonneg (sq_nonneg c),
    abs_of_nonneg (show 0 ≤ a^2+c^2 by positivity)]
  have h₁ := mul_le_mul (mul_le_mul hu he (abs_nonneg _) zero_le_one)
    (le_refl (a^2+c^2)) (by positivity) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul hz hc (sq_nonneg _) (by positivity)) (sq_nonneg c)
  have ha₀ : 0 ≤ B*D*a^2 := by positivity
  have hc₀ : 0 ≤ B*D*c^2 := by positivity
  refine (add_le_add h₁ h₂).trans ?_
  linarith

theorem Fast.double_test (b : Fast) (w : Wide N S) (v : Wide (2*N) S)
    {g : ℝ → ℝ} (hg : UnitTest g) {i : Index} (hi : i ∈ windowsAt S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) :
    |g (point (2*N) i t) * U (2*N) (point (2*N) i t)^4 -
      g (point N i t) * U N (point N i t)^4| ≤
      2600*b.C^2 * (N : ℝ)^(-b.r) * (U (2*N) (point (2*N) i t)^2 + U N (point N i t)^2) := by
  have h₁ := w.frame.point_unit hi ht
  have h₂ := v.frame.point_unit hi ht
  refine weighted_difference (hg.size _ h₂) ?_ (by positivity) (sq_nonneg _) ?_
    (b.double_square w v hi ht)
  · refine (hg.variation _ h₂ _ h₁).trans ((dist_triangle _ (center i) _).trans ?_)
    rw [dist_comm (center i),two_mul ((N : ℝ)^(-b.r))]
    exact add_le_add ((v.dist b hi ht).trans (b.double_power w.frame.hn)) (w.dist b hi ht)
  · rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (b.uniform w.frame.hn h₁) 2).trans_eq (by ring)

end FareyFourthMoment
