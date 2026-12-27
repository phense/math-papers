-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.PrefixEstimate
public import FareyFourthMoment.ProfileIncrements
public import FareyFourthMoment.Primitive
public import FareyFourthMoment.Wide
import Mathlib.Tactic

/-!
# Two rotations as tests of the finite Mertens transform
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment.Prefix
open Set

def rot (x : ℝ) (k : ℕ) := saw ((k:ℝ)*x)

def centered (a q : ℕ) (k : ℕ) := rot ((a:ℝ)/q) k - rot 0 k / q

variable {N a q : ℕ} {x t ε : ℝ}

theorem rot_sum (hn : 1 ≤ N) (hx : x ∈ Icc (0:ℝ) 1) :
    testSum (rot x) N = -(Rat.fareyDiscrepancy N x + 1/2) := by
  rw [SecondMoment.bernoulli1_expansion hn hx.1 hx.2,neg_neg,testSum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem centered_sum (hn : 1 ≤ N) (hq : 0 < q) (ha : a ≤ q) :
    testSum (centered a q) N =
      -(Rat.fareyDiscrepancy N ((a:ℝ)/q) + 1/2) + (1/2)/(q:ℝ) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have hx : (a:ℝ)/q ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hp).mpr (by exact_mod_cast ha)⟩
  have he : testSum (centered a q) N = testSum (rot ((a:ℝ)/q)) N - testSum (rot 0) N/q := by
    unfold testSum centered
    simp_rw [sub_mul,div_mul_eq_mul_div,Finset.sum_sub_distrib,Finset.sum_div]
  rw [he,rot_sum hn hx,rot_sum hn (left_mem_Icc.mpr zero_le_one),
    Rat.fareyDiscrepancy_zero_right]
  ring

theorem centered_bound (hq : 0 < q) (ha : Nat.Coprime a q) (N : ℕ) :
    Bound (centered a q) N (2*q) := by
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨by linarith,?_,?_⟩
  · intro k _
    unfold centered
    refine (abs_sub _ _).trans ?_
    rw [abs_div,Nat.abs_cast]
    exact (add_le_add (abs_saw _) ((div_le_self (abs_nonneg _) hp).trans
      (abs_saw _))).trans_eq (by norm_num)
  · intro m _
    have he : (q:ℝ)*((a:ℝ)/q) = a + 0 := by
      rw [add_zero,mul_div_cancel₀ _ (by positivity)]
    unfold centered
    rw [Finset.sum_sub_distrib,← Finset.sum_div]
    simpa only [rotation,rot,mul_zero,add_zero] using rotation_transfer m hq ha he le_rfl

theorem near_bound (hn : 1 ≤ N) (ht : 1 ≤ t) (ht' : t^2 ≤ N) :
    Bound (rot (t/N)) N (2*N/t) := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hn'
  have ht0 := zero_lt_one.trans_le ht
  have htn : t ≤ N := by nlinarith
  have hy : t/N ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hp).mpr htn⟩
  refine ⟨(one_le_div ht0).mpr (by linarith),fun _ _ ↦ (abs_saw _).trans (by norm_num),?_⟩
  intro m hm
  have hw := weighted_rotation m hy
  rw [abs_mul,abs_of_pos (by positivity : 0 < t/(N:ℝ))] at hw
  change |rotation m (t/N)| ≤ 2*N/t
  rw [← mul_le_mul_iff_right₀ (by positivity : 0 < t/(N:ℝ))]
  refine hw.trans ?_
  have hu : (m:ℝ)*(t/N)^2 ≤ 1 := by
    rw [div_pow,← mul_div_assoc,div_le_one (by positivity)]
    exact (mul_le_mul (Nat.cast_le.mpr hm) ht' (sq_nonneg _) (by positivity)).trans_eq (sq _).symm
  rw [show t/N*(2*N/t) = (2:ℝ) by field_simp]
  linarith

structure Transform (ε : ℝ) where
  K : ℝ
  ge : 1 ≤ K
  pos : 0 < ε
  test : ∀ {N : ℕ}, 4 ≤ N → ∀ {b : ℕ → ℝ} {B : ℝ}, Bound b N B →
    |testSum b N| ≤ K * Real.sqrt B * (N:ℝ)^(1/2+ε)

theorem transform_of_rh (rh : RiemannHypothesis) (he : 0 < ε) : Nonempty (Transform ε) := by
  obtain ⟨K,hK,hh⟩ := estimate_of_rh rh he
  exact ⟨⟨K,hK,he,hh⟩⟩

theorem Transform.K_pos (b : Transform ε) : 0 < b.K := zero_lt_one.trans_le b.ge

theorem Transform.unit (b : Transform ε) (hn : 4 ≤ N) {B : ℝ} {u : ℕ → ℝ}
    (hu : Bound u N B) (hx : |Rat.fareyDiscrepancy N x| ≤ |testSum u N| + 1) :
    |U N x| ≤ (b.K+1)*Real.sqrt B*(N:ℝ)^(-(1/2)+ε) := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn'
  have he := b.pos
  have h1 := one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hu.ge)
    (Real.one_le_rpow hn' (by positivity : 0 ≤ (1/2:ℝ)+ε))
  rw [U,abs_div,Nat.abs_cast,div_le_iff₀ hp,mul_assoc _ ((N:ℝ)^_) (N:ℝ),
    ← Real.rpow_add_one hp.ne',show -(1/2:ℝ)+ε+1 = 1/2+ε by ring]
  exact hx.trans ((add_le_add (b.test hn hu) h1).trans_eq (by ring))

/-- Uniform in every reduced center in the closed interval, including 0 and 1. -/
theorem Transform.center (b : Transform ε) (hn : 4 ≤ N) (hq : 0 < q)
    (ha : Nat.Coprime a q) (haq : a ≤ q) :
    |U N ((a:ℝ)/q)| ≤ 2*(b.K+1)*Real.sqrt q*(N:ℝ)^(-(1/2)+ε) := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h : |Rat.fareyDiscrepancy N ((a:ℝ)/q)| ≤ |testSum (centered a q) N|+1 := by
    rw [centered_sum (by omega) hq haq]
    have hd := div_le_self (by norm_num : (0:ℝ) ≤ 1/2) hq1
    have hh : (0:ℝ) ≤ 1/2/q := by positivity
    rw [abs_le]
    constructor <;> linarith [le_abs_self (-(Rat.fareyDiscrepancy N ((a:ℝ)/q) + 1/2) + 1/2/q),
      neg_le_abs (-(Rat.fareyDiscrepancy N ((a:ℝ)/q) + 1/2) + 1/2/q)]
  refine (b.unit hn (centered_bound hq ha N) h).trans ?_
  have hk := b.K_pos
  rw [Real.sqrt_mul zero_le_two]
  have h2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt zero_le_two]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity))
      (by positivity : 0 ≤ b.K+1)) (by positivity)).trans_eq (by ring)

theorem center_of_rh (rh : RiemannHypothesis) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N a q : ℕ}, 4 ≤ N → 0 < q → a.Coprime q → a ≤ q →
      |U N ((a:ℝ)/q)| ≤ C * Real.sqrt q * (N:ℝ)^(-(1/2)+ε) := by
  obtain ⟨b⟩ := transform_of_rh rh he
  have hk := b.K_pos
  exact ⟨2*(b.K+1),by positivity,fun hn hq ha hl ↦ b.center hn hq ha hl⟩

end FareyFourthMoment.Prefix
