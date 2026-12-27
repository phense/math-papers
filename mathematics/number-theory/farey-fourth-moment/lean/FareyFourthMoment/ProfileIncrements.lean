-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Increments
public import FareyFourthMoment.Profile
import Mathlib.Tactic

/-!
# A uniform approximation for increments, without RH

The doubling error at fixed t is a first difference of a positive budget.
Subtracting the value at the center removes the height that needs Mertens
cancellation. At a left endpoint there can also be one uncompensated jump.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter Topology Set

private def budget (t : ℝ) (N : ℕ) := t/N * (1+Real.log (4*(N : ℝ)))

private theorem profile_step {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) (htn : t ≤ n) :
    |U n (t/n) - U (2*n) (t/((2*n : ℕ) : ℝ))| ≤ budget t n - budget t (2*n) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : t/n ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hp).mpr htn⟩
  rw [abs_sub_comm, show t / ((2*n : ℕ) : ℝ) = t/n/2 by push_cast; ring]
  refine (double_zero hn hx).trans_eq ?_
  unfold budget
  push_cast
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hp.ne',
    Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hp.ne',
    Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity : 2*(n : ℝ) ≠ 0),
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hp.ne',
    show Real.log 4 = Real.log 2 + Real.log 2 by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num]
  ring

/-- At every distance through the entire unit interval, the error is linear in t. -/
theorem profile_error {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ N) :
    |U N (t/N) - F t| ≤ t/N * (1+Real.log (4*(N : ℝ))) := by
  let f (n : ℕ) := U n (t/n)
  have hlo (j : ℕ) : N ≤ 2^j*N := le_mul_of_one_le_left (Nat.zero_le _)
    (one_le_pow₀ (by decide : (1:ℕ) ≤ 2))
  have hind (j : ℕ) : |f N - f (2^j*N)| ≤ budget t N - budget t (2^j*N) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := profile_step (hN.trans (hlo j)) ht (htN.trans (Nat.cast_le.mpr (hlo j)))
      rw [pow_succ', mul_assoc]
      exact (abs_sub_le _ (f (2^j*N)) _).trans ((add_le_add ih hh).trans_eq (by ring))
  have hlim : Tendsto (fun j : ℕ ↦ 2^j*N) atTop atTop := by
    refine tendsto_atTop_mono (f := fun j : ℕ ↦ 2^j) ?_
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
    exact fun j ↦ le_mul_of_one_le_right (Nat.zero_le _) hN
  refine le_of_tendsto (((profile_limit ht).comp hlim).const_sub (f N)).abs ?_
  refine Eventually.of_forall fun j ↦ (hind j).trans (sub_le_self _ ?_)
  have h : (1 : ℝ) ≤ ((2^j*N : ℕ) : ℝ) := by exact_mod_cast hN.trans (hlo j)
  exact mul_nonneg (by positivity) (add_nonneg zero_le_one (Real.log_nonneg (by linarith)))

variable {N a q : ℕ} {t : ℝ}

/-- Uniform in the rational center, without a restriction on q in terms of N. -/
theorem rational_profile_right (hN : 1 ≤ N) (hq : 0 < q) (ha : Nat.Coprime a q)
    (haq : a < q) (ht : 0 ≤ t) (htN : t ≤ N) :
    |U N ((a + t/N)/q) - U N ((a : ℝ)/q) - F t/q| ≤
      t/N * (1+Real.log N) + t/N * (1+Real.log (4*(N : ℝ)))/q := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hy : t/N ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hp).mpr htN⟩
  refine (abs_sub_le _ (U N (t/N) / q) _).trans
    (add_le_add (U_increment hN hq ha haq hy) ?_)
  rw [← sub_div,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (profile_error hN ht htN) (by positivity)

private theorem signed_reflection (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    U N (1-x) + U N x ∈ Icc (-(1/(N : ℝ))) 0 := by
  refine ⟨(abs_le.mp (reflect_U hN hx)).1, ?_⟩
  have hc : ((Rat.fareyFinset N).filter fun r : ℚ ↦ (r : ℝ) = x).card ≤ 1 :=
    Finset.card_le_one.mpr fun _ h _ h' ↦
      Rat.cast_injective ((Finset.mem_filter.mp h).2.trans (Finset.mem_filter.mp h').2.symm)
  rw [U,U,← add_div,reflection hN hx]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hc)) (by positivity)

/-- Reflection can change the increment by at most one jump, even when q > N. -/
theorem rational_profile_left (hN : 1 ≤ N) (hq : 0 < q) (ha : Nat.Coprime a q)
    (ha0 : 0 < a) (haq : a ≤ q) (ht : 0 ≤ t) (htN : t ≤ N) :
    |U N (((a : ℝ) - t/N)/q) - U N ((a : ℝ)/q) + F t/q| ≤
      t/N * (1+Real.log N) + t/N * (1+Real.log (4*(N : ℝ)))/q + 1/N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  have hy : t/N ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hn).mpr htN⟩
  have hu : (a : ℝ) ≤ q := by exact_mod_cast haq
  have hc := signed_reflection hN (show (a : ℝ)/q ∈ Icc (0 : ℝ) 1 from
    ⟨by positivity,(div_le_one hp).mpr hu⟩)
  have hx := signed_reflection hN (show ((a : ℝ)-t/N)/q ∈ Icc (0 : ℝ) 1 from
    ⟨div_nonneg (sub_nonneg.mpr (hy.2.trans (by exact_mod_cast ha0))) hp.le,
      (div_le_one hp).mpr ((sub_le_self _ hy.1).trans hu)⟩)
  have he := rational_profile_right hN hq ((Nat.coprime_self_sub_left haq).mpr ha)
    (by omega) ht htN
  rw [Nat.cast_sub haq,
    show ((q : ℝ)-a+t/N)/q = 1-((a : ℝ)-t/N)/q by field_simp; ring,
    show ((q : ℝ)-a)/q = 1-(a : ℝ)/q by field_simp] at he
  rw [abs_le]
  constructor <;> linarith only [hc.1,hc.2,hx.1,hx.2,(abs_le.mp he).1,(abs_le.mp he).2]

end FareyFourthMoment
