module

public import SignedAbelRemainder.Scale
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Chebyshev

/-! # Finite inversion at the prime-power cutoff -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

open Chebyshev

def mob (d : ℕ) : ℝ := ArithmeticFunction.moebius d

def rootPsi (j : ℕ) (u : ℝ) : ℝ := psi (exp (speed j*u))

lemma mob_abs (j : ℕ) : |mob j| ≤ 1 := by
  unfold mob
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := j))

lemma mob_sum (n : ℕ) :
    ∑ d ∈ n.divisors, mob d = if n = 1 then 1 else 0 := by
  have h := DFunLike.congr_fun
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℝ)) n
  rw [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply] at h
  simpa only [ArithmeticFunction.intCoe_apply, mob] using h

/-- Each power with exponent m contributes once to the column d precisely when d divides m. -/
lemma rootPsi_column {u : ℝ} (hu : b ≤ u) {M : ℕ} (hM : ⌊u/b⌋₊ ≤ M)
    {d : ℕ} (hd : 0 < d) :
    rootPsi d u = ∑ m ∈ Finset.Icc 1 M,
      if d ∣ m then theta (exp (speed m*u)) else 0 := by
  have hbp := b_pos
  have hup := hbp.trans_le hu
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hk : ⌊log (exp (speed d*u))/log 2⌋₊ ≤ M/d := by
    rw [log_exp,Nat.le_div_iff_mul_le hd]
    apply le_trans _ hM
    apply Nat.le_floor
    rw [Nat.cast_mul]
    have h := Nat.floor_le (show 0 ≤ speed d*u/b from
      div_nonneg (mul_nonneg (speed_pos hd).le hup.le) hbp.le)
    exact (mul_le_mul_of_nonneg_right h hdp.le).trans_eq (by unfold speed; field_simp)
  rw [rootPsi,psi_eq_sum_theta' (exp_pos _).le hk,← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ ↦ k*d) ?_ ?_ ?_ ?_
  · intro k hk'
    obtain ⟨hk1,hk2⟩ := Finset.mem_Icc.mp hk'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hk1 hd,(Nat.le_div_iff_mul_le hd).mp hk2⟩,dvd_mul_left _ _⟩
  · intro a _ c _ e
    exact Nat.eq_of_mul_eq_mul_right hd e
  · intro m hm
    obtain ⟨hm,hdiv⟩ := Finset.mem_filter.mp hm
    obtain ⟨k,rfl⟩ := hdiv
    rw [mul_comm d k] at hm ⊢
    obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hm
    exact ⟨k,Finset.mem_Icc.mpr ⟨(Nat.pos_of_mul_pos_right hl),
      (Nat.le_div_iff_mul_le hd).mpr hh⟩,rfl⟩
  · intro k hk'
    have hkp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from (Finset.mem_Icc.mp hk').1)
    rw [rpow_def_of_pos (exp_pos _), log_exp]
    congr 2
    unfold speed
    push_cast
    field_simp

theorem inversion {u : ℝ} (hu : b ≤ u) {M : ℕ} (hM : ⌊u/b⌋₊ ≤ M) :
    theta (exp u) = ∑ d ∈ Finset.Icc 1 M, mob d * rootPsi d u := by
  have hm : 1 ≤ M := le_trans (Nat.le_floor (by
    rw [Nat.cast_one]; exact (one_le_div b_pos).mpr hu)) hM
  symm
  calc
    _ = ∑ d ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 M,
          if d ∣ m then mob d * theta (exp (speed m*u)) else 0 := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [rootPsi_column hu hM (Finset.mem_Icc.mp hd).1,Finset.mul_sum]
      simp only [mul_ite,mul_zero]
    _ = ∑ m ∈ Finset.Icc 1 M, if m = 1 then theta (exp u) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m h ↦ ?_
      obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp h
      have he : (Finset.Icc 1 M).filter (fun d ↦ d ∣ m) = m.divisors := by
        ext d
        rw [Finset.mem_filter]
        exact ⟨fun h' ↦ Nat.mem_divisors.mpr ⟨h'.2,by omega⟩,
          fun h' ↦ ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h',
            (Nat.divisor_le h').trans hh⟩,(Nat.mem_divisors.mp h').1⟩⟩
      rw [← Finset.sum_filter,he,← Finset.sum_mul,mob_sum]
      by_cases e : m = 1 <;> simp [e,speed]
    _ = _ := by simp [hm]

def omitted (N : ℕ) (u : ℝ) : ℝ :=
  theta (exp u) - ∑ j ∈ Finset.Icc 1 N, mob j * rootPsi j u

private lemma one_power {v : ℝ} (hv : 0 < v) {j n : ℕ} (hn : 0 < n) (hj : n ≤ j) :
    |mob j * rootPsi j v| ≤ (log 4 + 4) * exp (speed n*v) := by
  have hm : speed j ≤ speed n :=
    (one_div_le_one_div_of_le (by exact_mod_cast hn) (by exact_mod_cast hj))
  have hc : 0 ≤ log 4 + 4 := by positivity
  rw [abs_mul,rootPsi,abs_of_nonneg (psi_nonneg _)]
  refine (mul_le_of_le_one_left (psi_nonneg _) (mob_abs j)).trans ?_
  exact (psi_le_const_mul_self (exp_pos _).le).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm hv.le)) hc)

/-- The first omitted term must be separated before bounding the remaining column count. -/
theorem omitted_bound (N : ℕ) :
    omitted N =O[atTop] (fun v ↦ exp (speed (N+1)*v)) := by
  let a := speed (N+1)
  let d := speed (N+2)
  let C := log 4 + 4
  have hc : 0 < C := by unfold C; positivity
  have hg : d < a := speed_anti (by omega) (by omega)
  have he := (isLittleO_rpow_exp_pos_mul_atTop 1 (sub_pos.mpr hg)).bound b_pos
  refine IsBigO.of_bound (2*C) ?_
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop (((N:ℝ)+1)*b),he] with v hv hN he'
  have hvp := b_pos.trans_le hv
  let M := ⌊v/b⌋₊
  have hm : N+1 ≤ M := Nat.le_floor (by
    push_cast; exact (le_div_iff₀ b_pos).mpr hN)
  have hvM : (M:ℝ) ≤ exp ((a-d)*v) := by
    rw [rpow_one,Real.norm_of_nonneg hvp.le,Real.norm_of_nonneg (exp_pos _).le,mul_comm b] at he'
    exact (Nat.floor_le (div_nonneg hvp.le b_pos.le)).trans ((div_le_iff₀ b_pos).mpr he')
  let f := fun j ↦ mob j * rootPsi j v
  have hs : (∑ j ∈ Finset.Icc 1 M, f j) =
      (∑ j ∈ Finset.Icc 1 N, f j) + f (N+1) + ∑ j ∈ Finset.Icc (N+2) M, f j := by
    rw [← Finset.sum_Icc_succ_top (show 1 ≤ N+1 by omega)]
    simp only [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one]
    exact (Finset.sum_Ico_consecutive f (by omega) (by omega)).symm
  have ht : |∑ j ∈ Finset.Icc (N+2) M, f j| ≤ C * exp (a*v) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    have hcard : ((Finset.Icc (N+2) M).card:ℝ) ≤ exp ((a-d)*v) := by
      refine le_trans ?_ hvM
      exact_mod_cast (show (Finset.Icc (N+2) M).card ≤ M by rw [Nat.card_Icc]; omega)
    refine (Finset.sum_le_card_nsmul _ _ (C * exp (d*v)) (fun j hj ↦
      one_power hvp (show 0 < N+2 by omega) (Finset.mem_Icc.mp hj).1)).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ C * exp (d*v))).trans_eq ?_
    rw [mul_left_comm,← exp_add,show (a-d)*v+d*v = a*v by ring]
  have hmain : |f (N+1)| ≤ C * exp (a*v) := one_power hvp (by omega) le_rfl
  change ‖theta (exp v) - ∑ j ∈ Finset.Icc 1 N, f j‖ ≤ 2*C*‖exp (a*v)‖
  rw [inversion hv (M := M) le_rfl, show (∑ d ∈ Finset.Icc 1 M, mob d * rootPsi d v) =
    ∑ j ∈ Finset.Icc 1 M, f j from rfl, hs,add_assoc,add_sub_cancel_left,
    Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]
  exact (abs_add_le ..).trans (by linarith)

end
end MathPapers.SignedAbel
