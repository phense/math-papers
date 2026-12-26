module

public import OneSidedSmoothing.LayerProduct
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# An exponential majorant for the triangular product recursion
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Entire

open Regularity Response

def seed (a : ℝ) := 128*a^2
def rate (a : ℝ) := 4*(512*seed a)

def major (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n+1 => seed a * (512*seed a)^n * catalan n

variable {a : ℝ}

theorem major_nn (ha : 1 ≤ a) (n : ℕ) : 0 ≤ major a n := by
  cases n with
  | zero => exact zero_le_one.trans ha
  | succ k => rw [major,seed]; positivity

theorem major_one (a : ℝ) : major a 1 = seed a := by
  simp [major,catalan_zero]

theorem major_recurrence (a : ℝ) (n : ℕ) :
    major a (n+1+1) =
      512 * ∑ j ∈ Finset.range (n+1), major a (j+1) * major a (n+1-j) := by
  have hc : (catalan (n+1):ℝ) = ∑ j ∈ Finset.range (n+1),
      (catalan j:ℝ) * (catalan (n-j):ℝ) := by
    rw [catalan_succ,Finset.sum_range]
    push_cast
    rfl
  rw [major,hc,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have h := Finset.mem_range.mp hj
  rw [show n+1-j=n-j+1 by omega,major,major,pow_succ,
    show (512*seed a)^n = (512*seed a)^j*(512*seed a)^(n-j) by
      rw [← pow_add,Nat.add_sub_of_le (by omega)]]
  ring

theorem major_step (ha : 1 ≤ a) (n : ℕ) :
    128 * a * major a n ≤ major a (n+1) := by
  cases n with
  | zero => rw [major_one,major,seed]; exact le_of_eq (by ring)
  | succ n =>
    rw [major_recurrence]
    have hn (j : ℕ) (_ : j ∈ Finset.range (n+1)) :
        0 ≤ major a (j+1)*major a (n+1-j) :=
      mul_nonneg (major_nn ha _) (major_nn ha _)
    have hh := Finset.single_le_sum hn (show 0 ∈ Finset.range (n+1) by simp)
    rw [Nat.zero_add,Nat.sub_zero,major_one] at hh
    exact (mul_le_mul_of_nonneg_right (by unfold seed; nlinarith : 128*a ≤ 512*seed a)
      (major_nn ha (n+1))).trans (by linarith only [hh])

theorem major_mono (ha : 1 ≤ a) (n : ℕ) : major a n ≤ major a (n+1) :=
  (le_mul_of_one_le_left (major_nn ha _) (by linarith : 1 ≤ 128*a)).trans (major_step ha n)

theorem major_cross (ha : 1 ≤ a) (n : ℕ) :
    costOfCross (fun k ↦ 16*major a k) (3*a) n ≤ major a (n+1) := by
  have hd : 512*(∑ j ∈ Finset.range n, major a (j+1) * major a (n-j)) ≤ major a (n+1) := by
    cases n with
    | zero => simpa using major_nn ha 1
    | succ k => exact (major_recurrence a k).ge
  have he : (∑ j ∈ Finset.range n, 16*major a (j+1)*(16*major a (n-j))) =
      256*(∑ j ∈ Finset.range n, major a (j+1)*major a (n-j)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  unfold costOfCross
  rw [he]
  linarith only [major_step ha n,hd,major_nn ha (n+1)]

theorem rate_one (ha : 1 ≤ a) : 1 ≤ rate a := by
  unfold rate seed
  nlinarith

theorem major_exp (ha : 1 ≤ a) (n : ℕ) : major a (n+1) ≤ seed a * rate a ^ n := by
  have hc : catalan n ≤ 4^n := by
    rw [catalan_eq_centralBinom_div]
    exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow _)
  have he : (catalan n:ℝ) ≤ (4:ℝ)^n := by exact_mod_cast hc
  rw [major,rate,mul_comm (4:ℝ),mul_pow (512*seed a) 4,← mul_assoc]
  have hs : 0 ≤ seed a := by unfold seed; positivity
  exact mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ seed a*(512*seed a)^n)

end Entire

end MathPapers.OneSidedSmoothing
