-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.PrefixBox
import Mathlib.Tactic

/-!
# Assembling the truncated Perron formula for a changing polynomial
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment.Prefix
open MeasureTheory PaperLib.ArithmeticFunction

def single (k : ℕ) (y : ℝ) (z : ℂ) := (k:ℂ)^(-z) * factor y z

variable {a : ℕ → ℝ} {k N : ℕ} {σ c T y B : ℝ}

theorem Box.single_int (w : Box σ c T) (hk : 0 < k) (hy : 0 < y) :
    IntervalIntegrable (fun t ↦ single k y (line c t)) volume (-T) T := by
  have hn : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hc : Continuous (fun t ↦ (k:ℂ)^(-line c t)) := by
    simp_rw [Complex.cpow_def_of_ne_zero hn]
    unfold line
    fun_prop
  exact (hc.continuousOn.mul (w.right_cont hy)).intervalIntegrable

theorem Box.assemble (w : Box σ c T) (hy : 0 < y) (a : ℕ → ℝ) (N : ℕ) :
    normalized (integrand a N y) c T =
      ∑ k ∈ Finset.Icc 1 N, (a k : ℂ) * normalized (single k y) c T := by
  have he (z : ℂ) : integrand a N y z =
      ∑ k ∈ Finset.Icc 1 N, (a k : ℂ) * single k y z := by
    rw [integrand,poly,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  unfold normalized vertical
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (s := Finset.Icc 1 N)
    (f := fun k t ↦ (a k : ℂ)*single k y (line c t))
    (fun k hk ↦ (w.single_int (Finset.mem_Icc.mp hk).1 hy).const_mul _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [intervalIntegral.integral_const_mul,mul_left_comm]

/-- Perron is applied separately to each dilation, before summing the errors. -/
theorem perron :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ c T y : ℝ} {a : ℕ → ℝ} {N : ℕ} {B : ℝ}, Box σ c T →
      Bound a N B → 3 ≤ N → y = (N:ℝ)+1/2 → c = 1+1/Real.log y →
      ‖normalized (integrand a N y) c T - (testSum a N : ℂ)‖ ≤ N*(C*y*Real.log y/T) := by
  obtain ⟨C,hC,h⟩ := ArithmeticFunction.exists_perron_bounded_error_log
  refine ⟨C,hC,?_⟩
  intro σ c T y a N B w b hn hy hc
  have hp : 0 < y := by rw [hy]; positivity
  have hs (k : ℕ) (hk : 0 < k) :
      ‖normalized (single k y) c T - (mertens ((N/k : ℕ) : ℝ) : ℂ)‖ ≤ C*y*Real.log y/T := by
    have hu := h N T (dilation k) hn w.high (dilation_bound k)
    dsimp only at hu
    rw [← hy,← hc,dilation_sum hk] at hu
    have he (t : ℝ) : LSeries (dilation k) ((c:ℂ) + t * Complex.I) *
        TauCeti.perronIntegrand y c t = single k y (line c t) :=
      right_term w.right hk y t
    simp_rw [he] at hu
    exact hu
  rw [w.assemble hp,testSum,Complex.ofReal_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ Finset.Icc 1 N, C*y*Real.log y/T := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Complex.ofReal_mul,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (b.coeff k hk)).trans
        (hs k (Finset.mem_Icc.mp hk).1)
    _ = _ := by simp

end FareyFourthMoment.Prefix
