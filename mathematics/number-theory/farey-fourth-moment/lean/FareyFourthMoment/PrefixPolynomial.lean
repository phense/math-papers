-- SPDX-License-Identifier: CC-BY-4.0
module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-!
# Finite Dirichlet polynomials with bounded partial sums

The coefficients, the partial sum bound and the polynomial may all change
with the order. The constants in the estimates below do not depend on them.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment.Prefix
open MeasureTheory Filter Topology
open scoped ComplexConjugate

structure Bound (a : ℕ → ℝ) (N : ℕ) (B : ℝ) : Prop where
  ge : 1 ≤ B
  coeff : ∀ k ∈ Finset.Icc 1 N, |a k| ≤ 1
  sums : ∀ m ≤ N, |∑ k ∈ Finset.Icc 1 m, a k| ≤ B

def line (σ t : ℝ) : ℂ := (σ : ℂ) + t * Complex.I

def term (a : ℕ → ℝ) (k : ℕ) (z : ℂ) := (a k : ℂ) * (k : ℂ)^(-z)

def poly (a : ℕ → ℝ) (n : ℕ) (z : ℂ) := ∑ k ∈ Finset.Icc 1 n, term a k z

variable {a : ℕ → ℝ} {N n k : ℕ} {B σ : ℝ}

theorem Bound.pos (h : Bound a N B) : 0 < B := zero_lt_one.trans_le h.ge

theorem Bound.restrict (h : Bound a N B) (hn : n ≤ N) : Bound a n B :=
  ⟨h.ge,fun k hk ↦ h.coeff k (Finset.Icc_subset_Icc le_rfl hn hk),
    fun m hm ↦ h.sums m (hm.trans hn)⟩

theorem Bound.increasing (h : Bound a N B) {w : ℕ → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hm : Monotone w) (hn : n ≤ N) :
    |∑ k ∈ Finset.Icc 1 n, a k * w k| ≤ 2*B*w n := by
  have hb := h.pos
  have aux (m : ℕ) (hM : m ≤ N) :
      |(∑ k ∈ Finset.Icc 1 m, a k * w k) - (∑ k ∈ Finset.Icc 1 m, a k) * w m| ≤ B*w m := by
    induction m with
    | zero => simpa using mul_nonneg hb.le (hw 0)
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega),Finset.sum_Icc_succ_top (by omega)]
      let A := ∑ k ∈ Finset.Icc 1 m, a k
      let S := ∑ k ∈ Finset.Icc 1 m, a k * w k
      change |S + a (m+1)*w (m+1) - (A+a (m+1))*w (m+1)| ≤ _
      rw [show S + a (m+1)*w (m+1) - (A+a (m+1))*w (m+1) =
        (S-A*w m) - A*(w (m+1)-w m) by ring]
      have hd := sub_nonneg.mpr (hm (Nat.le_succ m))
      refine (abs_sub _ _).trans ((add_le_add (ih (by omega)) ?_).trans_eq
        (show B*w m + B*(w (m+1)-w m) = B*w (m+1) by ring))
      rw [abs_mul,abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_right (h.sums m (by omega)) hd
  have he := aux n hn
  have ht := mul_le_mul_of_nonneg_right (h.sums n hn) (hw n)
  rw [← abs_of_nonneg (hw n),← abs_mul,abs_of_nonneg (hw n)] at ht
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,
    (abs_le.mp ht).1,(abs_le.mp ht).2]

theorem term_eq (a : ℕ → ℝ) (hk : 0 < k) (σ t : ℝ) :
    term a k (line σ t) = ((a k * (k:ℝ)^(-σ) : ℝ) : ℂ) *
      Complex.exp (-((Real.log k : ℝ) : ℂ) * t * Complex.I) := by
  have h : (0 : ℝ) < k := by exact_mod_cast hk
  unfold term line
  rw [← Complex.ofReal_natCast,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h.ne'),
    ← Complex.ofReal_log h.le,Complex.ofReal_mul,Real.rpow_def_of_pos h,Complex.ofReal_exp,
    Complex.ofReal_mul,Complex.ofReal_neg,mul_assoc,← Complex.exp_add]
  congr 2
  ring

@[simp] theorem line_re (σ t : ℝ) : (line σ t).re = σ := by simp [line]
@[simp] theorem line_im (σ t : ℝ) : (line σ t).im = t := by simp [line]

theorem term_norm (a : ℕ → ℝ) (hk : 0 < k) (z : ℂ) :
    ‖term a k z‖ = |a k| * (k : ℝ)^(-z.re) := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  rw [term,norm_mul,Complex.norm_real,Real.norm_eq_abs,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hp,Complex.neg_re]

theorem Bound.poly_le (h : Bound a N B) {z : ℂ} (hz : 0 ≤ z.re) : ‖poly a N z‖ ≤ N := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ Finset.Icc 1 N, (1:ℝ) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk' := (Finset.mem_Icc.mp hk).1
      rw [term_norm a hk']
      exact (mul_le_of_le_one_left (by positivity : 0 ≤ (k:ℝ)^(-z.re)) (h.coeff k hk)).trans
        (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk') (neg_nonpos.mpr hz))
    _ = _ := by simp

theorem poly_diff (a : ℕ → ℝ) (n : ℕ) : Differentiable ℂ (poly a n) := by
  unfold poly
  apply Differentiable.fun_sum
  intro k hk
  have h : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 from (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1))
  intro z
  exact (differentiableAt_const (a k : ℂ)).mul (differentiableAt_id.neg.const_cpow (Or.inl h))

theorem poly_cont (a : ℕ → ℝ) (n : ℕ) (σ : ℝ) :
    Continuous (fun t ↦ poly a n (line σ t)) :=
  (poly_diff a n).continuous.comp (by unfold line; fun_prop)

end FareyFourthMoment.Prefix
