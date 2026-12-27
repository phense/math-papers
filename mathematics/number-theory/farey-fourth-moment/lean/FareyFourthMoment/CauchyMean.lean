-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.CauchyKernel
import Mathlib.Tactic

/-!
# Uniform Cauchy means for polynomials with small initial sums

Expose one new row of the Gram matrix at a time. Summing that row against
a monotone weight costs the size of the partial sums.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment.Prefix
open MeasureTheory ProbabilityTheory
open scoped NNReal ComplexConjugate

variable {a : ℕ → ℝ} {n N : ℕ} {σ B : ℝ} {R : ℝ≥0}

def row (a : ℕ → ℝ) (σ : ℝ) (n : ℕ) (t : ℝ) :=
  ∑ k ∈ Finset.Icc 1 n, (cross a σ k n t).re

theorem row_integrable (a : ℕ → ℝ) (σ : ℝ) (hn : 0 < n) (R : ℝ≥0) :
    Integrable (row a σ n) (cauchyMeasure 0 R) :=
  integrable_finsetSum _ fun _ hk ↦
    (cross_integrable a σ (Finset.mem_Icc.mp hk).1 hn R).re

theorem Bound.row_le (h : Bound a N B) (hn : n ∈ Finset.Icc 1 N)
    (hs : σ ≤ 1) (hr : 1 ≤ R) :
    (∫ t, row a σ n t ∂cauchyMeasure 0 R) ≤ 2*B*(n:ℝ)^(-(2*σ)) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
  have hn' : 0 < n := hl
  have hR : R ≠ 0 := (zero_lt_one.trans_le hr).ne'
  let r := (R:ℝ)-σ
  have hp : (0:ℝ) < n := by exact_mod_cast hn'
  have hr' : 0 ≤ r := sub_nonneg.mpr (hs.trans (by exact_mod_cast hr))
  have hm : Monotone (fun k : ℕ ↦ (k:ℝ)^r) := fun _ _ hab ↦
    Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hab) hr'
  have he := h.increasing (fun _ ↦ by positivity) hm hu
  have hs' : (∫ t, row a σ n t ∂cauchyMeasure 0 R) =
      a n * (n:ℝ)^(-(2*σ)) * (∑ k ∈ Finset.Icc 1 n, a k * (k:ℝ)^r) / (n:ℝ)^r := by
    unfold row
    rw [integral_finsetSum (Finset.Icc 1 n)
      (f := fun k t ↦ (cross a σ k n t).re) (μ := cauchyMeasure 0 R)
      (fun k hk ↦ (cross_integrable a σ (m := k) (Finset.mem_Icc.mp hk).1 hn' R).re),
      Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_congr rfl fun _ hk ↦
      cross_integral a σ (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 hR
  rw [hs',div_le_iff₀ (by positivity)]
  have hb := h.pos
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hp _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (h.coeff n hn) (by positivity))
    he (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem Bound.square_integrable (h : Bound a N B) (hσ : 0 ≤ σ) (R : ℝ≥0) :
    Integrable (fun t ↦ ‖poly a N (line σ t)‖^2) (cauchyMeasure 0 R) := by
  refine (integrable_const (μ := cauchyMeasure 0 R) ((N:ℝ)^2)).mono'
    ((poly_cont a N σ).norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.poly_le (by simpa using hσ)) _

private theorem next_square (a : ℕ → ℝ) (n : ℕ) (σ t : ℝ) :
    ‖poly a (n+1) (line σ t)‖^2 ≤
      ‖poly a n (line σ t)‖^2 + 2*row a σ (n+1) t := by
  have he : row a σ (n+1) t =
      (poly a (n+1) (line σ t) * conj (term a (n+1) (line σ t))).re := by
    rw [poly,Finset.sum_mul,Complex.re_sum]
    rfl
  have hh (z w : ℂ) : ‖z+w‖^2 ≤ ‖z‖^2 + 2*((z+w)*conj w).re := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    nlinarith only [sq_nonneg w.re,sq_nonneg w.im]
  rw [he,poly,Finset.sum_Icc_succ_top (by omega)]
  exact hh _ _

theorem Bound.cauchy_sum (h : Bound a N B) (hs : σ ∈ Set.Icc (0:ℝ) 1) (hr : 1 ≤ R) :
    (∫ t, ‖poly a N (line σ t)‖^2 ∂cauchyMeasure 0 R) ≤
      4*B * ∑ k ∈ Finset.Icc 1 N, (k:ℝ)^(-(2*σ)) := by
  induction N with
  | zero => simp [poly]
  | succ n ih =>
    have h' := h.restrict (Nat.le_succ n)
    have hu := h'.square_integrable hs.1 R
    have hv := (row_integrable a σ (Nat.succ_pos n) R).const_mul (2:ℝ)
    have hi := integral_mono (h.square_integrable hs.1 R) (hu.add hv)
      (fun t ↦ next_square a n σ t)
    rw [integral_add' hu hv,integral_const_mul] at hi
    have he := h.row_le (Finset.mem_Icc.mpr ⟨Nat.succ_pos n,le_rfl⟩) hs.2 hr
    rw [Finset.sum_Icc_succ_top (by omega)]
    linarith only [hi,he,ih h']

def constant (σ : ℝ) := ∑' k : ℕ, (k:ℝ)^(-(2*σ))

theorem constant_nonneg (σ : ℝ) : 0 ≤ constant σ :=
  tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _

/-- An upper bound uniform in the degree and in all Cauchy scales at least one. -/
theorem Bound.cauchy_mean (h : Bound a N B) (hs : 1/2 < σ) (hs' : σ ≤ 1) (hr : 1 ≤ R) :
    (∫ t, ‖poly a N (line σ t)‖^2 ∂cauchyMeasure 0 R) ≤ 4*B*constant σ := by
  have hb := h.pos
  have hsum : Summable (fun k : ℕ ↦ (k:ℝ)^(-(2*σ))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact (h.cauchy_sum ⟨by linarith,hs'⟩ hr).trans (mul_le_mul_of_nonneg_left
    (hsum.sum_le_tsum _ (fun _ _ ↦ by positivity)) (by positivity))

end FareyFourthMoment.Prefix
