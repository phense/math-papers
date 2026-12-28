-- SPDX-License-Identifier: CC-BY-4.0
module

public import PolynomialLiCriterion.Tail
import Mathlib.Tactic

/-!
# The maximal transformed points

An admissible family with a point outside the unit disk has an isolated
maximal radius. We remove exactly the full finite fibre of that radius.
-/

public section
noncomputable section
namespace PolynomialLi
open Finset Filter Topology
variable {ι : Type*} {w : ι → ℂ} {M : ℝ} {F : Finset ι}

/-- The radius and the entire set of indices attaining it. -/
structure Dominant (w : ι → ℂ) (M : ℝ) (F : Finset ι) : Prop where
  large : 1 < M
  greatest : IsGreatest (Set.range fun i ↦ ‖w i‖) M
  mem : ∀ i, i ∈ F ↔ ‖w i‖ = M

theorem Dominant.nonempty (h : Dominant w M F) : F.Nonempty := by
  obtain ⟨i,hi⟩ := h.greatest.1
  exact ⟨i,(h.mem i).2 hi⟩

theorem Dominant.pos (h : Dominant w M F) : 0 < M := zero_lt_one.trans h.large

theorem Dominant.unique {M' : ℝ} {F' : Finset ι} (h : Dominant w M F)
    (h' : Dominant w M' F') : M = M' ∧ F = F' := by
  have he := h.greatest.unique h'.greatest
  exact ⟨he, Finset.ext fun i ↦ by rw [h.mem, h'.mem, he]⟩

theorem Admissible.exists_dominant (hw : Admissible w) (hex : ∃ i, 1 < ‖w i‖) :
    ∃ M F, Dominant w M F := by
  classical
  obtain ⟨j,hj⟩ := hex
  have hf := hw.finite_above hj
  have hjS : j ∈ hf.toFinset := hf.mem_toFinset.mpr (le_refl ‖w j‖)
  obtain ⟨a,_,ha⟩ := hf.toFinset.exists_max_image (fun i ↦ ‖w i‖) ⟨j,hjS⟩
  have hja := ha j hjS
  have hbig := hj.trans_le hja
  have hmax : ∀ i, ‖w i‖ ≤ ‖w a‖ := by
    intro i
    rcases le_total ‖w j‖ ‖w i‖ with hi|hi
    · exact ha i (hf.mem_toFinset.mpr hi)
    · exact hi.trans hja
  refine ⟨‖w a‖,(hw.finite_above hbig).toFinset,hbig,
    ⟨⟨a,rfl⟩,Set.forall_mem_range.mpr hmax⟩,fun i ↦ ?_⟩
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ le_antisymm (hmax i) h, fun h ↦ h.ge⟩

theorem Dominant.gap (h : Dominant w M F) (hw : Admissible w) :
    ∃ r : ℝ, 1 < r ∧ r < M ∧ ∀ i ∉ F, ‖w i‖ ≤ r := by
  classical
  obtain ⟨b,hb,hbM⟩ := exists_between h.large
  have hf := hw.finite_above hb
  let S := hf.toFinset \ F
  have hin (i : ι) (hi : i ∉ F) (hbi : b ≤ ‖w i‖) : i ∈ S :=
    mem_sdiff.mpr ⟨hf.mem_toFinset.mpr hbi,hi⟩
  by_cases hs : S.Nonempty
  · obtain ⟨j,hj,hmax⟩ := S.exists_max_image (fun i ↦ ‖w i‖) hs
    have hjM : ‖w j‖ < M :=
      lt_of_le_of_ne (h.greatest.2 ⟨j,rfl⟩) (fun he ↦ (mem_sdiff.mp hj).2 ((h.mem j).2 he))
    refine ⟨max b ‖w j‖,lt_max_of_lt_left hb,max_lt hbM hjM,fun i hi ↦ ?_⟩
    rcases le_total b ‖w i‖ with hbi|hbi
    · exact (hmax i (hin i hi hbi)).trans (le_max_right _ _)
    · exact hbi.trans (le_max_left _ _)
  · exact ⟨b,hb,hbM,fun i hi ↦ le_of_not_ge fun hbi ↦ hs ⟨i,hin i hi hbi⟩⟩

/-- Sum of the real parts of the dominant unit powers. -/
@[expose] def signal (w : ι → ℂ) (M : ℝ) (F : Finset ι) (n : ℕ) : ℝ :=
  ∑ i ∈ F, ((w i / (M : ℂ)) ^ n).re

theorem Dominant.unit (h : Dominant w M F) (i : ι) (hi : i ∈ F) :
    ‖w i / (M : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.pos, (h.mem i).1 hi,
    div_self h.pos.ne']

theorem Dominant.abs_signal (h : Dominant w M F) (n : ℕ) :
    |signal w M F n| ≤ (F.card : ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ F, (1 : ℝ) := sum_le_sum fun i hi ↦
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_pow, h.unit i hi, one_pow])
    _ = _ := by simp

theorem Dominant.sum_eq (h : Dominant w M F) (n : ℕ) :
    ∑ i ∈ F, term (w i) n = (F.card : ℝ) - M^n * signal w M F n := by
  have hc : (F.card : ℝ) = ∑ _i ∈ F, (1 : ℝ) := by simp
  rw [signal, mul_sum, hc, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have hw : w i = (M : ℂ) * (w i / (M : ℂ)) :=
    (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.pos.ne')).symm
  unfold term
  conv_lhs => rw [hw]
  rw [mul_pow, ← Complex.ofReal_pow, Complex.sub_re, Complex.one_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- At every fixed radius separating F from the other terms, the entire error
is bounded by a constant times that radius to the nth power, also at n = 0. -/
theorem Dominant.remainder (h : Dominant w M F) (hw : Admissible w)
    {r : ℝ} (hr : 1 < r) (hoff : ∀ i ∉ F, ‖w i‖ ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |coeff w n + M^n * signal w M F n| ≤ C * r^n := by
  classical
  let T := {i // i ∉ F}
  let S := ∑' i : T, weight r (w i.val)
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ weight_nonneg hr _
  refine ⟨(F.card : ℝ) + S,by positivity,fun n ↦ ?_⟩
  have hs : Summable (fun i : T ↦ term (w i.val) n) :=
    (hw.summable n).subtype (fun i ↦ i ∉ F)
  have hg : Summable (fun i : T ↦ weight r (w i.val)) :=
    (hw.weight_sum r).subtype (fun i ↦ i ∉ F)
  have ht : |∑' i : T, term (w i.val) n| ≤ r^n * S := by
    rw [← Real.norm_eq_abs]
    have hn : Summable (fun i : T ↦ ‖term (w i.val) n‖) := by
      simpa only [Real.norm_eq_abs] using hs.abs
    refine (norm_tsum_le_tsum_norm hn).trans ?_
    have hpt (i : T) : ‖term (w i.val) n‖ ≤ r^n * weight r (w i.val) := by
      rw [Real.norm_eq_abs]
      exact term_bound hr (hoff _ i.property) n
    exact (hn.tsum_le_tsum hpt (hg.mul_left (r^n))).trans_eq tsum_mul_left
  rw [coeff, ← (hw.summable n).sum_add_tsum_subtype_compl F, h.sum_eq,
    sub_add_eq_add_sub, sub_add_cancel]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  have hF := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) F.card) (one_le_pow₀ (n := n) hr.le)
  linarith

/-- A uniformly exponentially small error after division by M^n. -/
theorem Dominant.normalized (h : Dominant w M F) (hw : Admissible w) :
    Tendsto (fun n : ℕ ↦ -coeff w n / M^n - signal w M F n) atTop (𝓝 0) := by
  obtain ⟨r,hr,hrM,hoff⟩ := h.gap hw
  obtain ⟨C,_,hb⟩ := h.remainder hw hr hoff
  have hm := h.pos
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (zero_lt_one.trans hr).le hm.le) ((div_lt_one hm).2 hrM)
  refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hp.const_mul C :
    Tendsto (fun n : ℕ ↦ C * (r/M)^n) atTop (𝓝 0))
  rw [Real.norm_eq_abs, show -coeff w n / M^n - signal w M F n =
    -((coeff w n + M^n * signal w M F n) / M^n) by field_simp; ring,
    abs_neg, abs_div, abs_of_pos (pow_pos hm n), div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hb n) (pow_pos hm n).le

end PolynomialLi
