module

public import EulerIdonealNumbers.Central
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.LinearCombination

/-!
# Balancing a sum over signs

At a constant vector all the coordinate coefficients of a supporting
hyperplane agree. The recursion below computes this common coefficient
without choosing an enumeration of the sign vectors.
-/

@[expose] public section

namespace MathPapers.EulerIdonealNumbers.Central

open Set List

noncomputable section

private theorem support {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (t : ℝ) :
    ∃ d : ℝ, ∀ y, f t + d * y ≤ f (t + y) := by
  let L := (fun x ↦ (f t - f x) / (t - x)) '' Iio t
  let R := (fun x ↦ (f x - f t) / (x - t)) '' Ioi t
  have h : ∀ a ∈ L, ∀ b ∈ R, a ≤ b := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩
    exact hf.slope_mono_adjacent (mem_univ _) (mem_univ _) hx hz
  obtain ⟨d, hl, hr⟩ := exists_between_of_forall_le
    ((nonempty_Iio).image _) ((nonempty_Ioi).image _) h
  refine ⟨d, fun y ↦ ?_⟩
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hh := (div_le_iff₀ (by linarith : 0 < t - (t+y))).mp
      (hl (show (f t - f (t+y))/(t - (t+y)) ∈ L from ⟨t+y,by simp [hy],rfl⟩))
    linarith
  · simp
  · have hh := (le_div_iff₀ (by linarith : 0 < t+y-t)).mp
      (hr (show (f (t+y) - f t)/(t+y-t) ∈ R from ⟨t+y,by simp [hy],rfl⟩))
    linarith

private def coeff (g : ℝ → ℝ) (a : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, t => signs g (replicate n a) (t+a) - signs g (replicate n a) (t-a)

private theorem tangent_signs {f g : ℝ → ℝ} (hg : ∀ t y, f t + g t * y ≤ f (t+y))
    (xs : List ℝ) (a t y : ℝ) :
    signs f (replicate xs.length a) t + signs g (replicate xs.length a) t * y +
      coeff g a xs.length t * (xs.sum - xs.length * a) ≤ signs f xs (t+y) := by
  induction xs generalizing t y with
  | nil => simpa [signs,coeff] using hg t y
  | cons x xs ih =>
    have h : (coeff g a xs.length (t+a) + coeff g a xs.length (t-a)) *
        (xs.sum - xs.length * a) =
        coeff g a (xs.length+1) t * (xs.sum - xs.length * a) := by
      cases xs with
      | nil => simp
      | cons b bs =>
        simp only [length_cons, coeff, replicate_succ, signs, add_sub_cancel_right,
          sub_add_cancel]
        ring
    have hp := ih (t+a) (y+(x-a))
    have hm := ih (t-a) (y-(x-a))
    rw [show t+a+(y+(x-a)) = t+y+x by ring] at hp
    rw [show t-a+(y-(x-a)) = t+y-x by ring] at hm
    simp only [length_cons, sum_cons, Nat.cast_add, Nat.cast_one, replicate_succ, signs, coeff]
    rw [coeff] at h
    linarith only [hp, hm, h]

/-- At fixed sum the equal coordinates minimize every convex sign sum. -/
theorem signs_balance {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (xs : List ℝ) {a : ℝ}
    (ha : 0 ≤ a) (hs : xs.length * a ≤ xs.sum) (t : ℝ) :
    signs f (replicate xs.length a) t ≤ signs f xs t := by
  choose g hg using support hf
  have hm : Monotone g := by
    intro x y h
    rcases h.eq_or_lt with rfl | hl
    · exact le_rfl
    have hx := hg x (y-x)
    have hy := hg y (x-y)
    rw [add_sub_cancel] at hx hy
    apply (mul_le_mul_iff_left₀ (sub_pos.mpr hl)).mp
    linarith
  have hc : 0 ≤ coeff g a xs.length t := by
    cases xs with
    | nil => exact le_rfl
    | cons b bs => exact sub_nonneg.mpr (signs_mono hm _ (by linarith : t-a ≤ t+a))
  have hl := tangent_signs hg xs a t 0
  rw [mul_zero,add_zero,add_zero] at hl
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hc (sub_nonneg.mpr hs))) hl

end
end MathPapers.EulerIdonealNumbers.Central
