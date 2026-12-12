module

public import EulerIdonealNumbers.Theta
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A second moment bound for the principal genus

We sum a quadratic minorant over opposite sign vectors. The linear terms cancel,
leaving the sum of the squares of the logarithmic coordinates.
-/

@[expose] public section

namespace MathPapers.EulerIdonealNumbers.Central

open Real Set

noncomputable section

private theorem tangent {v y : ℝ} (hv : 0 ≤ v) (hy : 0 ≤ y) :
    gain v + exp v / 2 * (y^2 - v^2) ≤ gain y := by
  let f (z : ℝ) := gain z - exp v / 2 * z^2
  have hd (z : ℝ) : HasDerivAt f (z * (exp z - exp v)) z := by
    have I := hasDerivAt_id' z
    convert ((((I.sub_const 1).mul (hasDerivAt_exp z)).const_add 1).sub
      ((I.pow 2).const_mul (exp v / 2))) using 1
    · rfl
    ring
  suffices f v ≤ f y by unfold f at this; linarith
  rcases le_total v y with h | h
  · have hm : MonotoneOn f (Ici v) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
        (fun z _ ↦ (hd z).continuousAt.continuousWithinAt)
        (fun z _ ↦ (hd z).hasDerivWithinAt)
      intro z hz
      have hz' : v ≤ z := interior_subset hz
      exact mul_nonneg (hv.trans hz') (sub_nonneg.mpr (exp_le_exp.mpr hz'))
    exact hm (mem_Ici.mpr le_rfl) h h
  · have hm : AntitoneOn f (Icc 0 v) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (fun z _ ↦ (hd z).continuousAt.continuousWithinAt)
        (fun z _ ↦ (hd z).hasDerivWithinAt)
      intro z hz
      have hz' : z ∈ Icc 0 v := interior_subset hz
      exact mul_nonpos_of_nonneg_of_nonpos hz'.1 (sub_nonpos.mpr (exp_le_exp.mpr hz'.2))
    exact hm ⟨hy,h⟩ ⟨hv,le_rfl⟩ h

private theorem shift_tangent {a r : ℝ} (ha : 0 ≤ a) :
    ∃ c : ℝ, ∀ x : ℝ, 0 ≤ x →
      gain (max (r-a) 0) + c * (x^2-r^2) ≤ gain (max (x-a) 0) := by
  rcases le_or_gt r a with h | h
  · refine ⟨0, fun x _ ↦ ?_⟩
    rw [max_eq_right (sub_nonpos.mpr h), zero_mul, add_zero]
    have ht := tangent (v := 0) le_rfl (le_max_right (x-a) 0)
    norm_num at ht
    nlinarith [sq_nonneg (max (x-a) 0)]
  have hr' := ha.trans_lt h
  refine ⟨exp (r-a) / 2 * ((r-a)/r), fun x hx ↦ ?_⟩
  rw [max_eq_left (sub_nonneg.mpr h.le), mul_assoc]
  refine le_trans ?_ (tangent (sub_nonneg.mpr h.le) (le_max_right (x-a) 0))
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ hr']
  rcases le_total a x with hax | hax
  · rw [max_eq_left (sub_nonneg.mpr hax)]
    nlinarith only [mul_nonneg ha (sq_nonneg (x-r))]
  · rw [max_eq_right (sub_nonpos.mpr hax)]
    have hsq : x^2 ≤ a*r := by
      rw [sq]
      exact (mul_self_le_mul_self hx hax).trans (mul_le_mul_of_nonneg_left h.le ha)
    nlinarith only [mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr h.le)]

/-- Variance of the sum of independent, equally likely signs. -/
def variance (xs : List ℝ) : ℝ := (xs.map (· ^ 2)).sum

private theorem paired (a r c : ℝ) (ha : 0 ≤ a)
    (ht : ∀ x : ℝ, 0 ≤ x → gain (max (r-a) 0) + c * (x^2-r^2) ≤ gain (max (x-a) 0))
    (xs : List ℝ) (u : ℝ) :
    2 ^ xs.length * (2 * (gain (max (r-a) 0) + c * (u^2 + variance xs - r^2)) - 2)
      ≤ signs term xs (u-a) + signs term xs (-u-a) := by
  induction xs generalizing u with
  | nil =>
    simp only [signs, variance, List.map_nil, List.sum_nil, List.length_nil, pow_zero,
      one_mul, add_zero]
    rcases le_total 0 u with hu | hu
    · have h := gain_le_term (-u-a)
      rw [max_eq_right (by linarith : -u-a ≤ 0), show gain 0 = 0 by norm_num [gain]] at h
      linarith only [ht u hu, gain_le_term (u-a), h]
    · have h := gain_le_term (u-a)
      rw [max_eq_right (by linarith : u-a ≤ 0), show gain 0 = 0 by norm_num [gain]] at h
      have hh := ht (-u) (by linarith)
      rw [neg_sq] at hh
      linarith only [hh, gain_le_term (-u-a), h]
  | cons x xs ih =>
    rw [List.length_cons, pow_succ, signs, signs,
      show variance (x::xs) = x^2 + variance xs by simp [variance],
      show u-a+x = u+x-a by ring, show u-a-x = u-x-a by ring,
      show -u-a+x = -(u-x)-a by ring, show -u-a-x = -(u+x)-a by ring]
    linarith only [ih (u+x), ih (u-x)]

theorem moment_le_theta (xs : List ℝ) {a : ℝ} (ha : 0 ≤ a) :
    2 ^ xs.length * (gain (max (√(variance xs) - a) 0) - 1) ≤ signs term xs (-a) := by
  have hs : 0 ≤ variance xs := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact sq_nonneg _
  obtain ⟨c,ht⟩ := shift_tangent (r := √(variance xs)) ha
  have h := paired _ _ c ha ht xs 0
  rw [sq_sqrt hs, zero_pow (by decide : 2 ≠ 0), zero_add, sub_self, mul_zero,
    add_zero, neg_zero, zero_sub] at h
  linarith only [h]

/-- At the center the signed sum is at most 2h - 2^r + Z. -/
theorem principal_genus_bound (xs : List ℝ) {a h Z : ℝ} (ha : 0 ≤ a)
    (hc : signs term xs (-a) ≤ 2*h - 2^xs.length + Z) :
    gain (max (√(variance xs) - a) 0) ≤ (2*h + Z) / 2^xs.length := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2^xs.length)]
  linarith only [moment_le_theta xs ha, hc]

end
end MathPapers.EulerIdonealNumbers.Central
