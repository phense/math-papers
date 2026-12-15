module

public import OneSidedSmoothing.Scale

/-!
# The correction from optimizing the mean displacement
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {x a b u : ℝ}

def drift (u : ℝ) := 2*(log u-seriesValue)
def tuned (u : ℝ) := 1 - drift u/u

def widthCost (u a : ℝ) :=
  u*(a-1) - 2*(Z u+seriesValue)*log a + (log a)^2 + (drift u)^2/(2*u)

def widthRemainder (u : ℝ) :=
  2*u*(drift u/u)^3 + 4*(drift u/u)^2

theorem tuned_eq (hu : 0 < u) : u*tuned u = 2*(Z u+seriesValue) := by
  unfold tuned drift Z
  field_simp
  ring

theorem entropy_estimate (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    |-x - (1-x)*log (1-x) + x^2/2| ≤ 2*x^3 ∧ (log (1-x))^2 ≤ 4*x^2 := by
  have hh : |x| < 1 := by rw [abs_of_nonneg hx]; linarith
  have hp : 0 < 1-x := by linarith
  have he := abs_log_sub_add_sum_range_le hh 2
  rw [abs_of_nonneg hx, le_div_iff₀ hp] at he
  constructor
  · norm_num [Finset.sum_range_succ] at he
    rw [← abs_of_pos hp,← abs_mul,abs_le,abs_of_pos hp] at he
    rw [abs_le]
    constructor <;> linarith only [he.1,he.2,pow_nonneg hx 3]
  · have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv,le_sub_iff_add_le,inv_eq_one_div,le_div_iff₀ hp] at hl
    have hu : -log (1-x) ≤ 2*x := by
      apply le_of_mul_le_mul_right _ hp
      nlinarith only [hl,mul_le_mul_of_nonneg_left hx' hx]
    have hh := log_nonpos hp.le (by linarith : 1-x ≤ 1)
    nlinarith [mul_self_le_mul_self (neg_nonneg.mpr hh) hu]

theorem entropy_compare (ha : 0 < a) (hb : 0 < b) :
    (√a-√b)^2 ≤ a-b-b*(log a-log b) := by
  have ht := tangent_sqrt (div_pos ha hb)
  rw [sqrt_div ha.le,log_div ha.ne' hb.ne',show √a / √b - 1 = (√a-√b)/√b by field_simp] at ht
  rw [div_pow,sq_sqrt hb.le,div_le_iff₀ hb] at ht
  field_simp at ht
  linarith only [ht]

theorem tuned_bounds (hu : 0 < u) (hx : drift u/u ∈ Icc (0:ℝ) (1/2)) :
    widthCost u (tuned u) ≤ widthRemainder u ∧
    ∀ a, 0 < a → u*(√a-√(tuned u))^2 - widthRemainder u ≤ widthCost u a := by
  have hb : 0 < tuned u := by unfold tuned; linarith only [hx.2]
  obtain ⟨hl,hh⟩ := entropy_estimate hx.1 hx.2
  have he :
      u*(-(drift u/u)-(1-drift u/u)*log (1-drift u/u)+(drift u/u)^2/2) =
      widthCost u (tuned u) - (log (tuned u))^2 := by
    rw [widthCost,← tuned_eq hu]
    unfold tuned
    field_simp
    ring
  have hlo := mul_le_mul_of_nonneg_left (abs_le.mp hl).1 hu.le
  have hhi := mul_le_mul_of_nonneg_left (abs_le.mp hl).2 hu.le
  rw [he] at hlo hhi
  change (log (tuned u))^2 ≤ _ at hh
  unfold widthRemainder
  constructor
  · linarith only [hh,hhi]
  intro a ha
  have hc := mul_le_mul_of_nonneg_left (entropy_compare ha hb) hu.le
  rw [widthCost,← tuned_eq hu] at hlo ⊢
  linarith only [hc,hlo,sq_nonneg (log a),sq_nonneg (drift u/u)]

end Prime

end MathPapers.OneSidedSmoothing
