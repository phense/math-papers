module

public import OneSidedSmoothing.Unfolding

/-!
# Comparison of spectral weights with the continuous logarithmic density
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

/-- The factor 2π is included in both the argument scale and weight. -/
def scaledOrdinate (y : ℝ) := ordinate y / (2*π)

def positiveZero (n : ℕ) := Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat n).1

def weight (y : ℝ) : ℝ := 2*π / ‖positiveZero (rank y)‖

/-- Only positivity of the first ordinate is needed. -/
def ratioBound := 1 + 2000 / Complex.zetaZeroPosOrd 0

variable {y : ℝ}

@[fun_prop] theorem measurable_scaledOrdinate : Measurable scaledOrdinate :=
  measurable_ordinate.div_const _

@[fun_prop] theorem measurable_weight : Measurable weight :=
  measurable_const.div ((measurable_of_countable positiveZero).comp measurable_rank).norm

theorem ratioBound_ge : 1 ≤ ratioBound := by
  have hh := Complex.zetaZeroPosOrd_pos 0
  unfold ratioBound
  exact le_add_of_nonneg_right (by positivity)

theorem ratioBound_pos : 0 < ratioBound := zero_lt_one.trans_le ratioBound_ge

theorem scaledOrdinate_pos (y : ℝ) : 0 < scaledOrdinate y :=
  div_pos (ordinate_pos y) (by positivity)

theorem scaledOrdinate_close (hy : 1 ≤ y) : |scaledOrdinate y - y| ≤ 400 := by
  rw [scaledOrdinate,div_sub' (by positivity : 2*π ≠ 0),abs_div,
    abs_of_pos (by positivity : 0 < 2*π),div_le_iff₀ (by positivity : 0 < 2*π)]
  linarith [ordinate_displacement hy,pi_gt_three]

theorem scaledOrdinate_lower (hy : 1 ≤ y) : y ≤ ratioBound * scaledOrdinate y := by
  have h := (abs_le.mp (ordinate_displacement hy)).1
  have ho : Complex.zetaZeroPosOrd 0 ≤ ordinate y :=
    Complex.zetaZeroPosOrd_mono (Nat.zero_le _)
  have hc : 2000 ≤ (2000 / Complex.zetaZeroPosOrd 0) * ordinate y := by
    have hh := Complex.zetaZeroPosOrd_pos 0
    exact (div_mul_cancel₀ _ hh.ne').symm.le.trans (mul_le_mul_of_nonneg_left ho (by positivity))
  rw [scaledOrdinate, ← mul_div_assoc,le_div_iff₀ (by positivity : 0 < 2*π),ratioBound]
  linarith

theorem positiveZero_norm (y : ℝ) :
    ordinate y ≤ ‖positiveZero (rank y)‖ ∧ ‖positiveZero (rank y)‖ ≤ ordinate y + 1 := by
  let z := positiveZero (rank y)
  have hz : z.im = ordinate y := rfl
  have hm := Complex.zetaZeroVal_mem_criticalStrip (Complex.upperHalfZetaZeroEquivNat
    (rank y)).1
  have hre : 0 < z.re ∧ z.re < 1 := ⟨hm.1, hm.2.1⟩
  have hh := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hre.1,hz,abs_of_pos (ordinate_pos _)] at hh
  exact ⟨hz ▸ Complex.im_le_norm z,by change ‖z‖ ≤ _; linarith [hre.2]⟩

theorem weight_pos (y : ℝ) : 0 < weight y := div_pos (by positivity)
  ((ordinate_pos y).trans_le (positiveZero_norm y).1)

theorem weight_upper (hy : 1 ≤ y) : weight y ≤ ratioBound / y := by
  have hh := scaledOrdinate_lower hy
  rw [scaledOrdinate,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < 2*π)] at hh
  have ho := (ordinate_pos y).trans_le (positiveZero_norm y).1
  rw [weight,div_le_div_iff₀ ho (zero_lt_one.trans_le hy),mul_comm (2*π)]
  exact hh.trans (mul_le_mul_of_nonneg_left (positiveZero_norm y).1 ratioBound_pos.le)

theorem weight_error (hy : 1 ≤ y) : |weight y - 1/y| ≤ 2001 * ratioBound / y^2 := by
  have hy' := zero_lt_one.trans_le hy
  have hr := ratioBound_pos
  have hn := (ordinate_pos y).trans_le (positiveZero_norm y).1
  have hd : |2*π*y - ‖positiveZero (rank y)‖| ≤ 2001 := by
    have hh := abs_le.mp (ordinate_displacement hy)
    rw [abs_le]
    constructor <;> linarith [hh.1,hh.2,(positiveZero_norm y).1,(positiveZero_norm y).2]
  have hw : y ≤ ratioBound * ‖positiveZero (rank y)‖ := by
    have hh := weight_upper hy
    rw [weight,div_le_div_iff₀ hn hy'] at hh
    nlinarith [pi_gt_three]
  rw [weight,div_sub_div _ _ hn.ne' hy'.ne', mul_one,abs_div,
    abs_of_pos (mul_pos hn hy'), div_le_div_iff₀ (mul_pos hn hy') (by positivity : 0 < y^2)]
  linarith [mul_le_mul_of_nonneg_right hd (sq_nonneg y),mul_le_mul_of_nonneg_right hw hy'.le]

end Prime

end MathPapers.OneSidedSmoothing
