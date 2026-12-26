module

public import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A bounded-displacement parametrization of all positive zeta ordinates
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

open Complex (zetaZeroPosOrd zetaZeroCount)

/-- Unfolding coordinate in units of 2π. Its derivative is log y. -/
def unfolding (y : ℝ) : ℝ := y * (log y - 1) + 1

/-- Each unit interval in the unfolded coordinate corresponds to exactly
one positive ordinate, with the original multiplicity. -/
def rank (y : ℝ) : ℕ := ⌊unfolding y⌋₊

def ordinate (y : ℝ) : ℝ := zetaZeroPosOrd (rank y)

variable {x y : ℝ}

theorem unfolding_deriv (hx : 0 < x) : HasDerivAt unfolding (log x) x := by
  have hh := ((hasDerivAt_id' x).mul ((hasDerivAt_log hx.ne').sub_const 1)).add_const 1
  unfold unfolding
  simp only [Pi.mul_apply,one_mul,mul_inv_cancel₀ hx.ne',sub_add_cancel] at hh
  exact hh

theorem unfolding_tangent (hx : 0 < x) (hy : 0 < y) :
    unfolding x + (y-x)*log x ≤ unfolding y := by
  have hh := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne',le_sub_iff_add_le,le_div_iff₀ hy] at hh
  unfold unfolding
  linarith

theorem unfolding_mono : MonotoneOn unfolding (Ici 1) := by
  intro x hx y _ hxy
  have hx' := zero_lt_one.trans_le (mem_Ici.mp hx)
  linarith [unfolding_tangent hx' (hx'.trans_le hxy),
    mul_nonneg (sub_nonneg.mpr hxy) (log_nonneg hx)]

theorem unfolding_nonneg (hx : 1 ≤ x) : 0 ≤ unfolding x := by
  simpa [unfolding] using unfolding_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

@[fun_prop] theorem measurable_rank : Measurable rank := by
  unfold rank unfolding
  exact Measurable.nat_floor (by fun_prop)

@[fun_prop] theorem measurable_ordinate : Measurable ordinate :=
  (measurable_of_countable zetaZeroPosOrd).comp measurable_rank

theorem ordinate_pos (y : ℝ) : 0 < ordinate y := Complex.zetaZeroPosOrd_pos _

theorem ord_lt_iff (n : ℕ) (t : ℝ) : zetaZeroPosOrd n < t ↔ n < zetaZeroCount t := by
  constructor
  · intro h
    simpa only [add_sub_cancel, Nat.lt_iff_add_one_le, add_sub_cancel_left,add_sub_cancel_right] using
      Complex.le_zetaZeroCount_zetaZeroPosOrd_add n (sub_pos.mpr h)
  · intro h
    exact lt_of_not_ge fun hn ↦ (not_le_of_gt h)
      ((Complex.zetaZeroCount_mono hn).trans (Complex.zetaZeroCount_zetaZeroPosOrd_le n))

theorem count_error (hx : 3 ≤ x) :
    |(zetaZeroCount (2*π*x) : ℝ) - unfolding x| ≤ 5*log x + 40 := by
  have h0 : 0 < x := by linarith
  have ht : 10 ≤ 2*π*x := by nlinarith [pi_gt_three]
  have hb := Complex.abs_zetaZeroCount_sub_main_le ht
  have he : Complex.riemannVonMangoldtMain (2*π*x) = unfolding x - 1/8 := by
    rw [Complex.riemannVonMangoldtMain_eq,show 2*π*x/(2*π*exp 1) = x/exp 1 by field_simp,
      log_div h0.ne' (exp_pos _).ne',log_exp,mul_div_cancel_left₀ x (by positivity : 2*π ≠ 0)]
    unfold unfolding
    ring
  have hl : log (2*π) ≤ 3 := by
    rw [log_le_iff_le_exp (by positivity)]
    have hi := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [Real.exp_one_gt_d9]) 3
    rw [show (3 : ℝ) = 3 * 1 by norm_num, show (3 : ℝ) = (↑(3 : ℕ) : ℝ) by norm_num,
      exp_nat_mul]
    linarith [pi_lt_four]
  rw [he,log_mul (by positivity) h0.ne',abs_le] at hb
  rw [abs_le]
  constructor <;> linarith [hb.1,hb.2]

theorem log_ge_one (hx : 3 ≤ x) : 1 ≤ log x := by
  simpa using log_le_log (exp_pos 1) (show exp 1 ≤ x by linarith [Real.exp_one_lt_d9])

theorem count_above (hy : 1 ≤ y) : unfolding y < zetaZeroCount (2*π*(y+200)) := by
  have hm := unfolding_mono (mem_Ici.mpr hy) (mem_Ici.mpr (by linarith : 1 ≤ y+100))
    (by linarith)
  have ht := unfolding_tangent (x := y+100) (y := y+200) (by linarith) (by linarith)
  have hl := log_ge_one (x := y+100) (by linarith)
  have he := log_le_log (by linarith : 0 < y+200) (show y+200 ≤ 2*(y+100) by linarith)
  rw [log_mul (by norm_num) (by linarith)] at he
  linarith [(abs_le.mp (count_error (x := y+200) (by linarith))).1,
    log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

theorem count_below (hy : 203 ≤ y) : (zetaZeroCount (2*π*(y-200)) : ℝ) ≤ unfolding y := by
  have ht := unfolding_tangent (x := y-200) (y := y) (by linarith) (by linarith)
  have hl := log_ge_one (x := y-200) (by linarith)
  linarith [(abs_le.mp (count_error (x := y-200) (by linarith))).2]

theorem ordinate_displacement (hy : 1 ≤ y) : |ordinate y - 2*π*y| ≤ 2000 := by
  have hu : ordinate y < 2*π*(y+200) := by
    apply (ord_lt_iff _ _).mpr
    exact_mod_cast lt_of_le_of_lt (Nat.floor_le (unfolding_nonneg hy)) (count_above hy)
  rw [abs_le]
  refine ⟨?_,by linarith [pi_lt_four]⟩
  rcases le_or_gt 203 y with h | h
  · have hl : 2*π*(y-200) ≤ ordinate y := by
      apply le_of_not_gt
      intro hh
      have hh' := (ord_lt_iff _ _).mp hh
      exact hh'.not_ge (Nat.le_floor (count_below h))
    linarith [pi_lt_four]
  · nlinarith [pi_lt_four,ordinate_pos y,pi_pos]

end Prime

end MathPapers.OneSidedSmoothing
