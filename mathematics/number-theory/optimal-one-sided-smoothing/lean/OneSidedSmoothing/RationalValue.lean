module

public import OneSidedSmoothing.FiniteBounds

/-!
# A finite rational formula with no real parameters and an explicit convergence rate
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


open Finset

def logTrial (s k : ℕ) : ℚ := ∑ i ∈ range k, 1/((s:ℚ)+i)

theorem logTrial_bounds {s : ℕ} (hs : 0 < (s:ℝ)) (k : ℕ) :
    log (s+(k:ℝ)) - log s ≤ logTrial s k ∧
    (logTrial s k:ℝ) ≤ log (s+(k:ℝ)) - log s + 1/s - 1/(s+(k:ℝ)) := by
  induction k with
  | zero => simp [logTrial]
  | succ k ih =>
    let x := s+(k:ℝ)
    have hx : 0 < x := by unfold x; positivity
    have hu := log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
    have hl := log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
    rw [log_div (by positivity) hx.ne',show (x+1)/x-1 = 1/x by field_simp; ring] at hu
    rw [log_div hx.ne' (by positivity),show x/(x+1)-1 = -(1/(x+1)) by field_simp; ring] at hl
    have he : (logTrial s (k+1):ℝ) = logTrial s k + 1/x := by
      rw [logTrial,sum_range_succ,Rat.cast_add]
      simp only [Rat.cast_div,Rat.cast_one,Rat.cast_add,Rat.cast_natCast,logTrial,x]
    rw [he,Nat.cast_succ,← add_assoc,← show x = s+(k:ℝ) from rfl]
    change log x - log s ≤ _ ∧ _ ≤ log x - log s + 1/s - 1/x at ih
    constructor <;> linarith

def logGrid (a : ℕ) : ℚ := logTrial (36*a^2) (4*a*(36*a^2) - 36*a^2)

def units (a : ℕ) := 144*(6*a)^3*a^2

def depth (a : ℕ) := (144*a^3)^2

/-- A rational number specified purely by operations on integers, finite lists,
finite sets and rationals. The exhaustive formula is for effectivity. -/
def rationalValue (a : ℕ) : ℚ :=
  logGrid a - bestGain (6*a) a (units a) (depth a)

theorem logGrid_bounds {a : ℕ} (ha : 0 < a) :
    log 4 + log a ≤ logGrid a ∧ (logGrid a:ℝ) ≤ log 4 + log a + 1/(36*(a:ℝ)^2) := by
  let s := 36*a^2
  have hs : (0:ℝ) < s := by unfold s; positivity
  have hk : s ≤ 4*a*s := Nat.le_mul_of_pos_left s (by positivity)
  have he : (s:ℝ) + ↑(4*a*s-s) = 4*(a:ℝ)*s := by rw [Nat.cast_sub hk]; push_cast; ring
  have hh := logTrial_bounds hs (4*a*s-s)
  rw [he,log_mul (by positivity) hs.ne',log_mul (by positivity) (by positivity),
    add_sub_cancel_right] at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  rw [show 36*(a:ℝ)^2 = s by simp [s]]
  exact sub_le_self _ (by positivity)

theorem resolution_error {a : ℕ} (ha : 0 < a) :
    π * (↑(6*a:ℕ)^3/(units a:ℝ)) + (central (depth a):ℝ)*(4*a) ≤
      2/(36*(a:ℝ)^2) := by
  have hc : (central (depth a):ℝ)*(144*(a:ℝ)^3) ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,one_pow]
    refine le_trans ?_ (central_bound (depth a))
    have he : (depth a:ℝ) = (144*(a:ℝ)^3)^2 := by simp [depth]
    rw [he]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)
  have he : (central (depth a):ℝ)*(4*a) ≤ 1/(36*(a:ℝ)^2) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [hc])
  have hg : π * (↑(6*a:ℕ)^3/(units a:ℝ)) ≤ 1/(36*(a:ℝ)^2) := by
    unfold units
    push_cast
    field_simp
    linarith [pi_lt_four]
  linarith only [he,hg,show 2/(36*(a:ℝ)^2) = 1/(36*(a:ℝ)^2)+1/(36*(a:ℝ)^2) by ring]

/-- At scale a, every admissible law has mean-normalized cost at least
rationalValue a - 1/(12a²) and some law comes within the opposite tolerance. -/
theorem rationalValue_error {a : ℕ} (ha : 0 < a) :
    |(rationalValue a:ℝ) - seriesValue| ≤ 1/(12*(a:ℝ)^2) := by
  have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast (show 1 ≤ a from ha)
  have hk : (0:ℝ) < units a := by unfold units; positivity
  have hh := finite_bounds (N := 6*a) ha' (by simp) hk (depth a)
  have hl := logGrid_bounds ha
  have he := resolution_error ha
  rw [rationalValue,Rat.cast_sub,abs_le]
  have hc : 1/(36*(a:ℝ)^2)+2/(36*(a:ℝ)^2) = 1/(12*(a:ℝ)^2) := by ring
  constructor <;> linarith only [hh.1,hh.2,hl.1,hl.2,he,hc]

end Histogram

end MathPapers.OneSidedSmoothing
