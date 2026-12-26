module

public import OneSidedSmoothing.PrimalWitness

/-!
# One-sided polynomial approximation with a relative error at modulus one
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


/-- The central binomial coefficient divided by 4^n. -/
def central : ℕ → ℚ
  | 0 => 1
  | n+1 => central n * (2*n+1) / (2*n+2)

def mass (n : ℕ) := central n - central (n+1)

def rootPoly : ℕ → ℝ → ℝ
  | 0,_ => 1
  | n+1,x => rootPoly n x - (mass n:ℝ)*(1-x^2)^(n+1)

theorem central_succ (n : ℕ) :
    (central (n+1):ℝ) = (central n:ℝ)*(2*n+1)/(2*n+2) := by
  rw [central]
  push_cast
  rfl

theorem central_pos (n : ℕ) : 0 < (central n:ℝ) := by
  induction n with
  | zero => norm_num [central]
  | succ n ih => rw [central_succ]; positivity

theorem mass_eq (n : ℕ) : (mass n:ℝ) = (central n:ℝ)/(2*n+2) := by
  rw [mass,Rat.cast_sub,central_succ]
  field_simp
  ring

theorem central_bound (n : ℕ) : (central n:ℝ)^2 * (n+1) ≤ 1 := by
  induction n with
  | zero => norm_num [central]
  | succ n ih =>
    rw [central_succ,Nat.cast_succ]
    refine le_trans ?_ ih
    rw [div_pow,mul_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    calc
      _ = (central n:ℝ)^2 * ((2*(n:ℝ)+1)^2 * (n+1+1)) := by ring
      _ ≤ (central n:ℝ)^2 * (((n:ℝ)+1)*(2*n+2)^2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      _ = _ := by ring

theorem rootPoly_one (n : ℕ) : rootPoly n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rootPoly,ih]

theorem rootPoly_tangent (n : ℕ) (x : ℝ) :
    ∃ d : ℝ, HasDerivAt (rootPoly n) d x ∧
      rootPoly n x - x*d = central n*(1-x^2)^n := by
  induction n with
  | zero =>
    refine ⟨0,hasDerivAt_const _ _,?_⟩
    simp [rootPoly,central]
  | succ n ih =>
    obtain ⟨d,hd,he⟩ := ih
    have hg := ((hasDerivAt_id' x).pow 2).const_sub (1:ℝ)
    have hh := hd.sub ((hg.pow (n+1)).const_mul (mass n:ℝ))
    refine ⟨_,hh,?_⟩
    simp only [rootPoly,Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
      Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
    rw [mass_eq,central_succ,pow_succ]
    field_simp
    linear_combination (2*(n:ℝ)+2)*he

theorem rootPoly_ratio (n : ℕ) (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y ↦ (rootPoly n y - c)/y)
      ((c-central n*(1-x^2)^n)/x^2) x := by
  obtain ⟨d,hd,he⟩ := rootPoly_tangent n x
  convert (hd.sub_const c).div (hasDerivAt_id' x) hx using 1
  congr 1
  linarith

/-- A relative estimate makes the comparison integrable at frequency zero. -/
theorem rootPoly_bounds (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x ≤ rootPoly n x ∧ rootPoly n x - x ≤ central n * (1-x) := by
  have hc := central_pos n
  rcases hx.eq_or_lt with he|hp
  · subst x
    obtain ⟨d,_,hd⟩ := rootPoly_tangent n 0
    simp at hd
    rw [hd]
    simp [hc.le]
  have hi {y : ℝ} (hy : y ∈ Icc x 1) : 0 < y := hp.trans_le hy.1
  have hd (c : ℝ) (y : ℝ) (hy : y ∈ Icc x 1) := rootPoly_ratio n c (hi hy).ne'
  have hg (c : ℝ) : ContinuousOn (fun y ↦ (rootPoly n y - c)/y) (Icc x 1) :=
    fun y hy ↦ (hd c y hy).continuousAt.continuousWithinAt
  have ha := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x 1) (hg 0)
    (f' := fun y ↦ (0-central n*(1-y^2)^n)/y^2)
    (fun y hy ↦ (hd _ y (interior_subset hy)).hasDerivWithinAt) (by
      intro y hy
      have hy' := interior_subset hy
      have hn : 0 ≤ 1-y^2 := by nlinarith [hi hy',hy'.2]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by positivity)) (sq_nonneg _))
  have hb := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x 1) (hg (central n))
    (f' := fun y ↦ (central n-central n*(1-y^2)^n)/y^2)
    (fun y hy ↦ (hd _ y (interior_subset hy)).hasDerivWithinAt) (by
      intro y hy
      have hy' := interior_subset hy
      have hn : 0 ≤ 1-y^2 := by nlinarith [hi hy',hy'.2]
      exact div_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right hc.le
        (pow_le_one₀ hn (by linarith [sq_nonneg y])))) (sq_nonneg _))
  specialize ha (left_mem_Icc.mpr hx') (right_mem_Icc.mpr hx') hx'
  specialize hb (left_mem_Icc.mpr hx') (right_mem_Icc.mpr hx') hx'
  dsimp only at ha hb
  rw [rootPoly_one,div_one,le_div_iff₀ hp] at ha
  rw [rootPoly_one,div_one,div_le_iff₀ hp] at hb
  constructor <;> linarith

end Histogram

end MathPapers.OneSidedSmoothing
