module

public import OneSidedSmoothing.LogTail
public import OneSidedSmoothing.RationalOptimizer
public import OneSidedSmoothing.PrimeInfimum

/-!
# The constant term from finite bandwidth tests of rational histograms
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {p : ℝ → ℝ} {s : ℝ}

open Histogram (rationalTrial)

/-- The only inputs here are the prescribed finite histograms and an
integral over a finite interval. There is no unknown optimizer. -/
def shapeTerm (n : ℕ) := partialK (rationalTrial 1 (2*n)) (2^n)

def shapeDiff (n : ℕ) := shapeTerm (n+1) - shapeTerm n

def shapeConstant := shapeTerm 0 + ∑' n, shapeDiff n

def shapeError (n : ℕ) := 1000002 * ((n:ℝ)+1) * (1/2:ℝ)^n

theorem rational_distance (hp : Best p) (n : ℕ) :
    tailDistance (rationalTrial 1 (2*n)) (optimizer p 1) ≤ 1000000*(1/4:ℝ)^n := by
  have hh := Histogram.rationalTrial_estimate hp zero_lt_one (2*n)
  have hn : 0 ≤ tailSquare (rationalTrial 1 (2*n)) (optimizer p 1) := squareMass_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_one,div_one,show (1/4:ℝ)^(2*n) = ((1/4:ℝ)^n)^2 by rw [← pow_mul,Nat.mul_comm]] at hh
  rw [mul_pow]
  linarith only [hh,hn,sq_nonneg ((1/4:ℝ)^n)]

theorem shapeTerm_error (hp : Best p) (n : ℕ) :
    |shapeTerm n - K (optimizer p 1)| ≤ shapeError n := by
  have ht : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have h₁ := rational_distance hp n
  have he := (optimizer_test hp).truncate_K (Histogram.rationalTrial_spec zero_lt_one (2*n)).1
    (hp.1.optimizer_law zero_lt_one).1 ht
  have h₂ : (1+log ((2:ℝ)^n)) ≤ n + 1 := by
    rw [log_pow]
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
      (Nat.cast_nonneg (α := ℝ) n)]
  have h₃ := log_nonneg ht
  refine he.trans ((add_le_add (mul_le_mul
    (mul_le_mul_of_nonneg_left h₂ (by positivity)) h₁
      (show 0 ≤ tailDistance _ _ from integral_nonneg (fun _ ↦ abs_nonneg _)) (by positivity))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₂ (by positivity))
      (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_)
  rw [shapeError,show (1/4:ℝ) = (1/2)^2 by norm_num,← pow_mul,Nat.mul_comm 2 n,pow_mul,
    one_div, inv_pow]
  field_simp
  ring

theorem shapeError_summable : Summable shapeError := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1/2:ℝ)) (by norm_num)
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  change Summable (fun n ↦ shapeError n)
  simpa only [shapeError,mul_assoc,add_mul,one_mul,pow_one] using (h.add hg).mul_left 1000002

theorem shapeDiff_summable : Summable shapeDiff := by
  obtain ⟨p,hp⟩ := exists_best
  refine Summable.of_norm_bounded
    (((summable_nat_add_iff 1).2 shapeError_summable).add shapeError_summable) fun n ↦ ?_
  rw [Real.norm_eq_abs,shapeDiff,abs_le]
  have h₀ := abs_le.mp (shapeTerm_error hp n)
  have h₁ := abs_le.mp (shapeTerm_error hp (n+1))
  constructor <;> linarith only [h₀,h₁]

theorem shapeConstant_eq (hp : Best p) :
    shapeConstant = K (optimizer p 1) := by
  have ht : Tendsto shapeTerm atTop (𝓝 (K (optimizer p 1))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact squeeze_zero (fun n ↦ abs_nonneg _) (shapeTerm_error hp)
      shapeError_summable.tendsto_atTop_zero
  have hh : HasSum shapeDiff (K (optimizer p 1) - shapeTerm 0) := by
    rw [shapeDiff_summable.hasSum_iff_tendsto_nat]
    simp only [shapeDiff,Finset.sum_range_sub]
    exact ht.sub_const _
  rw [shapeConstant,hh.tsum_eq,add_sub_cancel]

def sharpMain (u : ℝ) :=
  (Z u)^2 + u + 2*seriesValue*Z u + 2*shapeConstant + spectralConstant

theorem sharpMain_eq (hp : Best p) : sharpMain = center p := by
  funext u
  rw [sharpMain,center,shapeConstant_eq hp]

end Prime

end MathPapers.OneSidedSmoothing
