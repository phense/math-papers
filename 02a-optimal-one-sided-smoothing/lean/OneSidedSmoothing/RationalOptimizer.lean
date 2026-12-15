module

public import OneSidedSmoothing.RationalLaw

/-!
# The optimizer as a limit of prescribed rational histograms
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


variable {p : ℝ → ℝ} {ν : Measure ℝ} {x : ℝ}

theorem rationalTrial_spec (hx : 0 < x) (n : ℕ) :
    LawAt (rationalTrial x n) x ∧ FiniteCost (rationalTrial x n) ∧
    J (rationalTrial x n) ≤ seriesValue - log x + 1/6*(1/4:ℝ)^n := by
  have ha : 0 < (2:ℕ)^n := by positivity
  obtain ⟨hl,he⟩ := winner_spec ha
  obtain ⟨hu,hf,hj⟩ := shapeLaw_approx hx ha hl
  have hh := (abs_le.mp (dyadic_bound n)).2
  rw [dyadic,rationalValue,Rat.cast_sub] at hh
  have hg := (logGrid_bounds ha).1
  have ht : 1/(12*(↑((2:ℕ)^n):ℝ)^2) = 1/12*(1/4:ℝ)^n := by
    push_cast
    rw [← pow_mul,Nat.mul_comm n,pow_mul,(by norm_num : (2:ℝ)^2 = 4)]
    simp only [one_div,mul_inv,inv_pow]
  rw [he,ht] at hj
  refine ⟨hu,hf,?_⟩
  rw [rationalTrial]
  linarith only [hj,hh,hg]

theorem rationalTrial_estimate (h : Best p) (hx : 0 < x) (n : ℕ) :
    (tailDistance (rationalTrial x n) (optimizer p x) / x)^2 +
      tailSquare (rationalTrial x n) (optimizer p x) / x ≤
        (3200000000000/6)*(1/4:ℝ)^n := by
  obtain ⟨hl,hf,hj⟩ := rationalTrial_spec hx n
  have hh := h.stability hx hl hf
  rw [← h.series_eq] at hh
  linarith only [hj,hh]

theorem rationalTrial_limit (h : Best p) (hx : 0 < x) :
    Tendsto (fun n ↦ tailDistance (rationalTrial x n) (optimizer p x)) atTop (𝓝 0) := by
  have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).const_mul (3200000000000/6)
  rw [mul_zero] at hg
  have he (n : ℕ) : (tailDistance (rationalTrial x n) (optimizer p x) / x)^2 ≤
      (3200000000000/6)*(1/4:ℝ)^n :=
    (le_add_of_nonneg_right (div_nonneg (squareMass_nonneg _) hx.le)).trans
      (rationalTrial_estimate h hx n)
  have ht := squeeze_zero (fun n ↦ sq_nonneg _) he hg
  have ha (n : ℕ) : √((tailDistance (rationalTrial x n) (optimizer p x) / x)^2) * x =
      tailDistance (rationalTrial x n) (optimizer p x) := by
    have hn : 0 ≤ tailDistance (rationalTrial x n) (optimizer p x) :=
      integral_nonneg (fun _ ↦ abs_nonneg _)
    rw [sqrt_sq (div_nonneg hn hx.le),
      div_mul_cancel₀ _ hx.ne']
  simpa only [ha,sqrt_zero,zero_mul] using ht.sqrt.mul_const x

/-- At mean one the input consists of rational bin probabilities and widths.
Testing convergence in integrated survival distance characterizes the minimizer
even among singular competitors and laws of infinite cost. -/
theorem rational_characterization (hx : 0 < x) (hν : LawAt ν x) :
    extendedJ ν = minimum x ↔
      Tendsto (fun n ↦ tailDistance (rationalTrial x n) ν) atTop (𝓝 0) := by
  obtain ⟨p,hp⟩ := exists_best
  rw [hp.minimum_eq hx,(hp.solution hx hν).2]
  constructor
  · rintro rfl
    exact rationalTrial_limit hp hx
  · intro ht
    have hu := ht.add (rationalTrial_limit hp hx)
    rw [add_zero] at hu
    have hh := ge_of_tendsto hu (Eventually.of_forall fun n ↦
      tail_triangle hν (hp.1.optimizer_law hx).1 (rationalTrial_spec hx n).1)
    exact tail_separates hν (hp.1.optimizer_law hx).1
      (le_antisymm hh (integral_nonneg (fun _ ↦ abs_nonneg _)))

end Histogram

end MathPapers.OneSidedSmoothing
