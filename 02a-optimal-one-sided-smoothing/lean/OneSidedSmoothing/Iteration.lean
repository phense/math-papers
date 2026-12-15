module

public import OneSidedSmoothing.Polarization
public import OneSidedSmoothing.Stability

/-!
# Geometric convergence starting from the uniform density
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

/-- A rational upper bound for the squared-distance contraction factor. -/
def rate : ℝ := 1-1/32000000000

theorem rate_pos : 0 < rate := by unfold rate; norm_num

theorem rate_lt : rate < 1 := by unfold rate; norm_num

variable {p s : ℝ → ℝ}

theorem Best.contraction (hp : Best p) (s : {f : ℝ → ℝ // Window f}) :
    squareMass ((project s).1-p) ≤ rate*squareMass (s.1-p) := by
  let q := project s
  have hh := s.2.projection hp.1 s.2.clip_exists.choose_spec (q := q.1) rfl
  rw [s.2.pairing_split q.2 hp.1] at hh
  have hw := hp.weighted_estimate s.2 (q.2.difference s.2)
  change squareMass (q.1-p) ≤ rate * _
  unfold rate
  linarith [hp.pairing_lower s.2]

theorem Window.uniform_distance (hp : Window p) :
    squareMass (flat-p) = squareMass p - 1 := by
  have he (x : ℝ) : (flat-p) x ^ 2 = flat x ^ 2 + p x ^ 2 - 2 * p x := by
    by_cases h : x ∈ Ioo (0 : ℝ) 1
    · rw [Pi.sub_apply, flat, indicator_of_mem h]; ring
    · simp [hp.off x h]
  have hi : Integrable (fun x ↦ flat x ^ 2 + p x ^ 2) :=
    flat_window.l2.integrable_sq.add hp.l2.integrable_sq
  unfold squareMass
  simp only [he]
  rw [integral_sub hi (hp.l1.const_mul _),
    integral_add flat_window.l2.integrable_sq hp.l2.integrable_sq, integral_const_mul,
    hp.mass, show (∫ x, flat x^2) = 1 from flat_sq]
  ring

theorem Best.iteration_bound (hp : Best p) (n : ℕ) :
    squareMass ((iterate n).1 - p) ≤ 3 * rate^n := by
  induction n with
  | zero =>
    change squareMass (flat-p) ≤ _
    rw [hp.1.uniform_distance,pow_zero]
    linarith [hp.norm_bound]
  | succ n ih =>
    rw [iterate_step, pow_succ]
    linarith [hp.contraction (iterate n), mul_le_mul_of_nonneg_left ih rate_pos.le]

theorem iterate_bound (n : ℕ) : squareMass (iterate n).1 ≤ 16 := by
  obtain ⟨p,hp⟩ := exists_best
  have h := (iterate n).2
  have hn := split_square h.toBoth (h.difference hp.1).toBoth hp.1.toBoth rfl
  linarith [pow_le_one₀ rate_pos.le rate_lt.le (n := n), hp.iteration_bound n, hp.norm_bound]

/-- Every iterate has a denominator bounded away from zero. -/
theorem Window.first_uniform (hs : Window s) (hm : squareMass s ≤ 16) :
    1/128 ≤ first s := by
  let b := (Ioo (0 : ℝ) (1/64)).indicator (fun _ ↦ (16 : ℝ))
  have hi : Integrable b := (integrableOn_const
    (by rw [Real.volume_Ioo]; finiteness)).integrable_indicator measurableSet_Ioo
  have he : (∫ x, b x) = 1/4 := by
    unfold b
    rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo, smul_eq_mul]
    norm_num
  have hj : Integrable (fun x ↦ s x ^ 2 / 64 + b x) := (hs.l2.integrable_sq.div_const _).add hi
  have hh := integral_mono hs.l1 (hj.add (hs.moment_integrable.const_mul 64)) (fun x ↦ by
    change s x ≤ s x^2 / 64 + b x + 64*(x*s x)
    rcases le_or_gt x 0 with hx | hx
    · rw [hs.off x (fun hr ↦ hx.not_gt hr.1)]
      have hb : 0 ≤ b x := indicator_nonneg (fun _ _ ↦ by norm_num) _
      linarith
    rcases lt_or_ge x (1/64) with h | h
    · rw [show b x = 16 from indicator_of_mem (show x ∈ Ioo (0 : ℝ) (1/64) from ⟨hx,h⟩) _]
      nlinarith [sq_nonneg (s x-32),mul_nonneg hx.le (hs.nn x)]
    · have hb : 0 ≤ b x := indicator_nonneg (fun _ _ ↦ by norm_num) _
      nlinarith [mul_le_mul_of_nonneg_right h (hs.nn x)])
  simp only [Pi.add_apply, integral_add hj (hs.moment_integrable.const_mul _),
    integral_add (hs.l2.integrable_sq.div_const _) hi, integral_div, integral_const_mul,
    he, hs.mass] at hh
  unfold squareMass at hm
  unfold first
  linarith

end MathPapers.OneSidedSmoothing
