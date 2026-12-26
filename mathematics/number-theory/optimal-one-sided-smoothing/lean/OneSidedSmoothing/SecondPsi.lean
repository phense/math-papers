module

public import OneSidedSmoothing.SecondInfimum
public import OneSidedSmoothing.PsiBound

/-!
# The width correction in the prime number theorem
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

open Chebyshev

variable {p : ℝ → ℝ} {b c ε : ℝ}

theorem scaled_remainder_limit :
    Tendsto (fun u ↦ u*remainder u) atTop (𝓝 0) := by
  have ht := ((power_exp_limit 1).const_mul (2*π*fixedError)).add (power_exp_limit 3)
  rw [mul_zero,add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun u ↦ ?_)
  dsimp only [remainder,rootX]
  rw [exp_neg]
  ring

theorem error_second (rh : RiemannHypothesis)
    (hp : Best p) (h : ShapeUpper p b) (hε : 0 < ε) :
    ∀ᶠ u in atTop, u*(|primeError u| - secondMain u) ≤ 4*b+ε := by
  filter_upwards [eventually_gt_atTop (0:ℝ),main_margin (4*b+ε/2),
    tendsto_exp_atTop.eventually (eventually_ge_atTop 5),
    scaled_remainder_limit.eventually (gt_mem_nhds (half_pos hε)),
    prime_second_upper rh hp h (half_pos hε)] with u hu hm hx he hb
  have hh (s : ℝ) (hs : Side s) : u*(s*primeError u - secondMain u) ≤ 4*b+ε := by
    obtain ⟨ν,hν,hf,hc,hv⟩ := hb hs
    have hl := hν.primeError_le hs hx hc rh hf ((hm.2 _ hv).trans hm.1)
    linarith only [hv,he,mul_le_mul_of_nonneg_left hl hu.le]
  rcases le_total 0 (primeError u) with h₀|h₀
  · rw [abs_of_nonneg h₀]; simpa only [one_mul] using hh 1 (Or.inl rfl)
  · rw [abs_of_nonpos h₀]; simpa only [neg_one_mul] using hh (-1) (Or.inr rfl)

theorem psi_second_upper (rh : RiemannHypothesis)
    (hp : Best p) (h : ShapeUpper p b) (hε : 0 < ε) :
    ∀ᶠ x in atTop, log x * ((2*π/√x) * |psi x - x| - secondMain (log x)) ≤ 4*b+ε := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    tendsto_log_atTop.eventually (error_second rh hp h hε)] with x hx hx'
  rw [primeError,exp_log hx,rootX,exp_half,exp_log hx,abs_mul,abs_of_pos (by positivity :
    0 < 2*π/√x)] at hx'
  exact hx'

theorem ShapeLimit.psi_bound (h : ShapeLimit p c) (hp : Best p)
    (rh : RiemannHypothesis) (hε : 0 < ε) :
    ∀ᶠ x in atTop, log x * ((2*π/√x) * |psi x - x| - secondMain (log x)) ≤ -4*c+ε := by
  filter_upwards [psi_second_upper rh hp (h _ (by positivity : 0 < ε/8)).2 (half_pos hε)]
    with x hx
  linarith only [hx]

end Prime

end MathPapers.OneSidedSmoothing
