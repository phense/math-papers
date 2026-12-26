module

public import OneSidedSmoothing.Core
public import VonKochPrimeError.PrimePowers
public import VonKochPrimeError.PrimeTests

/-!
# Arithmetic consequences using the published proof of the prime test

The only external arithmetic inputs used below are rh_from_prime_sums,
Single.power_residual and signed_transfer. No registered RH pillar enters.
-/

@[expose] public section

open Filter Real Set Chebyshev
open scoped Topology
open MathPapers.OneSidedSmoothing MathPapers.OneSidedSmoothing.Prime
open MathPapers.VonKochPrimeError (rh_from_prime_sums signed_transfer)

namespace MathPapers.OneSidedSmoothing.FromPaper02

noncomputable section

variable {p : ℝ → ℝ} {ε s : ℝ}

/-- The square-root bias is removed. All residual prime powers then
cost o(1/log x) on the scale of the constant term. -/
theorem scaled_square_error (rh : RiemannHypothesis) (he : 0 < ε) :
    ∀ᶠ x in atTop, log x * (2*π/√x * |psi x - theta x - √x|) ≤ ε := by
  obtain ⟨B,hB,h⟩ := MathPapers.VonKochPrimeError.Single.power_residual rh
  have ht := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).tendsto_div_nhds_zero.const_mul (2*π*(B+1))
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop (1 : ℝ),ht.eventually (gt_mem_nhds he)] with x hx hh
  have hx' := zero_lt_one.trans_le hx
  have hb := (abs_le.mp (h x hx x ⟨hx'.le,le_rfl⟩))
  have hl := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (3:ℝ)/10 ≤ 1/3)
  have he' : |psi x-theta x-√x| ≤ (B+1)*x^((1:ℝ)/3) := by
    rw [sqrt_eq_rpow,abs_le]
    constructor <;> linarith [hb.1,hb.2,mul_le_mul_of_nonneg_left hl hB.le,
      rpow_nonneg hx'.le ((1:ℝ)/3)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he'
    (by positivity : 0 ≤ 2*π/√x)) (log_nonneg hx)).trans ?_
  refine le_trans (le_of_eq ?_) hh.le
  rw [sqrt_eq_rpow,show (1/2:ℝ) = 1/3+1/6 by norm_num,rpow_add hx']
  field_simp

def count (x c : ℝ) :=
  ((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x - c) * log x

theorem quantitative_count (rh : RiemannHypothesis) :
    ∀ᶠ x in atTop, ∀ c : ℝ, |c| ≤ 2 →
      2*π/√x * |count x c - (theta x - x)| ≤ 2*π*(25/4)/log x := by
  filter_upwards [eventually_ge_atTop (exp 80),eventually_gt_atTop (1 : ℝ)] with x hx hx'
  intro c hc
  have hl := log_pos hx'
  have hu := zero_lt_one.trans hx'
  have hb := signed_transfer rh hx hc
  have hd : |MathPapers.VonKochPrimeError.defect x - c| ≤ 25/4 * (√x / log x ^ 2) := by
    rw [abs_le]
    constructor <;> linarith [hb.1,hb.2,show 0 ≤ √x / log x ^ 2 by positivity]
  have hid : count x c - (theta x - x) =
      (MathPapers.VonKochPrimeError.defect x - c)*log x := by
    unfold count MathPapers.VonKochPrimeError.defect
    field_simp
    ring
  rw [hid,abs_mul,abs_of_pos hl]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hl.le)
    (by positivity : 0 ≤ 2*π/√x)).trans ?_
  exact le_of_eq (by field_simp)

theorem second_from_shape {b : ℝ} (hp : Best p) (h : ShapeUpper p b) (he : 0 < ε) :
    ∀ᶠ x in atTop,
      log x * (2*π/√x * |psi x-x| - secondMain (log x)) ≤ 4*b+ε ∧
      log x * (2*π/√x * |theta x-x+√x| - secondMain (log x)) ≤ 4*b+ε ∧
      ∀ c : ℝ, |c| ≤ 2 →
        log x * (2*π/√x * |count x c + √x| - secondMain (log x)) ≤ 4*b+2*π*(25/4)+ε := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    psi_second_upper rh_from_prime_sums hp h (half_pos he),
    scaled_square_error rh_from_prime_sums (half_pos he),quantitative_count rh_from_prime_sums]
    with x hx hψ hs hc
  have hl := log_pos hx
  have hx' := zero_lt_one.trans hx
  have hn : 0 ≤ log x * (2*π/√x) := by positivity
  have hθ : log x * (2*π/√x * |theta x-x+√x| - secondMain (log x)) ≤ 4*b+ε := by
    have hh : |theta x - x + √x| ≤ |psi x-x| + |psi x-theta x-√x| := by
      rw [show theta x - x + √x = (psi x-x)-(psi x-theta x-√x) by ring]
      exact abs_sub _ _
    linarith only [hψ,hs,mul_le_mul_of_nonneg_left hh hn]
  refine ⟨by linarith only [hψ,he],hθ,?_⟩
  intro c hb
  have hh : |count x c + √x| ≤ |count x c - (theta x-x)| + |theta x-x+√x| := by
    convert abs_add_le (count x c - (theta x-x)) (theta x-x+√x) using 2
    ring
  have hj := (le_div_iff₀' hl).mp (hc c hb)
  linarith only [hθ,hj,mul_le_mul_of_nonneg_left hh hn]

theorem exact_second_cost (hs : Side s) :
    Tendsto (fun u ↦ u*(primeInf s u-secondMain u)) atTop (𝓝 (-4*Response.coefficient)) :=
  Response.prime_correction rh_from_prime_sums hs

theorem exact_second_bounds (he : 0 < ε) :
    ∀ᶠ x in atTop,
      log x * (2*π/√x * |psi x-x| - secondMain (log x)) ≤ -4*Response.coefficient+ε ∧
      log x * (2*π/√x * |theta x-x+√x| - secondMain (log x)) ≤ -4*Response.coefficient+ε ∧
      ∀ c : ℝ, |c| ≤ 2 →
        log x * (2*π/√x * |count x c + √x| - secondMain (log x)) ≤
          -4*Response.coefficient+2*π*(25/4)+ε := by
  obtain ⟨p,hp⟩ := exists_best
  filter_upwards [second_from_shape hp ((Response.exact_gain hp) (ε/8) (by positivity)).2
    (half_pos he)] with x hx
  refine ⟨by linarith only [hx.1],by linarith only [hx.2.1],fun c hc ↦ ?_⟩
  linarith only [hx.2.2 c hc]

end

end MathPapers.OneSidedSmoothing.FromPaper02
