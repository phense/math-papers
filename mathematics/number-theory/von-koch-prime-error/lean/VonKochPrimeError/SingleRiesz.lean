module

public import VonKochPrimeError.SingleWindow
public import VonKochPrimeError.PrimePrimitive
public import VonKochPrimeError.IntegratedTheta
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSums

/-!
# The derivative of the prime sum as a weighted first Riesz mean

The extra factor 1-1/p has a definite sign. It costs at most
x (log x + 7) in the reverse estimate. All identities include primes
at the endpoints, with zero contribution at the moving upper end.
-/

@[expose] public section
open Real Set Filter MeasureTheory Chebyshev
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

def riesz (x : ℝ) : ℝ :=
  ∑ p ∈ ⌊x⌋₊.primesLE, (1 - 1/(p:ℝ)) * log p * (x-p)

theorem rate_eq (t : ℝ) : accumulate rate t = 2/(exp t)^2 * riesz (exp t) := by
  rw [accumulate_eq (fun _ => rate_zero) (le_refl t),riesz,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hl,hr⟩ := Nat.mem_primesLE.mp hp
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hr.pos
  have he : (p:ℝ) ≤ exp t := (Nat.le_floor_iff (exp_pos t).le).mp hl
  have h : (p:ℝ)/exp t ≤ 1 := (div_le_one (exp_pos _)).mpr he
  rw [weight,rate,neg_sub,exp_sub,exp_log hp₀,max_eq_right (sub_nonneg.mpr h)]
  field_simp

/-- Comparison with the first integral of theta, including an explicit
estimate for the loss due to the factor 1-1/p. -/
theorem riesz_loss {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ (∫ t in (0:ℝ)..x, theta t) - riesz x ∧
    (∫ t in (0:ℝ)..x, theta t) - riesz x ≤ x * (log x + 7) := by
  have hx₀ : 0 ≤ x := by linarith
  have he : (∫ t in (0:ℝ)..x, theta t) - riesz x =
      ∑ p ∈ ⌊x⌋₊.primesLE, log p / p * (x-p) := by
    rw [theta_primitive hx₀,riesz,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [one_div,div_eq_mul_inv]
    ring
  rw [he]
  have hpn (p : ℕ) (hp : p ∈ ⌊x⌋₊.primesLE) : 0 ≤ x-p :=
    sub_nonneg.mpr ((Nat.le_floor_iff hx₀).mp (Nat.mem_primesLE.mp hp).1)
  constructor
  · exact Finset.sum_nonneg fun p hp =>
      mul_nonneg (div_nonneg (log_natCast_nonneg p) (by positivity)) (hpn p hp)
  have ht := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hx)).2
  rw [mul_comm x]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (by linarith :
    (∑ p ∈ ⌊x⌋₊.primesLE, log p / p) ≤ log x + 7) hx₀)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
    (div_nonneg (log_natCast_nonneg p) (by positivity))

private lemma bias_upper {t x : ℝ} (hx : 200000000 ≤ x) (ht : t ∈ Icc 0 x) :
    psi t - theta t ≤ (22/10) * √x := by
  rcases le_or_gt 750000 t with h|h
  · exact (ExplicitPrimeAbundancy.psi_sub_theta_le_two_point_two_sqrt h).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ht.2) (by norm_num))
  have hs : 14000 ≤ √x := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  rcases le_or_gt t 1 with hl|hl
  · rw [psi_eq_zero_of_le_one hl,theta_eq_zero_of_le_one hl,sub_self]
    positivity
  have hh (n : ℕ) (hn : 2 ≤ n) : psi (t ^ (n:ℝ)⁻¹) ≤ 7 * 900 := by
    have hu : t ^ (n:ℝ)⁻¹ ≤ √t := by
      rw [sqrt_eq_rpow,← one_div]
      gcongr
      · exact hl.le
      · exact_mod_cast hn
    have hs' : √t ≤ 900 := (sqrt_le_left (by norm_num)).mpr (by linarith)
    refine (psi_le_const_mul_self (by positivity : 0 ≤ t ^ (n:ℝ)⁻¹)).trans ?_
    exact mul_le_mul (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)])
      (hu.trans hs') (by positivity) (by norm_num)
  have he := psi_sub_theta_le_psi_add_psi_add_psi t
  have h₂ := hh 2 (by decide)
  have h₃ := hh 3 (by decide)
  have h₅ := hh 5 (by decide)
  norm_num only [Nat.cast_ofNat] at h₂ h₃ h₅
  linarith

lemma loss_small {x : ℝ} (hx : 200000000 ≤ x) : log x + 7 ≤ √x / 4 := by
  have hx₀ : 0 < x := by linarith
  have hs : 10000 ≤ √x := by rw [Real.le_sqrt (by norm_num) hx₀.le]; linarith
  have ht : √√x ≤ √x / 100 := by
    rw [sqrt_le_left (by positivity)]
    nlinarith
  have he : log x = 2 * log √x := by rw [log_sqrt hx₀.le]; ring
  have hh := log_le_rpow_div (sqrt_nonneg x) (by norm_num : (0:ℝ) < 1/2)
  rw [← sqrt_eq_rpow] at hh
  linarith

theorem integrated_bias {x : ℝ} (hx : 200000000 ≤ x) :
    13/80 * (x * √x) ≤ (∫ t in (0:ℝ)..x, psi t) - (∫ t in (0:ℝ)..x, theta t) ∧
    (∫ t in (0:ℝ)..x, psi t) - (∫ t in (0:ℝ)..x, theta t) ≤ 22/10 * (x * √x) := by
  have hx₀ : 0 ≤ x := by linarith
  constructor
  · have hs : 80 ≤ √x := by rw [Real.le_sqrt (by norm_num) hx₀]; linarith
    linarith [square_integral hx₀,mul_le_mul_of_nonneg_left hs hx₀]
  · have hi : IntervalIntegrable (fun t => psi t - theta t) volume 0 x :=
      psi_mono.intervalIntegrable.sub theta_mono.intervalIntegrable
    rw [← intervalIntegral.integral_sub psi_mono.intervalIntegrable theta_mono.intervalIntegrable]
    refine (intervalIntegral.integral_mono_on hx₀ hi intervalIntegrable_const
      (fun _ ht => bias_upper hx ht)).trans ?_
    rw [intervalIntegral.integral_const,smul_eq_mul]
    exact le_of_eq (by ring)

/-- Higher prime powers dominate both the oscillation of the integrated
von Mangoldt sum and the cost of the extra prime weight. -/
theorem riesz_gap (rh : RiemannHypothesis) {x : ℝ} (hx : 200000000 ≤ x) :
    x * √x / 10 ≤ x^2/2 - riesz x ∧ x^2/2 - riesz x ≤ 5/2 * (x * √x) := by
  obtain ⟨hl,hu⟩ := integrated_bias hx
  obtain ⟨h₁,h₂⟩ := abs_le.mp (primitive_control rh (by linarith : 100000000 ≤ x))
  obtain ⟨h₃,h₄⟩ := riesz_loss (by linarith : 2 ≤ x)
  have h₅ := mul_le_mul_of_nonneg_left (loss_small hx) (by linarith : 0 ≤ x)
  have h₆ := mul_nonneg (by linarith : 0 ≤ x) (sqrt_nonneg x)
  constructor <;> linarith

/-- The derivative approaches one from below at the inverse square
root scale. -/
theorem rate_gap (rh : RiemannHypothesis) {t : ℝ} (ht : 200000000 ≤ exp t) :
    1/5 * exp (-t/2) ≤ 1 - accumulate rate t ∧
    1 - accumulate rate t ≤ 5 * exp (-t/2) := by
  obtain ⟨hl,hu⟩ := riesz_gap rh ht
  have he : exp (-t/2) = √(exp t) / exp t := by
    rw [← exp_half,← exp_sub]
    congr 1
    ring
  rw [rate_eq,he]
  have hp := exp_pos t
  constructor
  · field_simp
    linarith
  · field_simp
    linarith

lemma riesz_zero {x : ℝ} (hx : x < 2) : riesz x = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hl,hr⟩ := Nat.mem_primesLE.mp hp
  have hh : 2 ≤ ⌊x⌋₊ := hr.two_le.trans hl
  have h : ⌊x⌋₊ < 2 := (Nat.floor_lt' (by norm_num : (2:ℕ) ≠ 0)).mpr (by norm_num; exact hx)
  omega

/-- Global lower bound for the deficit on x ≥ 1. -/
theorem riesz_saving (rh : RiemannHypothesis) {x : ℝ} (hx : 1 ≤ x) :
    x * √x / 10 ≤ x^2/2 - riesz x := by
  rcases le_or_gt 2 x with h|h
  · linarith [theta_gap rh h,(riesz_loss h).1]
  · rw [riesz_zero h]
    have hs : √x ≤ x := (sqrt_le_left (by linarith)).mpr (by nlinarith)
    nlinarith

theorem rate_saving (rh : RiemannHypothesis) {t : ℝ} (ht : 0 ≤ t) :
    1/5 * exp (-t/2) ≤ 1 - accumulate rate t := by
  have hl := riesz_saving rh (one_le_exp_iff.mpr ht)
  have he : exp (-t/2) = √(exp t) / exp t := by
    rw [← exp_half,← exp_sub]
    congr 1
    ring
  rw [rate_eq,he]
  have hp := exp_pos t
  field_simp
  linarith

theorem rate_strict (rh : RiemannHypothesis) (t : ℝ) : accumulate rate t < 1 := by
  rcases le_or_gt 0 t with ht|ht
  · linarith [rate_saving rh ht, exp_pos (-t/2)]
  · rw [rate_eq,riesz_zero ((exp_lt_one_iff.mpr ht).trans (by norm_num)),mul_zero]
    norm_num

end
end MathPapers.VonKochPrimeError.Single
