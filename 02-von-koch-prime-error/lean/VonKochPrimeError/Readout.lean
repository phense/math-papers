module

public import VonKochPrimeError.MomentError

/-!
# Reconstructing the prime errors from one fixed window

The differences along x, qx, ..., q^n x telescope. Once q^n reaches
(log x)^4, the far endpoint costs at most √x/5. For a fixed integer
q ≥ 2 this uses O(log log x) triples of samples.
-/

@[expose] public section
open Real Set Filter Chebyshev
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

/-- Only evaluations of the same original prime window occur here. -/
def estimate (q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  -x * ∑ j ∈ Finset.range n, observed q (q^(j+1)*x)

/-- Exact equality at any depth, including zero. -/
theorem telescope {q : ℕ} (hq : 1 < q) (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    estimate q n x = x*bias x - x*bias ((q:ℝ)^n*x) := by
  have hq₀ : (1:ℝ) < q := by exact_mod_cast hq
  have hq' : (q:ℝ) ≠ 0 := by linarith
  have he (j : ℕ) :
      observed q ((q:ℝ)^(j+1)*x) = bias ((q:ℝ)^(j+1)*x) - bias ((q:ℝ)^j*x) := by
    have hu : 1 ≤ (q:ℝ)^(j+1)*x := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq₀.le) hx
    rw [observed_eq hq hu,difference,pow_succ',mul_assoc,mul_div_cancel_left₀ _ hq']
  rw [estimate,Finset.sum_congr rfl (fun j _ => he j),
    Finset.sum_range_sub (fun j => bias ((q:ℝ)^j*x)),pow_zero,one_mul]
  ring

private lemma remote_log {x Q : ℝ} (hx : exp 120 ≤ x) (hQ : log x ^ 4 ≤ Q) :
    log (Q*x)^2 ≤ 4 * √Q := by
  have hx₀ := (exp_pos _).trans_le hx
  have hl := (le_log_iff_exp_le hx₀).mpr hx
  have hp : 0 < log x := by linarith
  have hQ₀ : 0 < Q := (pow_pos hp _).trans_le hQ
  have hc : log x ≤ √√Q := by
    rw [Real.le_sqrt hp.le (sqrt_nonneg Q),Real.le_sqrt (sq_nonneg _) hQ₀.le]
    simpa only [← pow_mul] using hQ
  have hl' : log Q ≤ √√Q := by
    have h := log_le_rpow_div (sqrt_nonneg (√Q)) (by norm_num : (0:ℝ) < 1/2)
    rw [← sqrt_eq_rpow,log_sqrt (sqrt_nonneg Q),log_sqrt hQ₀.le] at h
    have he : √√√Q ≤ √√Q/8 := by
      rw [sqrt_le_left (by positivity)]
      nlinarith
    linarith
  have hQ₁ : 1 ≤ Q := by
    exact (one_le_pow₀ (show 1 ≤ log x by linarith) (n := 4)).trans hQ
  rw [log_mul hQ₀.ne' hx₀.ne']
  nlinarith [sq_sqrt (sqrt_nonneg Q),log_nonneg hQ₁]

/-- Every larger remote endpoint works as well. -/
theorem far_error (rh : RiemannHypothesis) {x Q : ℝ} (hx : exp 120 ≤ x)
    (hQ : log x ^ 4 ≤ Q) : |x * bias (Q*x)| ≤ √x/5 := by
  have hx₀ := (exp_pos _).trans_le hx
  have hl := (le_log_iff_exp_le hx₀).mpr hx
  have hQ₁ := (one_le_pow₀ (show 1 ≤ log x by linarith) (n := 4)).trans hQ
  have hQ₀ : 0 < Q := by linarith
  have hu := bias_bound rh (hx.trans (le_mul_of_one_le_left hx₀.le hQ₁))
  rw [abs_mul,abs_of_pos hx₀]
  refine (mul_le_mul_of_nonneg_left hu hx₀.le).trans ?_
  rw [Real.sqrt_mul hQ₀.le]
  have hs := remote_log hx hQ
  calc
    _ ≤ x * (1/20 * (4*√Q / (√Q * √x))) := by gcongr
    _ = _ := by
      have := sqrt_pos_of_pos hQ₀
      have := sqrt_pos_of_pos hx₀
      field_simp
      rw [sq_sqrt hx₀.le]
      ring

/-- A common estimator with absolute error at most 3√x, uniformly in
the period base, the number of terms and the permitted normalizations. -/
theorem reconstruct (rh : RiemannHypothesis) {q n : ℕ} (hq : 1 < q)
    {x c : ℝ} (hx : exp 120 ≤ x) (hc : |c| ≤ 2) (hn : log x^4 ≤ (q:ℝ)^n) :
    |psi x - x - estimate q n x| ≤ 3 * √x ∧
    |theta x - x - estimate q n x| ≤ 3 * √x ∧
    |((⌊x⌋₊.primeCounting:ℝ) - TauCeti.Real.logIntegral x - c)*log x - estimate q n x| ≤
      3 * √x := by
  have he := large_x hx
  rw [telescope hq n (by linarith : 1 ≤ x)]
  obtain ⟨hl,hu⟩ := abs_le.mp (far_error rh hx hn)
  have h := sqrt_nonneg x
  refine ⟨?_,?_,?_⟩
  · have hh := abs_le.mp (bias_psi rh he)
    rw [abs_le]
    constructor <;> linarith
  · have hh := abs_le.mp (bias_theta rh he)
    rw [abs_le]
    constructor <;> linarith
  · have hh := abs_le.mp (bias_count rh hx hc)
    rw [abs_le]
    constructor <;> linarith

/-- One explicit choice of the number of triples. -/
def depth (q x : ℝ) : ℕ := ⌈4 * log (log x) / log q⌉₊

theorem depth_spec {q x : ℝ} (hq : 1 < q) (hx : 1 ≤ log x) :
    log x ^ 4 ≤ q ^ depth q x ∧ q ^ depth q x ≤ q * log x ^ 4 := by
  have hq₀ : 0 < q := by linarith
  have hl := log_pos hq
  have hx' : 0 < log x := by linarith
  have hll := log_nonneg hx
  have hn := (div_le_iff₀ hl).mp (Nat.le_ceil (4*log (log x) / log q))
  have hu := Nat.ceil_lt_add_one (show 0 ≤ 4 * log (log x) / log q by positivity)
  unfold depth
  constructor
  · rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    exact hn
  · rw [← log_le_log_iff (by positivity) (by positivity),log_mul hq₀.ne' (by positivity),
      log_pow,log_pow]
    push_cast
    have he := mul_lt_mul_of_pos_right hu hl
    rw [add_mul,div_mul_cancel₀ _ hl.ne'] at he
    linarith

end
end MathPapers.VonKochPrimeError.Single
