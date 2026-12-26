module

public import VonKochPrimeError.SinglePowers

/-!
# A finite prime inequality and an equivalent integer inequality

The first expression contains no zero, limit or auxiliary window.
At integer arguments clearing the denominators gives a comparison of
two natural numbers. The factorial is a convenient common multiple.
-/

@[expose] public section
open Real Set Filter
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

/-- The window written on the original scale. For q = 2 its leading
term is log 2, independently of x. -/
def primeSum (q x : ℝ) : ℝ :=
  ∑ p ∈ ⌊x⌋₊.primesLE, weight p *
    ((1 - p/x)^2 - max 0 (1 - q*p/x)^2)

theorem sample_log {q x : ℝ} (hq : 1 < q) (hx : 0 < x) :
    sample (log q) (log x) = primeSum q x := by
  rw [finite_sample (log_pos hq),exp_log hx,primeSum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hl,hr⟩ := Nat.mem_primesLE.mp hp
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hr.pos
  have he : (p:ℝ) / x ≤ 1 := (div_le_one hx).mpr ((Nat.le_floor_iff hx.le).mp hl)
  have he' : exp (-(log x-log q-log p)) = q*p/x := by
    rw [show -(log x-log q-log p) = log q + log p - log x by ring,exp_sub,exp_add,
      exp_log (by linarith : 0 < q),exp_log hp₀,exp_log hx]
  rw [ramp,ramp,neg_sub,exp_sub,exp_log hp₀,exp_log hx,max_eq_right (sub_nonneg.mpr he),he']

theorem primeSum_lt (rh : RiemannHypothesis) {q x : ℝ} (hq : 1 < q) (hx : 0 < x) :
    primeSum q x < log q := by
  rw [← sample_log hq hx]
  exact strict rh (log_pos hq) _

/-- This lower bound for the deficit holds from the first full period. -/
theorem primeSum_saving (rh : RiemannHypothesis) {q x : ℝ} (hq : 1 < q) (hx : q ≤ x) :
    2/5 * (√q-1) ≤ √x * (log q - primeSum q x) := by
  have hq₀ : 0 < q := by linarith
  have hx₀ : 0 < x := by linarith
  rw [← sample_log hq hx₀]
  have hs := saving rh (log_pos hq).le (log_le_log hq₀ hx)
  have he : √x * (exp (-(log x-log q)/2) - exp (-log x/2)) = √q - 1 := by
    nth_rw 1 [← exp_log hx₀]
    rw [← exp_half,mul_sub,← exp_add,← exp_add,
      show log x/2 + -(log x-log q)/2 = log q/2 by ring,
      show log x/2 + -log x/2 = 0 by ring,exp_zero,exp_half,exp_log hq₀]
  linarith [mul_le_mul_of_nonneg_left hs (sqrt_nonneg x)]

theorem primeSum_iff_rh {q a : ℝ} (hq : 1 < q) (ha : 0 < a) :
    (∀ᶠ n : ℕ in atTop, primeSum q ((n:ℝ)^a) ≤ log q) ↔ RiemannHypothesis := by
  rw [← power_sign_iff_rh (log_pos hq) ha]
  apply eventually_congr
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [← sample_log hq (by positivity),log_rpow hp]

theorem primeSum_power_iff_quasi {q a β : ℝ} (hq : 1 < q) (ha : 0 < a)
    (hl : 1/2 ≤ β) (hr : β < 1) :
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      primeSum q ((n:ℝ)^a) ≤ log q + B * (n:ℝ)^(a*(β-1))) ↔
      QuasiRiemannHypothesis β := by
  rw [← power_iff_quasi (log_pos hq) ha hl hr]
  refine exists_congr fun B => and_congr_right fun _ => ?_
  apply eventually_congr
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [← sample_log hq (by positivity),log_rpow hp,rpow_def_of_pos hp,
    show log n*(a*(β-1)) = (β-1)*(a*log n) by ring]

/-- All subtractions in this definition are natural subtractions. -/
def exponent (q N p : ℕ) : ℕ :=
  (p-1) * (N.factorial / p)^2 * ((N-p)^2 - (N-q*p)^2)

def primeProduct (q N : ℕ) : ℕ := ∏ p ∈ N.primesLE, p ^ exponent q N p

def comparison (q N : ℕ) : ℕ := q ^ (N.factorial * N)^2

private lemma cast_cutoff {N : ℕ} (hn : 0 < N) (m : ℕ) :
    ((↑(N-m):ℝ) / N) = max 0 (1 - (m:ℝ) / N) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  rcases le_total m N with h|h
  · have hh : (m:ℝ)/N ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast h)
    rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr hh),sub_div,div_self hp.ne']
  · have hh : 1 ≤ (m:ℝ)/N := (one_le_div hp).mpr (by exact_mod_cast h)
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,max_eq_left (sub_nonpos.mpr hh)]

private lemma exponent_eq {q N p : ℕ} (hq : 1 < q) (hn : 0 < N) (hp : p ∈ N.primesLE) :
    (exponent q N p:ℝ) * log p = ((N.factorial:ℝ)*N)^2 *
      (weight p * ((1 - (p:ℝ)/N)^2 - max 0 (1 - (q:ℝ)*p/N)^2)) := by
  obtain ⟨hl,hr⟩ := Nat.mem_primesLE.mp hp
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hr.pos
  have hn₀ : (0:ℝ) < N := by exact_mod_cast hn
  have hle : (N-q*p)^2 ≤ (N-p)^2 := Nat.pow_le_pow_left (Nat.sub_le_sub_left
    (Nat.le_mul_of_pos_left p (by omega)) N) _
  have he : ((↑(N.factorial/p)):ℝ) = N.factorial/(p:ℝ) := by
    rw [eq_div_iff hp₀.ne']
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_factorial hr.pos hl)
  have hm := cast_cutoff hn (q*p)
  rw [Nat.cast_mul] at hm
  rw [exponent,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hr.one_lt.le,Nat.cast_pow,he,
    Nat.cast_sub hle,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub hl,weight,← hm]
  field_simp
  ring

lemma product_pos (q N : ℕ) : 0 < primeProduct q N :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.mem_primesLE.mp hp).2.pos _

theorem product_log {q N : ℕ} (hq : 1 < q) (hn : 0 < N) :
    log (primeProduct q N) = ((N.factorial:ℝ)*N)^2 * primeSum q N := by
  rw [primeProduct,Nat.cast_prod,log_prod,primeSum,Nat.floor_natCast,Finset.mul_sum]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.cast_pow,log_pow]
    exact exponent_eq hq hn hp
  · intro p hp
    exact Nat.cast_ne_zero.mpr (pow_pos (Nat.mem_primesLE.mp hp).2.pos _).ne'

theorem product_lt_iff {q N : ℕ} (hq : 1 < q) (hn : 0 < N) :
    primeProduct q N < comparison q N ↔ primeSum q N < log q := by
  have hc : 0 < comparison q N := pow_pos (by omega) _
  have he : (0:ℝ) < ((N.factorial:ℝ)*N)^2 := by
    have := N.factorial_pos
    positivity
  rw [← Nat.cast_lt (α := ℝ),← log_lt_log_iff (by exact_mod_cast product_pos q N)
    (by exact_mod_cast hc),product_log hq hn,comparison,Nat.cast_pow,log_pow,
    Nat.cast_pow,Nat.cast_mul,mul_lt_mul_iff_right₀ he]

theorem product_lt (rh : RiemannHypothesis) {q N : ℕ} (hq : 1 < q) (hn : 0 < N) :
    primeProduct q N < comparison q N :=
  (product_lt_iff hq hn).mpr (primeSum_lt rh (by exact_mod_cast hq) (by exact_mod_cast hn))

/-- The criterion involves only inequalities of integers with fixed
q and k. No tests between consecutive kth powers are needed. -/
theorem product_iff_rh {q k : ℕ} (hq : 1 < q) (hk : 0 < k) :
    (∀ n : ℕ, 0 < n → primeProduct q (n^k) < comparison q (n^k)) ↔ RiemannHypothesis := by
  refine ⟨fun h => (primeSum_iff_rh (by exact_mod_cast hq : (1:ℝ) < q)
    (by exact_mod_cast hk : (0:ℝ) < k)).mp ?_,fun rh _ hn => product_lt rh hq (pow_pos hn _)⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [rpow_natCast,← Nat.cast_pow]
  exact ((product_lt_iff hq (pow_pos hn _)).mp (h n hn)).le

end
end MathPapers.VonKochPrimeError.Single
