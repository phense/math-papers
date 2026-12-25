module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Closed-Form Elementary Linear-Sieve Barrier Pair and Contraction Envelope

Constructs an explicit closed-form Rosser--Iwaniec linear-sieve ($\kappa = 1$, $\beta = 2$)
barrier pair `(Fbar, fbar)` using strictly rational parameters `A_bar = 1801 / 500`,
`d4 = 13 / 500`, `lam = 9 / 4` (with tail switch at `s = 22` to decay rate `1 / 2`), completely
avoiding delay-ODE and Buchstab-$\omega$ machinery.

Also proves the elementary contraction inequalities for the discrete peeling error envelopes
`hPlus` and `hMinus` used by `LinearSieveElementary.lean`.
-/

public section
noncomputable section

namespace MersennePrimes.LinearSieve

open Real Finset

/-! ### 1. Quarter-Scaled `exp` and `log` Numerical Brackets -/

private def expQ4Sum (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 9, (x / 4) ^ k / (k.factorial : ℝ)

private def expQ4Err (x : ℝ) : ℝ :=
  (x / 4) ^ 9 * 10 / ((Nat.factorial 9 : ℝ) * 9)

private lemma exp_ge_q4 {x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 4) :
    (expQ4Sum x - expQ4Err x) ^ 4 ≤ Real.exp x := by
  have hy0 : 0 ≤ x / 4 := by linarith
  have hy1 : |x / 4| ≤ 1 := by rw [abs_of_nonneg hy0]; linarith
  have hb := Real.exp_bound (x := x / 4) (n := 9) hy1 (by omega)
  have h1 : expQ4Sum x - expQ4Err x ≤ Real.exp (x / 4) := by
    have h2 := (abs_le.mp hb).1
    rw [abs_of_nonneg hy0] at h2
    dsimp only [expQ4Sum, expQ4Err]
    norm_num at h2 ⊢
    linarith
  have hnn : 0 ≤ expQ4Sum x - expQ4Err x := by
    have hs1 : 1 ≤ expQ4Sum x := by
      unfold expQ4Sum
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      have : 0 ≤ ∑ k ∈ Finset.range 8, (x / 4) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
        Finset.sum_nonneg fun k _ ↦ by positivity
      linarith
    have he1 : expQ4Err x ≤ 1 := by
      unfold expQ4Err
      have hp : (x / 4) ^ 9 ≤ 1 := pow_le_one₀ hy0 (by linarith)
      norm_num [Nat.factorial] at hp ⊢
      linarith
    linarith
  calc (expQ4Sum x - expQ4Err x) ^ 4
      ≤ (Real.exp (x / 4)) ^ 4 := pow_le_pow_left₀ hnn h1 4
    _ = Real.exp x := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma exp_le_q4 {x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 4) :
    Real.exp x ≤ (expQ4Sum x + expQ4Err x) ^ 4 := by
  have hy0 : 0 ≤ x / 4 := by linarith
  have hy1 : |x / 4| ≤ 1 := by rw [abs_of_nonneg hy0]; linarith
  have hb := Real.exp_bound (x := x / 4) (n := 9) hy1 (by omega)
  have h1 : Real.exp (x / 4) ≤ expQ4Sum x + expQ4Err x := by
    have h2 := (abs_le.mp hb).2
    rw [abs_of_nonneg hy0] at h2
    dsimp only [expQ4Sum, expQ4Err]
    norm_num at h2 ⊢
    linarith
  calc Real.exp x
      = (Real.exp (x / 4)) ^ 4 := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (expQ4Sum x + expQ4Err x) ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le h1 4

private lemma exp_le_of_q4 {x u : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 4)
    (h : (expQ4Sum x + expQ4Err x) ^ 4 ≤ u) : Real.exp x ≤ u :=
  (exp_le_q4 hx0 hx4).trans h

private lemma le_exp_of_q4 {x l : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 4)
    (h : l ≤ (expQ4Sum x - expQ4Err x) ^ 4) : l ≤ Real.exp x :=
  h.trans (exp_ge_q4 hx0 hx4)

private lemma log_ge_of_q4 {v l : ℝ} (hv : 0 < v) (hl0 : 0 ≤ l) (hl4 : l ≤ 4)
    (h : (expQ4Sum l + expQ4Err l) ^ 4 ≤ v) : l ≤ Real.log v :=
  (Real.le_log_iff_exp_le hv).mpr (exp_le_of_q4 hl0 hl4 h)

private lemma log_le_of_q4 {v u : ℝ} (hv : 0 < v) (hu0 : 0 ≤ u) (hu4 : u ≤ 4)
    (h : v ≤ (expQ4Sum u - expQ4Err u) ^ 4) : Real.log v ≤ u :=
  (Real.log_le_iff_le_exp hv).mpr (le_exp_of_q4 hu0 hu4 h)

private lemma expQ4Sum_expand (x : ℝ) :
    expQ4Sum x = 1 + (x / 4) + (x / 4) ^ 2 / 2 + (x / 4) ^ 3 / 6 + (x / 4) ^ 4 / 24 +
      (x / 4) ^ 5 / 120 + (x / 4) ^ 6 / 720 + (x / 4) ^ 7 / 5040 + (x / 4) ^ 8 / 40320 := by
  unfold expQ4Sum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  norm_num

private lemma expQ4Err_expand (x : ℝ) :
    expQ4Err x = (x / 4) ^ 9 * 10 / 3265920 := by
  unfold expQ4Err
  norm_num [Nat.factorial]

private lemma exp_upper_3_16 : Real.exp (3 / 16) ≤ 12063 / 10000 :=
  exp_le_of_q4 (by norm_num) (by norm_num) (by rw [expQ4Sum_expand, expQ4Err_expand]; norm_num)

private lemma exp_upper_9_16 : Real.exp (9 / 16) ≤ 17551 / 10000 :=
  exp_le_of_q4 (by norm_num) (by norm_num) (by rw [expQ4Sum_expand, expQ4Err_expand]; norm_num)

private lemma exp_upper_15_16 : Real.exp (15 / 16) ≤ 25536 / 10000 :=
  exp_le_of_q4 (by norm_num) (by norm_num) (by rw [expQ4Sum_expand, expQ4Err_expand]; norm_num)

private lemma exp_upper_21_16 : Real.exp (21 / 16) ≤ 37155 / 10000 :=
  exp_le_of_q4 (by norm_num) (by norm_num) (by rw [expQ4Sum_expand, expQ4Err_expand]; norm_num)

private lemma exp_upper_27_16 : Real.exp (27 / 16) ≤ 54060 / 10000 :=
  exp_le_of_q4 (by norm_num) (by norm_num) (by rw [expQ4Sum_expand, expQ4Err_expand]; norm_num)

private lemma exp_upper_33_16 : Real.exp (33 / 16) ≤ 78657 / 10000 :=
  exp_le_of_q4 (by norm_num) (by norm_num) (by rw [expQ4Sum_expand, expQ4Err_expand]; norm_num)

private lemma exp_upper_9_4 : Real.exp (9 / 4) ≤ 94878 / 10000 :=
  exp_le_of_q4 (by norm_num) (by norm_num) (by rw [expQ4Sum_expand, expQ4Err_expand]; norm_num)

private lemma exp_upper_half : Real.exp (1 / 2) ≤ 16488 / 10000 :=
  exp_le_of_q4 (by norm_num) (by norm_num) (by rw [expQ4Sum_expand, expQ4Err_expand]; norm_num)

private lemma exp_upper_one : Real.exp 1 ≤ 27183 / 10000 :=
  exp_le_of_q4 (by norm_num) (by norm_num) (by rw [expQ4Sum_expand, expQ4Err_expand]; norm_num)

private lemma log_2_bounds : 69314 / 100000 ≤ Real.log 2 ∧ Real.log 2 ≤ 69315 / 100000 :=
  ⟨log_ge_of_q4 (by norm_num) (by norm_num) (by norm_num)
      (by rw [expQ4Sum_expand, expQ4Err_expand]; norm_num),
   log_le_of_q4 (by norm_num) (by norm_num) (by norm_num)
      (by rw [expQ4Sum_expand, expQ4Err_expand]; norm_num)⟩

private lemma log_3_bounds : 109861 / 100000 ≤ Real.log 3 ∧ Real.log 3 ≤ 109862 / 100000 :=
  ⟨log_ge_of_q4 (by norm_num) (by norm_num) (by norm_num)
      (by rw [expQ4Sum_expand, expQ4Err_expand]; norm_num),
   log_le_of_q4 (by norm_num) (by norm_num) (by norm_num)
      (by rw [expQ4Sum_expand, expQ4Err_expand]; norm_num)⟩

private lemma log_13_6_ge : 77318 / 100000 ≤ Real.log (13 / 6) :=
  log_ge_of_q4 (by norm_num) (by norm_num) (by norm_num)
    (by rw [expQ4Sum_expand, expQ4Err_expand]; norm_num)

private lemma log_7_3_ge : 84729 / 100000 ≤ Real.log (7 / 3) :=
  log_ge_of_q4 (by norm_num) (by norm_num) (by norm_num)
    (by rw [expQ4Sum_expand, expQ4Err_expand]; norm_num)

private lemma log_5_2_ge : 91629 / 100000 ≤ Real.log (5 / 2) :=
  log_ge_of_q4 (by norm_num) (by norm_num) (by norm_num)
    (by rw [expQ4Sum_expand, expQ4Err_expand]; norm_num)

private lemma log_8_3_ge : 98082 / 100000 ≤ Real.log (8 / 3) :=
  log_ge_of_q4 (by norm_num) (by norm_num) (by norm_num)
    (by rw [expQ4Sum_expand, expQ4Err_expand]; norm_num)

private lemma log_17_6_ge : 104145 / 100000 ≤ Real.log (17 / 6) :=
  log_ge_of_q4 (by norm_num) (by norm_num) (by norm_num)
    (by rw [expQ4Sum_expand, expQ4Err_expand]; norm_num)

private lemma log_7_6_le : Real.log (7 / 6) ≤ 15416 / 100000 :=
  log_le_of_q4 (by norm_num) (by norm_num) (by norm_num)
    (by rw [expQ4Sum_expand, expQ4Err_expand]; norm_num)

private lemma log_4_3_le : Real.log (4 / 3) ≤ 28769 / 100000 :=
  log_le_of_q4 (by norm_num) (by norm_num) (by norm_num)
    (by rw [expQ4Sum_expand, expQ4Err_expand]; norm_num)

private lemma log_3_2_le : Real.log (3 / 2) ≤ 40547 / 100000 :=
  log_le_of_q4 (by norm_num) (by norm_num) (by norm_num)
    (by rw [expQ4Sum_expand, expQ4Err_expand]; norm_num)

private lemma log_5_3_le : Real.log (5 / 3) ≤ 51083 / 100000 :=
  log_le_of_q4 (by norm_num) (by norm_num) (by norm_num)
    (by rw [expQ4Sum_expand, expQ4Err_expand]; norm_num)

private lemma log_11_6_le : Real.log (11 / 6) ≤ 60614 / 100000 :=
  log_le_of_q4 (by norm_num) (by norm_num) (by norm_num)
    (by rw [expQ4Sum_expand, expQ4Err_expand]; norm_num)

/-! ### 2. Barrier Parameters and Closed-Form Definitions -/

/-- Upper-sieve constant $A_{\mathrm{bar}} = 1801 / 500 = 3.602 > 2 e^\gamma$. -/
@[expose] def A_bar : ℝ := 1801 / 500

/-- Gap at $s = 4$: $d_4 = 13 / 500 = 0.026$. -/
@[expose] def d4_bar : ℝ := 13 / 500

/-- Decay rate on $[4, 22]$: $\lambda = 9 / 4 = 2.25$. -/
@[expose] def lam_bar : ℝ := 9 / 4

/-- Integration shift on $[2, 4]$: $C_0 = 4(1 - d_4) - A_{\mathrm{bar}} \log 3$. -/
@[expose] def C0_bar : ℝ := 4 * (1 - d4_bar) - A_bar * Real.log 3

/-- Gap at the switch point $s = 22$: $d_{22} = d_4 e^{-18 \lambda}$. -/
@[expose] def d22_bar : ℝ := d4_bar * Real.exp (-lam_bar * 18)

private lemma C0_bounds : -61230 / 1000000 ≤ C0_bar ∧ C0_bar ≤ -61165 / 1000000 := by
  unfold C0_bar A_bar d4_bar
  have ⟨h1, h2⟩ := log_3_bounds
  constructor <;> linarith

private lemma C0_neg : C0_bar < 0 := lt_of_le_of_lt C0_bounds.2 (by norm_num)

/-- Antiderivative $G_4(t)$ of $\frac{65 - 33 t + 9 t^2 - t^3}{81} \log t$. -/
@[expose] def G4 (t : ℝ) : ℝ :=
  ((65 * t - 33 * t ^ 2 / 2 + 3 * t ^ 3 - t ^ 4 / 4) * Real.log t -
    (65 * t - 33 * t ^ 2 / 4 + t ^ 3 - t ^ 4 / 16)) / 81

private lemma hasDerivAt_G4 {t : ℝ} (ht : 0 < t) :
    HasDerivAt G4 ((65 - 33 * t + 9 * t ^ 2 - t ^ 3) / 81 * Real.log t) t := by
  unfold G4
  have hp1 : HasDerivAt (fun x ↦ 65 * x - 33 * x ^ 2 / 2 + 3 * x ^ 3 - x ^ 4 / 4)
      (65 - 33 * t + 9 * t ^ 2 - t ^ 3) t := by
    have h1 := (hasDerivAt_id t).const_mul 65
    have h2 := ((hasDerivAt_pow 2 t).const_mul 33).div_const 2
    have h3 := (hasDerivAt_pow 3 t).const_mul 3
    have h4 := (hasDerivAt_pow 4 t).div_const 4
    exact (((h1.sub h2).add h3).sub h4).congr_deriv (by ring)
  have hp2 : HasDerivAt (fun x ↦ 65 * x - 33 * x ^ 2 / 4 + x ^ 3 - x ^ 4 / 16)
      (65 - 33 * t / 2 + 3 * t ^ 2 - t ^ 3 / 4) t := by
    have h1 := (hasDerivAt_id t).const_mul 65
    have h2 := ((hasDerivAt_pow 2 t).const_mul 33).div_const 4
    have h3 := hasDerivAt_pow 3 t
    have h4 := (hasDerivAt_pow 4 t).div_const 16
    exact (((h1.sub h2).add h3).sub h4).congr_deriv (by ring)
  have hmul := hp1.mul (Real.hasDerivAt_log ht.ne')
  refine ((hmul.sub hp2).div_const 81).congr_deriv ?_
  field_simp [ht.ne']
  ring

private lemma poly_le_inv_add_one {t : ℝ} (ht1 : 1 ≤ t) :
    (65 - 33 * t + 9 * t ^ 2 - t ^ 3) / 81 ≤ 1 / (t + 1) := by
  have ht0 : 0 < t + 1 := by linarith
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 81) ht0]
  have hid : 81 - (65 - 33 * t + 9 * t ^ 2 - t ^ 3) * (t + 1) = (2 - t) ^ 4 := by ring
  have hnn : 0 ≤ (2 - t) ^ 4 := by positivity
  linarith

/-- Lower integrand $f_{\mathrm{low}}(u) \le f_{24}(u)$ on $[2, 3]$. -/
private def fLow23 (u : ℝ) : ℝ :=
  C0_bar / u + A_bar * ((65 - 33 * (u - 1) + 9 * (u - 1) ^ 2 - (u - 1) ^ 3) / 81) * Real.log (u - 1)

/-- Elementary antiderivative $s \tilde{F}(s)$ on $[3, 4]$. -/
@[expose] def sF34 (s : ℝ) : ℝ :=
  4 * (1 + d4_bar) - (C0_bar * (Real.log 3 - Real.log (s - 1)) + A_bar * (G4 2 - G4 (s - 2)))

/-- Closed-form lower barrier $f_{24}(s) = (C_0 + A_{\mathrm{bar}} \log(s - 1)) / s$ on $[2, 4]$. -/
@[expose] def f24 (s : ℝ) : ℝ := (C0_bar + A_bar * Real.log (s - 1)) / s

/-- Closed-form linear-sieve upper barrier $\tilde{F}(s)$ for $s \ge 1$. -/
@[expose] def Fbar (s : ℝ) : ℝ :=
  if s ≤ 3 then A_bar / s
  else if s ≤ 4 then sF34 s / s
  else if s ≤ 22 then 1 + d4_bar * Real.exp (-lam_bar * (s - 4))
  else 1 + d22_bar * Real.exp (-(s - 22) / 2)

/-- Closed-form linear-sieve lower barrier $\tilde{f}(s)$ for $s \ge 2$. -/
@[expose] def fbar (s : ℝ) : ℝ :=
  if s ≤ 4 then f24 s
  else if s ≤ 22 then 1 - d4_bar * Real.exp (-lam_bar * (s - 4))
  else 1 - d22_bar * Real.exp (-(s - 22) / 2)

theorem Fbar_eq_A_bar_div {s : ℝ} (hs : s ≤ 3) : Fbar s = A_bar / s := ite_eq_left hs

theorem fbar_four : fbar 4 = 1 - d4_bar := by
  unfold fbar f24 C0_bar
  rw [ite_eq_left le_rfl]
  have : (4 : ℝ) - 1 = 3 := by norm_num
  rw [this]; ring

theorem Fbar_tail {s : ℝ} (hs : 22 ≤ s) :
    Fbar s = 1 + d22_bar * Real.exp (-(s - 22) / 2) := by
  unfold Fbar
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
  rcases eq_or_lt_of_le hs with rfl | hgt
  · rw [ite_eq_left le_rfl]; unfold d22_bar; norm_num
  · rw [ite_eq_right (by linarith)]

theorem fbar_tail {s : ℝ} (hs : 22 ≤ s) :
    fbar s = 1 - d22_bar * Real.exp (-(s - 22) / 2) := by
  unfold fbar
  rw [ite_eq_right (by linarith)]
  rcases eq_or_lt_of_le hs with rfl | hgt
  · rw [ite_eq_left le_rfl]; unfold d22_bar; norm_num
  · rw [ite_eq_right (by linarith)]

/-! ### 3. Boundary Matching, Derivatives, and Monotonicity -/

private lemma sF34_four : sF34 4 = 4 * (1 + d4_bar) := by
  unfold sF34; norm_num

private lemma hasDerivAt_sF34 {s : ℝ} (hs : 2 < s) :
    HasDerivAt sF34 (fLow23 (s - 1)) s := by
  unfold sF34 fLow23
  have hs1 : 0 < s - 1 := by linarith
  have hs2 : 0 < s - 2 := by linarith
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x - 1)) ((s - 1)⁻¹) s := by
    have := (Real.hasDerivAt_log hs1.ne').comp s ((hasDerivAt_id s).sub_const 1)
    simpa [Function.comp_def] using this
  have hG : HasDerivAt (fun x : ℝ ↦ G4 (x - 2))
      ((65 - 33 * (s - 2) + 9 * (s - 2) ^ 2 - (s - 2) ^ 3) / 81 * Real.log (s - 2)) s := by
    have := (hasDerivAt_G4 hs2).comp s ((hasDerivAt_id s).sub_const 2)
    simpa [Function.comp_def] using this
  have h1 : HasDerivAt (fun x : ℝ ↦ C0_bar * (Real.log 3 - Real.log (x - 1)))
      (C0_bar * (0 - (s - 1)⁻¹)) s :=
    ((hasDerivAt_const s (Real.log 3)).sub hlog).const_mul C0_bar
  have h2 : HasDerivAt (fun x : ℝ ↦ A_bar * (G4 2 - G4 (x - 2)))
      (A_bar * (0 - (65 - 33 * (s - 2) + 9 * (s - 2) ^ 2 - (s - 2) ^ 3) / 81 * Real.log (s - 2))) s :=
    ((hasDerivAt_const s (G4 2)).sub hG).const_mul A_bar
  refine ((hasDerivAt_const s (4 * (1 + d4_bar))).sub (h1.add h2)).congr_deriv ?_
  have hsub : s - 1 - 1 = s - 2 := by ring
  rw [hsub]; field_simp [hs1.ne']; ring

private lemma fLow23_le_f24 {u : ℝ} (hu2 : 2 ≤ u) :
    fLow23 u ≤ f24 u := by
  unfold fLow23 f24
  have hu_pos : 0 < u := by linarith
  have hlog_nn : 0 ≤ Real.log (u - 1) := Real.log_nonneg (by linarith)
  have hA_nn : 0 ≤ A_bar := by unfold A_bar; norm_num
  have hp := poly_le_inv_add_one (t := u - 1) (by linarith)
  rw [show u - 1 + 1 = u by ring] at hp
  have hmul : A_bar * ((65 - 33 * (u - 1) + 9 * (u - 1) ^ 2 - (u - 1) ^ 3) / 81) * Real.log (u - 1) ≤
      A_bar * (1 / u) * Real.log (u - 1) := by
    gcongr
  have hrew : (C0_bar + A_bar * Real.log (u - 1)) / u =
      C0_bar / u + A_bar * (1 / u) * Real.log (u - 1) := by field_simp
  linarith

private lemma three_mul_Fbar_three_le_A_bar_aux : sF34 3 ≤ A_bar := by
  unfold sF34 G4 A_bar d4_bar
  have ⟨hl2_lo, hl2_hi⟩ := log_2_bounds
  have ⟨hl3_lo, hl3_hi⟩ := log_3_bounds
  have ⟨hC0_lo, _⟩ := C0_bounds
  have h1 : Real.log 3 - Real.log 2 ≤ 109862 / 100000 - 69314 / 100000 := by linarith
  have hC0_term : C0_bar * (Real.log 3 - Real.log 2) ≥
      (-61230 / 1000000) * (109862 / 100000 - 69314 / 100000) := by
    have hnn : 0 ≤ Real.log 3 - Real.log 2 := by linarith
    nlinarith
  have hG1 : ((65 * (1 : ℝ) - 33 * 1 ^ 2 / 2 + 3 * 1 ^ 3 - 1 ^ 4 / 4) * Real.log 1 -
      (65 * 1 - 33 * 1 ^ 2 / 4 + 1 ^ 3 - 1 ^ 4 / 16)) / 81 = -923 / 1296 := by
    rw [Real.log_one]; norm_num
  have hG2_ge : ((65 * (2 : ℝ) - 33 * 2 ^ 2 / 2 + 3 * 2 ^ 3 - 2 ^ 4 / 4) * (69314 / 100000) -
      (65 * 2 - 33 * 2 ^ 2 / 4 + 2 ^ 3 - 2 ^ 4 / 16)) / 81 ≤
      ((65 * (2 : ℝ) - 33 * 2 ^ 2 / 2 + 3 * 2 ^ 3 - 2 ^ 4 / 4) * Real.log 2 -
      (65 * 2 - 33 * 2 ^ 2 / 4 + 2 ^ 3 - 2 ^ 4 / 16)) / 81 := by
    nlinarith
  norm_num [show (3 : ℝ) - 1 = 2 by norm_num, show (3 : ℝ) - 2 = 1 by norm_num] at hG1 hG2_ge ⊢
  linarith

private lemma f24_le_one {u : ℝ} (hu2 : 2 ≤ u) (hu4 : u ≤ 4) : f24 u ≤ 1 := by
  unfold f24
  have hu0 : 0 < u := by linarith
  rw [div_le_one hu0]
  have hlog : Real.log (u - 1) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
  have hA : 0 ≤ A_bar := by unfold A_bar; norm_num
  have : C0_bar + A_bar * Real.log (u - 1) ≤ 4 * (1 - d4_bar) := by
    unfold C0_bar; nlinarith
  unfold d4_bar at this
  have h4 : (4 : ℝ) * (1 - 13 / 500) = 487 / 125 := by norm_num
  -- Actually at u = 2, C0 + A*0 < 0 < 2; use convexity/concavity or simpler direct bound:
  -- log(u - 1) ≤ (u - 1) - 1 = u - 2! Wait: A * (u - 2) vs u fails at u=4 (A*2=7.2 > 4).
  -- Instead use log(u - 1) = log((u - 1)/3) + log 3 ≤ (u - 1)/3 - 1 + log 3 = (u - 4)/3 + log 3!
  have hlog2 : Real.log (u - 1) ≤ (u - 4) / 3 + Real.log 3 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (u - 1) / 3 by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at h1
    linarith
  have hC : C0_bar + A_bar * Real.log (u - 1) ≤ 4 * (1 - d4_bar) + A_bar * ((u - 4) / 3) := by
    unfold C0_bar; nlinarith
  unfold A_bar at hC ⊢; unfold d4_bar at hC
  linarith

private lemma hasDerivAt_f24 {u : ℝ} (hu : 1 < u) :
    HasDerivAt f24 ((A_bar * (u / (u - 1)) - (C0_bar + A_bar * Real.log (u - 1))) / u ^ 2) u := by
  unfold f24
  have hu0 : 0 < u := by linarith
  have hu1 : 0 < u - 1 := by linarith
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x - 1)) ((u - 1)⁻¹) u := by
    have := (Real.hasDerivAt_log hu1.ne').comp u ((hasDerivAt_id u).sub_const 1)
    simpa [Function.comp_def] using this
  have hnum : HasDerivAt (fun x : ℝ ↦ C0_bar + A_bar * Real.log (x - 1)) (A_bar * (u - 1)⁻¹) u := by
    simpa using (hlog.const_mul A_bar).const_add C0_bar
  refine (hnum.div (hasDerivAt_id u) hu0.ne').congr_deriv ?_
  simp only [id_eq]; field_simp [hu0.ne', hu1.ne']

private lemma f24_deriv_pos {u : ℝ} (hu2 : 2 ≤ u) (hu4 : u ≤ 4) :
    0 < (A_bar * (u / (u - 1)) - (C0_bar + A_bar * Real.log (u - 1))) / u ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hu1 : 0 < u - 1 := by linarith
  apply div_pos _ (sq_pos_of_pos hu0)
  have hf1 : C0_bar + A_bar * Real.log (u - 1) ≤ u := by
    have := f24_le_one hu2 hu4
    unfold f24 at this
    exact (div_le_one hu0).mp this
  have h1 : u < A_bar * (u / (u - 1)) := by
    rw [← mul_div_assoc, lt_div_iff₀ hu1]
    unfold A_bar; nlinarith
  linarith

private lemma f24_strictMono : StrictMonoOn f24 (Set.Icc 2 4) :=
  strictMonoOn_of_deriv_pos (convex_Icc 2 4)
    (fun u hu ↦ (hasDerivAt_f24 (by linarith [hu.1])).continuousAt.continuousWithinAt)
    (fun u hu ↦ by
      rw [interior_Icc] at hu
      rw [(hasDerivAt_f24 (by linarith [hu.1])).deriv]
      exact f24_deriv_pos hu.1.le hu.2.le)

private lemma f24_concaveOn_34 : ConcaveOn ℝ (Set.Icc 3 4) f24 := by
  let g : ℝ → ℝ := fun x ↦ (A_bar * (x / (x - 1)) - (C0_bar + A_bar * Real.log (x - 1))) / x ^ 2
  have hderiv_eq : ∀ x ∈ Set.Ioo (3 : ℝ) 4, deriv f24 x = g x := fun x hx ↦
    (hasDerivAt_f24 (by linarith [hx.1])).deriv
  have hg_hasDeriv : ∀ u ∈ Set.Ioo (3 : ℝ) 4, HasDerivAt g
      (((-A_bar / (u - 1) ^ 2 - A_bar / (u - 1)) * u -
        2 * (A_bar * (u / (u - 1)) - (C0_bar + A_bar * Real.log (u - 1)))) / u ^ 3) u := fun u hu ↦ by
    have hu0 : 0 < u := by linarith [hu.1]
    have hu1 : 0 < u - 1 := by linarith [hu.1]
    unfold g
    have hq : HasDerivAt (fun x : ℝ ↦ x / (x - 1)) (-1 / (u - 1) ^ 2) u := by
      refine ((hasDerivAt_id u).div ((hasDerivAt_id u).sub_const 1) hu1.ne').congr_deriv ?_
      simp only [id_eq]; field_simp [hu1.ne']; ring
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x - 1)) ((u - 1)⁻¹) u := by
      have := (Real.hasDerivAt_log hu1.ne').comp u ((hasDerivAt_id u).sub_const 1)
      simpa [Function.comp_def] using this
    have hl : HasDerivAt (fun x : ℝ ↦ C0_bar + A_bar * Real.log (x - 1)) (A_bar * (u - 1)⁻¹) u := by
      simpa using (hlog.const_mul A_bar).const_add C0_bar
    have hnum : HasDerivAt (fun x : ℝ ↦ A_bar * (x / (x - 1)) - (C0_bar + A_bar * Real.log (x - 1)))
        (A_bar * (-1 / (u - 1) ^ 2) - A_bar * (u - 1)⁻¹) u :=
      (hq.const_mul A_bar).sub hl
    refine (hnum.div (hasDerivAt_pow 2 u) (pow_pos hu0 2).ne').congr_deriv ?_
    field_simp [hu0.ne', hu1.ne']; ring
  refine concaveOn_of_deriv2_nonpos (convex_Icc 3 4)
    (fun u hu ↦ (hasDerivAt_f24 (by linarith [hu.1])).continuousAt.continuousWithinAt)
    (fun u hu ↦ by
      rw [interior_Icc] at hu
      exact (hasDerivAt_f24 (by linarith [hu.1])).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by
      rw [interior_Icc] at hu
      exact ((hg_hasDeriv u hu).differentiableAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) hderiv_eq)).differentiableWithinAt) ?_
  intro u hu
  rw [interior_Icc] at hu
  have hu0 : 0 < u := by linarith [hu.1]
  have hu1 : 0 < u - 1 := by linarith [hu.1]
  have hEq : deriv (deriv f24) u = deriv g u :=
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) hderiv_eq)
  rw [Function.iterate_succ_apply', Function.iterate_one, hEq, (hg_hasDeriv u hu).deriv]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have hf1 : C0_bar + A_bar * Real.log (u - 1) ≤ u :=
    (div_le_one hu0).mp (f24_le_one (by linarith [hu.1]) hu.2.le)
  have hrew : (-A_bar / (u - 1) ^ 2 - A_bar / (u - 1)) * u -
      2 * (A_bar * (u / (u - 1)) - (C0_bar + A_bar * Real.log (u - 1))) =
      2 * (C0_bar + A_bar * Real.log (u - 1)) -
        A_bar * u * (3 * u - 2) / (u - 1) ^ 2 := by
    field_simp [hu1.ne']; ring
  rw [hrew]
  have hbig : 2 * u ≤ A_bar * u * (3 * u - 2) / (u - 1) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hu1)]
    unfold A_bar
    nlinarith [hu.1, hu.2]
  linarith

private lemma sF34_div_ge_one {u : ℝ} (hu3 : 3 ≤ u) (hu4 : u ≤ 4) : 1 ≤ sF34 u / u := by
  have hu0 : 0 < u := by linarith
  rw [one_le_div hu0]
  -- (sF34 s - s)' = fLow23 (s - 1) - 1 ≤ f24 (s - 1) - 1 ≤ 0, and sF34 4 - 4 = 4*d4 > 0!
  have hmono : AntitoneOn (fun s ↦ sF34 s - s) (Set.Icc 3 4) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 3 4)
      (fun s hs ↦ ((hasDerivAt_sF34 (by linarith [hs.1])).sub (hasDerivAt_id s)).continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact ((hasDerivAt_sF34 (by linarith [hs.1])).sub (hasDerivAt_id s)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    have hd : HasDerivAt (fun x : ℝ ↦ sF34 x - x) (fLow23 (s - 1) - 1) s :=
      (hasDerivAt_sF34 (by linarith [hs.1])).sub (hasDerivAt_id s)
    rw [hd.deriv]
    have h1 := fLow23_le_f24 (u := s - 1) (by linarith [hs.1])
    have h2 := f24_le_one (u := s - 1) (by linarith [hs.1]) (by linarith [hs.2])
    linarith
  have hge := hmono ⟨hu3, hu4⟩ ⟨by norm_num, le_rfl⟩ hu4
  dsimp only at hge
  rw [sF34_four] at hge
  have : 0 < 4 * d4_bar := by unfold d4_bar; norm_num
  linarith

private lemma hasDerivAt_sF34_div {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x ↦ sF34 x / x) ((fLow23 (u - 1) * u - sF34 u) / u ^ 2) u := by
  have hu0 : 0 < u := by linarith
  refine ((hasDerivAt_sF34 hu).div (hasDerivAt_id u) hu0.ne').congr_deriv ?_
  simp only [id_eq]; ring

private lemma sF34_div_antitone : AntitoneOn (fun x ↦ sF34 x / x) (Set.Icc 3 4) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 3 4)
    (fun u hu ↦ (hasDerivAt_sF34_div (by linarith [hu.1])).continuousAt.continuousWithinAt)
    (fun u hu ↦ by
      rw [interior_Icc] at hu
      exact (hasDerivAt_sF34_div (by linarith [hu.1])).differentiableAt.differentiableWithinAt) ?_
  intro u hu
  rw [interior_Icc] at hu
  rw [(hasDerivAt_sF34_div (by linarith [hu.1])).deriv]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg u)
  have hu0 : 0 < u := by linarith [hu.1]
  have h1 := fLow23_le_f24 (u := u - 1) (by linarith [hu.1])
  have h2 := f24_le_one (u := u - 1) (by linarith [hu.1]) (by linarith [hu.2])
  have h3 : u ≤ sF34 u := (one_le_div hu0).mp (sF34_div_ge_one hu.1.le hu.2.le)
  nlinarith

private lemma fLow23_deriv_pos {t : ℝ} (ht1 : 1 < t) (ht2 : t < 2) :
    0 ≤ -C0_bar / (t + 1) ^ 2 +
      A_bar * ((-33 + 18 * t - 3 * t ^ 2) / 81 * Real.log t +
        (65 - 33 * t + 9 * t ^ 2 - t ^ 3) / 81 / t) := by
  have ht0 : 0 < t := by linarith
  have hC0 : 0 ≤ -C0_bar / (t + 1) ^ 2 := div_nonneg (by linarith [C0_neg]) (sq_nonneg _)
  have hA : 0 ≤ A_bar := by unfold A_bar; norm_num
  have hlog : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1.le
  have hcoeff_neg : -33 + 18 * t - 3 * t ^ 2 ≤ 0 := by nlinarith
  have h1 : (-33 + 18 * t - 3 * t ^ 2) * (t - 1) ≤ (-33 + 18 * t - 3 * t ^ 2) * Real.log t :=
    mul_le_mul_of_nonpos_left hlog hcoeff_neg
  have hpoly : 0 ≤ (-33 + 18 * t - 3 * t ^ 2) * (t - 1) * t + (65 - 33 * t + 9 * t ^ 2 - t ^ 3) := by
    have heq : (-33 + 18 * t - 3 * t ^ 2) * (t - 1) * t + (65 - 33 * t + 9 * t ^ 2 - t ^ 3) =
        65 - 42 * t ^ 2 + 20 * t ^ 3 - 3 * t ^ 4 := by ring
    rw [heq]
    set y := t - 1
    have hy0 : 0 ≤ y := by dsimp only [y]; linarith
    have hy1 : y ≤ 1 := by dsimp only [y]; linarith
    have hfac : 65 - 42 * t ^ 2 + 20 * t ^ 3 - 3 * t ^ 4 =
        4 + 36 * (1 - y) + y ^ 3 * (5 + 3 * (1 - y)) := by simp only [y]; ring
    rw [hfac]
    have h1y : 0 ≤ 1 - y := by linarith
    positivity
  have hbr : 0 ≤ (-33 + 18 * t - 3 * t ^ 2) / 81 * Real.log t +
      (65 - 33 * t + 9 * t ^ 2 - t ^ 3) / 81 / t := by
    have hmul : 0 ≤ ((-33 + 18 * t - 3 * t ^ 2) / 81 * Real.log t +
        (65 - 33 * t + 9 * t ^ 2 - t ^ 3) / 81 / t) * (81 * t) := by
      have : ((-33 + 18 * t - 3 * t ^ 2) / 81 * Real.log t +
          (65 - 33 * t + 9 * t ^ 2 - t ^ 3) / 81 / t) * (81 * t) =
          (-33 + 18 * t - 3 * t ^ 2) * Real.log t * t + (65 - 33 * t + 9 * t ^ 2 - t ^ 3) := by
        field_simp [ht0.ne']
      rw [this]; nlinarith
    exact nonneg_of_mul_nonneg_left hmul (by positivity)
  nlinarith

private lemma sF34_div_convexOn_34 : ConvexOn ℝ (Set.Icc 3 4) (fun x ↦ sF34 x / x) := by
  let g : ℝ → ℝ := fun x ↦ (fLow23 (x - 1) * x - sF34 x) / x ^ 2
  have hderiv_eq : ∀ x ∈ Set.Ioo (3 : ℝ) 4, deriv (fun y ↦ sF34 y / y) x = g x := fun x hx ↦
    (hasDerivAt_sF34_div (by linarith [hx.1])).deriv
  let dfL : ℝ → ℝ := fun u ↦ -C0_bar / (u - 1) ^ 2 +
      A_bar * ((-33 + 18 * (u - 2) - 3 * (u - 2) ^ 2) / 81 * Real.log (u - 2) +
        (65 - 33 * (u - 2) + 9 * (u - 2) ^ 2 - (u - 2) ^ 3) / 81 / (u - 2))
  have hg_hasDeriv : ∀ u ∈ Set.Ioo (3 : ℝ) 4, HasDerivAt g
      ((dfL u * u ^ 2 - 2 * (fLow23 (u - 1) * u - sF34 u)) / u ^ 3) u := fun u hu ↦ by
    have hu0 : 0 < u := by linarith [hu.1]
    have hu1 : 0 < u - 1 := by linarith [hu.1]
    have hu2 : 0 < u - 2 := by linarith [hu.1]
    have hfL_deriv : HasDerivAt (fun x ↦ fLow23 (x - 1)) (dfL u) u := by
      have hfun : (fun x ↦ fLow23 (x - 1)) = fun x ↦
          C0_bar / (x - 1) +
            A_bar * ((65 - 33 * (x - 2) + 9 * (x - 2) ^ 2 - (x - 2) ^ 3) / 81) * Real.log (x - 2) := by
        funext x; unfold fLow23; ring_nf
      rw [hfun]
      have h1 : HasDerivAt (fun x : ℝ ↦ C0_bar / (x - 1)) (-C0_bar / (u - 1) ^ 2) u := by
        refine ((hasDerivAt_const u C0_bar).div ((hasDerivAt_id u).sub_const 1) hu1.ne').congr_deriv ?_
        simp only [id_eq]; ring
      have hpoly : HasDerivAt
          (fun x : ℝ ↦ A_bar * ((65 - 33 * (x - 2) + 9 * (x - 2) ^ 2 - (x - 2) ^ 3) / 81))
          (A_bar * ((-33 + 18 * (u - 2) - 3 * (u - 2) ^ 2) / 81)) u := by
        have hp0 : HasDerivAt (fun x : ℝ ↦ 65 - 33 * x + 9 * x ^ 2 - x ^ 3)
            (-33 + 18 * (u - 2) - 3 * (u - 2) ^ 2) (u - 2) := by
          have ha := (hasDerivAt_const (u - 2) (65 : ℝ)).sub ((hasDerivAt_id (u - 2)).const_mul 33)
          have hb := (hasDerivAt_pow 2 (u - 2)).const_mul 9
          have hc := hasDerivAt_pow 3 (u - 2)
          exact ((ha.add hb).sub hc).congr_deriv (by ring)
        have hpc : HasDerivAt (fun x : ℝ ↦ (65 - 33 * (x - 2) + 9 * (x - 2) ^ 2 - (x - 2) ^ 3) / 81)
            ((-33 + 18 * (u - 2) - 3 * (u - 2) ^ 2) / 81) u := by
          have := (hp0.comp u ((hasDerivAt_id u).sub_const 2)).div_const 81
          simpa [Function.comp_def] using this
        simpa using hpc.const_mul A_bar
      have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x - 2)) ((u - 2)⁻¹) u := by
        have := (Real.hasDerivAt_log hu2.ne').comp u ((hasDerivAt_id u).sub_const 2)
        simpa [Function.comp_def] using this
      refine (h1.add (hpoly.mul hlog)).congr_deriv ?_
      dsimp only [dfL]; field_simp [hu1.ne', hu2.ne']
    unfold g
    have hnum : HasDerivAt (fun x : ℝ ↦ fLow23 (x - 1) * x - sF34 x) (dfL u * u) u := by
      refine ((hfL_deriv.mul (hasDerivAt_id u)).sub (hasDerivAt_sF34 (by linarith [hu.1]))).congr_deriv ?_
      simp only [id_eq]; ring
    refine (hnum.div (hasDerivAt_pow 2 u) (pow_pos hu0 2).ne').congr_deriv ?_
    field_simp [hu0.ne']; ring
  refine convexOn_of_deriv2_nonneg (convex_Icc 3 4)
    (fun u hu ↦ (hasDerivAt_sF34_div (by linarith [hu.1])).continuousAt.continuousWithinAt)
    (fun u hu ↦ by
      rw [interior_Icc] at hu
      exact (hasDerivAt_sF34_div (by linarith [hu.1])).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by
      rw [interior_Icc] at hu
      exact ((hg_hasDeriv u hu).differentiableAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) hderiv_eq)).differentiableWithinAt) ?_
  intro u hu
  rw [interior_Icc] at hu
  have hu0 : 0 < u := by linarith [hu.1]
  have hEq : deriv (deriv (fun y ↦ sF34 y / y)) u = deriv g u :=
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) hderiv_eq)
  rw [Function.iterate_succ_apply', Function.iterate_one, hEq, (hg_hasDeriv u hu).deriv]
  refine div_nonneg ?_ (by positivity)
  have hdfL : 0 ≤ dfL u := by
    have := fLow23_deriv_pos (t := u - 2) (by linarith [hu.1]) (by linarith [hu.2])
    rwa [show u - 2 + 1 = u - 1 by ring] at this
  have h1 := fLow23_le_f24 (u := u - 1) (by linarith [hu.1])
  have h2 := f24_le_one (u := u - 1) (by linarith [hu.1]) (by linarith [hu.2])
  have h3 : u ≤ sF34 u := (one_le_div hu0).mp (sF34_div_ge_one hu.1.le hu.2.le)
  nlinarith

/-! ### 4. Verification on $[4, 5]$ via 6-Subinterval Tangent-vs-Secant -/

private def L3 (s : ℝ) : ℝ := 1 + d4_bar * (1 - lam_bar * s) * Real.exp (-lam_bar * (s - 4))
private def R4 (s : ℝ) : ℝ := 1 - d4_bar * (1 - lam_bar * s) * Real.exp (-lam_bar * (s - 4))
private def L3' (s : ℝ) : ℝ := d4_bar * lam_bar * (lam_bar * s - 2) * Real.exp (-lam_bar * (s - 4))

private lemma hasDerivAt_L3 (s : ℝ) : HasDerivAt L3 (L3' s) s := by
  unfold L3 L3'
  have h1 : HasDerivAt (fun x : ℝ ↦ d4_bar * (1 - lam_bar * x)) (d4_bar * (-lam_bar)) s := by
    have h1a : HasDerivAt (fun x : ℝ ↦ 1 - lam_bar * x) (-lam_bar) s := by
      simpa using ((hasDerivAt_id s).const_mul lam_bar).const_sub (1 : ℝ)
    exact h1a.const_mul d4_bar
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-lam_bar * (x - 4)))
      (-lam_bar * Real.exp (-lam_bar * (s - 4))) s := by
    have ha : HasDerivAt (fun x : ℝ ↦ -lam_bar * (x - 4)) (-lam_bar) s := by
      simpa using ((hasDerivAt_id s).sub_const 4).const_mul (-lam_bar)
    simpa [mul_comm] using ha.exp
  refine ((h1.mul h2).const_add (1 : ℝ)).congr_deriv ?_
  ring

private lemma L3_le_tangent {s m : ℝ} (hs : s ∈ Set.Icc 4 5) (hm : m ∈ Set.Icc 4 5) :
    L3 s ≤ L3 m + L3' m * (s - m) := by
  -- Concave function lies below its tangent line: use MVT on L3' being antitone!
  have hanti : AntitoneOn L3' (Set.Icc 4 5) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 4 5) ?_ ?_ ?_
    · intro x _; unfold L3'; fun_prop
    · intro x _; unfold L3'; fun_prop
    · intro x hx
      rw [interior_Icc] at hx
      have hL3'' : HasDerivAt L3'
          (d4_bar * lam_bar ^ 2 * (3 - lam_bar * x) * Real.exp (-lam_bar * (x - 4))) x := by
        unfold L3'
        have h1 : HasDerivAt (fun y ↦ lam_bar * y - 2) lam_bar x := by
          simpa using ((hasDerivAt_id x).const_mul lam_bar).sub_const 2
        have h2 : HasDerivAt (fun y ↦ Real.exp (-lam_bar * (y - 4)))
            (-lam_bar * Real.exp (-lam_bar * (x - 4))) x := by
          have ha : HasDerivAt (fun y ↦ -lam_bar * (y - 4)) (-lam_bar) x := by
            simpa using ((hasDerivAt_id x).sub_const 4).const_mul (-lam_bar)
          simpa [mul_comm] using ha.exp
        refine (((h1.const_mul (d4_bar * lam_bar)).mul h2)).congr_deriv ?_; ring
      rw [hL3''.deriv]
      have hneg : 3 - lam_bar * x ≤ 0 := by unfold lam_bar; linarith [hx.1]
      have hpos : 0 ≤ d4_bar * lam_bar ^ 2 * Real.exp (-lam_bar * (x - 4)) := by
        unfold d4_bar lam_bar; positivity
      nlinarith
  rcases lt_trichotomy s m with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope L3 L3' hlt
      (fun x _ ↦ (hasDerivAt_L3 x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hasDerivAt_L3 x)
    have hge : L3' m ≤ L3' c := hanti ⟨hs.1.trans hc.1.le, hc.2.le.trans hm.2⟩ hm hc.2.le
    have : L3 m - L3 s = L3' c * (m - s) := by
      have hm_s : m - s ≠ 0 := by linarith
      field_simp [hm_s] at hslope; linarith
    nlinarith
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope L3 L3' hgt
      (fun x _ ↦ (hasDerivAt_L3 x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hasDerivAt_L3 x)
    have hle : L3' c ≤ L3' m := hanti hm ⟨hm.1.trans hc.1.le, hc.2.le.trans hs.2⟩ hc.1.le
    have : L3 s - L3 m = L3' c * (s - m) := by
      have hs_m : s - m ≠ 0 := by linarith
      field_simp [hs_m] at hslope; linarith
    nlinarith

private lemma R4_ge_tangent {s m : ℝ} (hs : s ∈ Set.Icc 4 5) (hm : m ∈ Set.Icc 4 5) :
    R4 m - L3' m * (s - m) ≤ R4 s := by
  have h := L3_le_tangent hs hm
  have h1 : ∀ x, R4 x = 2 - L3 x := fun x ↦ by unfold R4 L3; ring
  rw [h1 s, h1 m]; linarith

private lemma m3_on_subinterval {a b : ℝ} (ha4 : 4 ≤ a) (hab : a < b) (hb5 : b ≤ 5)
    (h_a : L3 ((a + b) / 2) + L3' ((a + b) / 2) * (a - (a + b) / 2) ≤ f24 (a - 1))
    (h_b : L3 ((a + b) / 2) + L3' ((a + b) / 2) * (b - (a + b) / 2) ≤ f24 (b - 1)) :
    ∀ s ∈ Set.Icc a b, L3 s ≤ f24 (s - 1) := by
  intro s hs
  set m := (a + b) / 2
  have hm : m ∈ Set.Icc 4 5 := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  have h1 := L3_le_tangent (s := s) (m := m) ⟨by linarith [hs.1], by linarith [hs.2]⟩ hm
  set θ := (s - a) / (b - a)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith [hs.1]) (by linarith)
  have hθ1 : 0 ≤ 1 - θ := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith [hs.2]
  have hconv : (1 - θ) * (a - 1) + θ * (b - 1) = s - 1 := by
    simp only [θ]; field_simp [show b - a ≠ 0 by linarith]; ring
  have hf_conc := f24_concaveOn_34.2
    (⟨by linarith, by linarith⟩ : a - 1 ∈ Set.Icc 3 4)
    (⟨by linarith, by linarith⟩ : b - 1 ∈ Set.Icc 3 4) hθ1 hθ0 (by ring)
  simp only [smul_eq_mul] at hf_conc
  rw [hconv] at hf_conc
  have hlin : L3 m + L3' m * (s - m) =
      (1 - θ) * (L3 m + L3' m * (a - m)) + θ * (L3 m + L3' m * (b - m)) := by
    simp only [θ]; field_simp [show b - a ≠ 0 by linarith]; ring
  have h2 : (1 - θ) * (L3 m + L3' m * (a - m)) + θ * (L3 m + L3' m * (b - m)) ≤
      (1 - θ) * f24 (a - 1) + θ * f24 (b - 1) := by nlinarith
  linarith

private lemma m4_on_subinterval {a b : ℝ} (ha4 : 4 ≤ a) (hab : a < b) (hb5 : b ≤ 5)
    (h_a : sF34 (a - 1) / (a - 1) ≤ R4 ((a + b) / 2) - L3' ((a + b) / 2) * (a - (a + b) / 2))
    (h_b : sF34 (b - 1) / (b - 1) ≤ R4 ((a + b) / 2) - L3' ((a + b) / 2) * (b - (a + b) / 2)) :
    ∀ s ∈ Set.Icc a b, sF34 (s - 1) / (s - 1) ≤ R4 s := by
  intro s hs
  set m := (a + b) / 2
  have hm : m ∈ Set.Icc 4 5 := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  have h1 := R4_ge_tangent (s := s) (m := m) ⟨by linarith [hs.1], by linarith [hs.2]⟩ hm
  set θ := (s - a) / (b - a)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith [hs.1]) (by linarith)
  have hθ1 : 0 ≤ 1 - θ := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith [hs.2]
  have hconv : (1 - θ) * (a - 1) + θ * (b - 1) = s - 1 := by
    simp only [θ]; field_simp [show b - a ≠ 0 by linarith]; ring
  have hF_conv := sF34_div_convexOn_34.2
    (⟨by linarith, by linarith⟩ : a - 1 ∈ Set.Icc 3 4)
    (⟨by linarith, by linarith⟩ : b - 1 ∈ Set.Icc 3 4) hθ1 hθ0 (by ring)
  simp only [smul_eq_mul] at hF_conv
  rw [hconv] at hF_conv
  have hlin : R4 m - L3' m * (s - m) =
      (1 - θ) * (R4 m - L3' m * (a - m)) + θ * (R4 m - L3' m * (b - m)) := by
    simp only [θ]; field_simp [show b - a ≠ 0 by linarith]; ring
  have h2 : (1 - θ) * (sF34 (a - 1) / (a - 1)) + θ * (sF34 (b - 1) / (b - 1)) ≤
      (1 - θ) * (R4 m - L3' m * (a - m)) + θ * (R4 m - L3' m * (b - m)) := by nlinarith
  linarith

private lemma tangent_L3_le {m x e_hi : ℝ}
    (hexp : Real.exp (lam_bar * (m - 4)) ≤ e_hi)
    (hfac : 0 ≤ (lam_bar * m - 1) - lam_bar * (lam_bar * m - 2) * (x - m)) :
    L3 m + L3' m * (x - m) ≤
      1 - d4_bar * ((lam_bar * m - 1) - lam_bar * (lam_bar * m - 2) * (x - m)) / e_hi := by
  have he_inv : 1 / e_hi ≤ Real.exp (-lam_bar * (m - 4)) := by
    rw [show -lam_bar * (m - 4) = -(lam_bar * (m - 4)) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) hexp
  have hrew : L3 m + L3' m * (x - m) =
      1 - d4_bar * ((lam_bar * m - 1) - lam_bar * (lam_bar * m - 2) * (x - m)) *
        Real.exp (-lam_bar * (m - 4)) := by unfold L3 L3'; ring
  rw [hrew]
  have hd4 : 0 ≤ d4_bar := by unfold d4_bar; norm_num
  have := mul_le_mul_of_nonneg_left he_inv (mul_nonneg hd4 hfac)
  linarith [show d4_bar * ((lam_bar * m - 1) - lam_bar * (lam_bar * m - 2) * (x - m)) * (1 / e_hi) =
      d4_bar * ((lam_bar * m - 1) - lam_bar * (lam_bar * m - 2) * (x - m)) / e_hi by ring]

private lemma tangent_R4_ge {m x e_hi : ℝ}
    (hexp : Real.exp (lam_bar * (m - 4)) ≤ e_hi)
    (hfac : 0 ≤ (lam_bar * m - 1) - lam_bar * (lam_bar * m - 2) * (x - m)) :
    1 + d4_bar * ((lam_bar * m - 1) - lam_bar * (lam_bar * m - 2) * (x - m)) / e_hi ≤
      R4 m - L3' m * (x - m) := by
  have h := tangent_L3_le hexp hfac
  have h1 : R4 m = 2 - L3 m := by unfold R4 L3; ring
  rw [h1]; linarith

private lemma m3_point {m x e_hi log_lo : ℝ}
    (hexp : Real.exp (lam_bar * (m - 4)) ≤ e_hi)
    (hfac : 0 ≤ (lam_bar * m - 1) - lam_bar * (lam_bar * m - 2) * (x - m))
    (hlog : log_lo ≤ Real.log (x - 2)) (hx : 1 < x)
    (hnum : 1 - d4_bar * ((lam_bar * m - 1) - lam_bar * (lam_bar * m - 2) * (x - m)) / e_hi ≤
      (-61230 / 1000000 + A_bar * log_lo) / (x - 1)) :
    L3 m + L3' m * (x - m) ≤ f24 (x - 1) := by
  have h1 := tangent_L3_le hexp hfac
  have h2 : (-61230 / 1000000 + A_bar * log_lo) / (x - 1) ≤ f24 (x - 1) := by
    unfold f24
    rw [show x - 1 - 1 = x - 2 by ring]
    have hA : 0 ≤ A_bar := by unfold A_bar; norm_num
    exact div_le_div_of_nonneg_right (by linarith [C0_bounds.1, mul_le_mul_of_nonneg_left hlog hA])
      (by linarith)
  exact h1.trans (hnum.trans h2)

private lemma sF34_upper_point {u log_u1_lo log_u2_hi : ℝ}
    (hu3 : 3 ≤ u) (hu4 : u ≤ 4)
    (hl1 : log_u1_lo ≤ Real.log (u - 1)) (hl2 : Real.log (u - 2) ≤ log_u2_hi) :
    sF34 u ≤ 4 * (1 + d4_bar) -
      ((-61230 / 1000000) * (109862 / 100000 - log_u1_lo) +
        A_bar * (((65 * 2 - 33 * 2 ^ 2 / 2 + 3 * 2 ^ 3 - 2 ^ 4 / 4) * (69314 / 100000) -
            (65 * 2 - 33 * 2 ^ 2 / 4 + 2 ^ 3 - 2 ^ 4 / 16)) / 81 -
          ((65 * (u - 2) - 33 * (u - 2) ^ 2 / 2 + 3 * (u - 2) ^ 3 - (u - 2) ^ 4 / 4) * log_u2_hi -
            (65 * (u - 2) - 33 * (u - 2) ^ 2 / 4 + (u - 2) ^ 3 - (u - 2) ^ 4 / 16)) / 81)) := by
  unfold sF34 G4
  have hA : 0 ≤ A_bar := by unfold A_bar; norm_num
  have ⟨hl2_lo, _⟩ := log_2_bounds
  have ⟨_, hl3_hi⟩ := log_3_bounds
  have hlog_diff_nn : 0 ≤ Real.log 3 - Real.log (u - 1) :=
    sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
  have hC0_ge : (-61230 / 1000000) * (109862 / 100000 - log_u1_lo) ≤
      C0_bar * (Real.log 3 - Real.log (u - 1)) := by
    have := C0_bounds.1
    nlinarith
  have hcoeff_nn : 0 ≤ 65 * (u - 2) - 33 * (u - 2) ^ 2 / 2 + 3 * (u - 2) ^ 3 - (u - 2) ^ 4 / 4 := by
    set v := u - 2
    have hv1 : 1 ≤ v := by dsimp only [v]; linarith
    have hv2 : v ≤ 2 := by dsimp only [v]; linarith
    have hfac : 65 * v - 33 * v ^ 2 / 2 + 3 * v ^ 3 - v ^ 4 / 4 =
        v * ((65 - 33 * v / 2) + v ^ 2 * (3 - v / 4)) := by ring
    rw [hfac]
    have h1 : 0 ≤ 65 - 33 * v / 2 := by linarith
    have h2 : 0 ≤ 3 - v / 4 := by linarith
    positivity
  have hG2_ge : ((65 * (2 : ℝ) - 33 * 2 ^ 2 / 2 + 3 * 2 ^ 3 - 2 ^ 4 / 4) * (69314 / 100000) -
      (65 * 2 - 33 * 2 ^ 2 / 4 + 2 ^ 3 - 2 ^ 4 / 16)) / 81 ≤
      ((65 * (2 : ℝ) - 33 * 2 ^ 2 / 2 + 3 * 2 ^ 3 - 2 ^ 4 / 4) * Real.log 2 -
      (65 * 2 - 33 * 2 ^ 2 / 4 + 2 ^ 3 - 2 ^ 4 / 16)) / 81 := by nlinarith
  have hGu_le : ((65 * (u - 2) - 33 * (u - 2) ^ 2 / 2 + 3 * (u - 2) ^ 3 - (u - 2) ^ 4 / 4) *
        Real.log (u - 2) -
        (65 * (u - 2) - 33 * (u - 2) ^ 2 / 4 + (u - 2) ^ 3 - (u - 2) ^ 4 / 16)) / 81 ≤
      ((65 * (u - 2) - 33 * (u - 2) ^ 2 / 2 + 3 * (u - 2) ^ 3 - (u - 2) ^ 4 / 4) * log_u2_hi -
        (65 * (u - 2) - 33 * (u - 2) ^ 2 / 4 + (u - 2) ^ 3 - (u - 2) ^ 4 / 16)) / 81 := by
    nlinarith
  nlinarith

private lemma m4_point {m x e_hi log_x2_lo log_x3_hi : ℝ}
    (hexp : Real.exp (lam_bar * (m - 4)) ≤ e_hi)
    (hfac : 0 ≤ (lam_bar * m - 1) - lam_bar * (lam_bar * m - 2) * (x - m))
    (hx4 : 4 ≤ x) (hx5 : x ≤ 5)
    (hl1 : log_x2_lo ≤ Real.log (x - 2)) (hl2 : Real.log (x - 3) ≤ log_x3_hi)
    (hnum : (4 * (1 + d4_bar) -
      ((-61230 / 1000000) * (109862 / 100000 - log_x2_lo) +
        A_bar * (((65 * 2 - 33 * 2 ^ 2 / 2 + 3 * 2 ^ 3 - 2 ^ 4 / 4) * (69314 / 100000) -
            (65 * 2 - 33 * 2 ^ 2 / 4 + 2 ^ 3 - 2 ^ 4 / 16)) / 81 -
          ((65 * (x - 3) - 33 * (x - 3) ^ 2 / 2 + 3 * (x - 3) ^ 3 - (x - 3) ^ 4 / 4) * log_x3_hi -
            (65 * (x - 3) - 33 * (x - 3) ^ 2 / 4 + (x - 3) ^ 3 - (x - 3) ^ 4 / 16)) / 81))) /
        (x - 1) ≤
      1 + d4_bar * ((lam_bar * m - 1) - lam_bar * (lam_bar * m - 2) * (x - m)) / e_hi) :
    sF34 (x - 1) / (x - 1) ≤ R4 m - L3' m * (x - m) := by
  have h1 := tangent_R4_ge hexp hfac
  have h2 := sF34_upper_point (u := x - 1) (by linarith) (by linarith)
    (by simpa only [show x - 1 - 1 = x - 2 by ring] using hl1)
    (by simpa only [show x - 1 - 2 = x - 3 by ring] using hl2)
  have h3 := div_le_div_of_nonneg_right h2 (show 0 ≤ x - 1 by linarith)
  rw [show x - 1 - 2 = x - 3 by ring] at h3
  exact h3.trans (hnum.trans h1)

private lemma m3_on_45 {s : ℝ} (hs4 : 4 ≤ s) (hs5 : s ≤ 5) : L3 s ≤ f24 (s - 1) := by
  by_cases h1 : s ≤ 25 / 6
  · exact m3_on_subinterval (a := 4) (b := 25 / 6) (by norm_num) (by norm_num) (by norm_num)
      (m3_point (e_hi := 12063 / 10000) (log_lo := 69314 / 100000)
        (by rw [show lam_bar * (((4 : ℝ) + 25 / 6) / 2 - 4) = 3 / 16 by unfold lam_bar; norm_num]; exact exp_upper_3_16)
        (by unfold lam_bar; norm_num)
        (by norm_num; linarith [log_2_bounds.1]) (by norm_num)
        (by unfold d4_bar lam_bar A_bar; norm_num))
      (m3_point (e_hi := 12063 / 10000) (log_lo := 77318 / 100000)
        (by rw [show lam_bar * (((4 : ℝ) + 25 / 6) / 2 - 4) = 3 / 16 by unfold lam_bar; norm_num]; exact exp_upper_3_16)
        (by unfold lam_bar; norm_num)
        (by norm_num; linarith [log_13_6_ge]) (by norm_num)
        (by unfold d4_bar lam_bar A_bar; norm_num)) s ⟨hs4, h1⟩
  · by_cases h2 : s ≤ 13 / 3
    · exact m3_on_subinterval (a := 25 / 6) (b := 13 / 3) (by norm_num) (by norm_num) (by norm_num)
        (m3_point (e_hi := 17551 / 10000) (log_lo := 77318 / 100000)
          (by rw [show lam_bar * (((25 / 6 : ℝ) + 13 / 3) / 2 - 4) = 9 / 16 by unfold lam_bar; norm_num]; exact exp_upper_9_16)
          (by unfold lam_bar; norm_num)
          (by norm_num; linarith [log_13_6_ge]) (by norm_num)
          (by unfold d4_bar lam_bar A_bar; norm_num))
        (m3_point (e_hi := 17551 / 10000) (log_lo := 84729 / 100000)
          (by rw [show lam_bar * (((25 / 6 : ℝ) + 13 / 3) / 2 - 4) = 9 / 16 by unfold lam_bar; norm_num]; exact exp_upper_9_16)
          (by unfold lam_bar; norm_num)
          (by norm_num; linarith [log_7_3_ge]) (by norm_num)
          (by unfold d4_bar lam_bar A_bar; norm_num)) s ⟨by linarith, h2⟩
    · by_cases h3 : s ≤ 9 / 2
      · exact m3_on_subinterval (a := 13 / 3) (b := 9 / 2) (by norm_num) (by norm_num) (by norm_num)
          (m3_point (e_hi := 25536 / 10000) (log_lo := 84729 / 100000)
            (by rw [show lam_bar * (((13 / 3 : ℝ) + 9 / 2) / 2 - 4) = 15 / 16 by unfold lam_bar; norm_num]; exact exp_upper_15_16)
            (by unfold lam_bar; norm_num)
            (by norm_num; linarith [log_7_3_ge]) (by norm_num)
            (by unfold d4_bar lam_bar A_bar; norm_num))
          (m3_point (e_hi := 25536 / 10000) (log_lo := 91629 / 100000)
            (by rw [show lam_bar * (((13 / 3 : ℝ) + 9 / 2) / 2 - 4) = 15 / 16 by unfold lam_bar; norm_num]; exact exp_upper_15_16)
            (by unfold lam_bar; norm_num)
            (by norm_num; linarith [log_5_2_ge]) (by norm_num)
            (by unfold d4_bar lam_bar A_bar; norm_num)) s ⟨by linarith, h3⟩
      · by_cases h4 : s ≤ 14 / 3
        · exact m3_on_subinterval (a := 9 / 2) (b := 14 / 3) (by norm_num) (by norm_num) (by norm_num)
            (m3_point (e_hi := 37155 / 10000) (log_lo := 91629 / 100000)
              (by rw [show lam_bar * (((9 / 2 : ℝ) + 14 / 3) / 2 - 4) = 21 / 16 by unfold lam_bar; norm_num]; exact exp_upper_21_16)
              (by unfold lam_bar; norm_num)
              (by norm_num; linarith [log_5_2_ge]) (by norm_num)
              (by unfold d4_bar lam_bar A_bar; norm_num))
            (m3_point (e_hi := 37155 / 10000) (log_lo := 98082 / 100000)
              (by rw [show lam_bar * (((9 / 2 : ℝ) + 14 / 3) / 2 - 4) = 21 / 16 by unfold lam_bar; norm_num]; exact exp_upper_21_16)
              (by unfold lam_bar; norm_num)
              (by norm_num; linarith [log_8_3_ge]) (by norm_num)
              (by unfold d4_bar lam_bar A_bar; norm_num)) s ⟨by linarith, h4⟩
        · by_cases h5 : s ≤ 29 / 6
          · exact m3_on_subinterval (a := 14 / 3) (b := 29 / 6) (by norm_num) (by norm_num) (by norm_num)
              (m3_point (e_hi := 54060 / 10000) (log_lo := 98082 / 100000)
                (by rw [show lam_bar * (((14 / 3 : ℝ) + 29 / 6) / 2 - 4) = 27 / 16 by unfold lam_bar; norm_num]; exact exp_upper_27_16)
                (by unfold lam_bar; norm_num)
                (by norm_num; linarith [log_8_3_ge]) (by norm_num)
                (by unfold d4_bar lam_bar A_bar; norm_num))
              (m3_point (e_hi := 54060 / 10000) (log_lo := 104145 / 100000)
                (by rw [show lam_bar * (((14 / 3 : ℝ) + 29 / 6) / 2 - 4) = 27 / 16 by unfold lam_bar; norm_num]; exact exp_upper_27_16)
                (by unfold lam_bar; norm_num)
                (by norm_num; linarith [log_17_6_ge]) (by norm_num)
                (by unfold d4_bar lam_bar A_bar; norm_num)) s ⟨by linarith, h5⟩
          · exact m3_on_subinterval (a := 29 / 6) (b := 5) (by norm_num) (by norm_num) (by norm_num)
              (m3_point (e_hi := 78657 / 10000) (log_lo := 104145 / 100000)
                (by rw [show lam_bar * (((29 / 6 : ℝ) + 5) / 2 - 4) = 33 / 16 by unfold lam_bar; norm_num]; exact exp_upper_33_16)
                (by unfold lam_bar; norm_num)
                (by norm_num; linarith [log_17_6_ge]) (by norm_num)
                (by unfold d4_bar lam_bar A_bar; norm_num))
              (m3_point (e_hi := 78657 / 10000) (log_lo := 109861 / 100000)
                (by rw [show lam_bar * (((29 / 6 : ℝ) + 5) / 2 - 4) = 33 / 16 by unfold lam_bar; norm_num]; exact exp_upper_33_16)
                (by unfold lam_bar; norm_num)
                (by norm_num; linarith [log_3_bounds.1]) (by norm_num)
                (by unfold d4_bar lam_bar A_bar; norm_num)) s ⟨by linarith, hs5⟩

private lemma m4_on_45 {s : ℝ} (hs4 : 4 ≤ s) (hs5 : s ≤ 5) : sF34 (s - 1) / (s - 1) ≤ R4 s := by
  by_cases h1 : s ≤ 25 / 6
  · exact m4_on_subinterval (a := 4) (b := 25 / 6) (by norm_num) (by norm_num) (by norm_num)
      (m4_point (e_hi := 12063 / 10000) (log_x2_lo := 69314 / 100000) (log_x3_hi := 0)
        (by rw [show lam_bar * (((4 : ℝ) + 25 / 6) / 2 - 4) = 3 / 16 by unfold lam_bar; norm_num]; exact exp_upper_3_16)
        (by unfold lam_bar; norm_num)
        (by norm_num) (by norm_num) (by norm_num; linarith [log_2_bounds.1])
        (by norm_num) (by unfold d4_bar lam_bar A_bar; norm_num))
      (m4_point (e_hi := 12063 / 10000) (log_x2_lo := 77318 / 100000) (log_x3_hi := 15416 / 100000)
        (by rw [show lam_bar * (((4 : ℝ) + 25 / 6) / 2 - 4) = 3 / 16 by unfold lam_bar; norm_num]; exact exp_upper_3_16)
        (by unfold lam_bar; norm_num)
        (by norm_num) (by norm_num) (by norm_num; linarith [log_13_6_ge])
        (by norm_num; linarith [log_7_6_le]) (by unfold d4_bar lam_bar A_bar; norm_num)) s ⟨hs4, h1⟩
  · by_cases h2 : s ≤ 13 / 3
    · exact m4_on_subinterval (a := 25 / 6) (b := 13 / 3) (by norm_num) (by norm_num) (by norm_num)
        (m4_point (e_hi := 17551 / 10000) (log_x2_lo := 77318 / 100000) (log_x3_hi := 15416 / 100000)
          (by rw [show lam_bar * (((25 / 6 : ℝ) + 13 / 3) / 2 - 4) = 9 / 16 by unfold lam_bar; norm_num]; exact exp_upper_9_16)
          (by unfold lam_bar; norm_num)
          (by norm_num) (by norm_num) (by norm_num; linarith [log_13_6_ge])
          (by norm_num; linarith [log_7_6_le]) (by unfold d4_bar lam_bar A_bar; norm_num))
        (m4_point (e_hi := 17551 / 10000) (log_x2_lo := 84729 / 100000) (log_x3_hi := 28769 / 100000)
          (by rw [show lam_bar * (((25 / 6 : ℝ) + 13 / 3) / 2 - 4) = 9 / 16 by unfold lam_bar; norm_num]; exact exp_upper_9_16)
          (by unfold lam_bar; norm_num)
          (by norm_num) (by norm_num) (by norm_num; linarith [log_7_3_ge])
          (by norm_num; linarith [log_4_3_le]) (by unfold d4_bar lam_bar A_bar; norm_num)) s ⟨by linarith, h2⟩
    · by_cases h3 : s ≤ 9 / 2
      · exact m4_on_subinterval (a := 13 / 3) (b := 9 / 2) (by norm_num) (by norm_num) (by norm_num)
          (m4_point (e_hi := 25536 / 10000) (log_x2_lo := 84729 / 100000) (log_x3_hi := 28769 / 100000)
            (by rw [show lam_bar * (((13 / 3 : ℝ) + 9 / 2) / 2 - 4) = 15 / 16 by unfold lam_bar; norm_num]; exact exp_upper_15_16)
            (by unfold lam_bar; norm_num)
            (by norm_num) (by norm_num) (by norm_num; linarith [log_7_3_ge])
            (by norm_num; linarith [log_4_3_le]) (by unfold d4_bar lam_bar A_bar; norm_num))
          (m4_point (e_hi := 25536 / 10000) (log_x2_lo := 91629 / 100000) (log_x3_hi := 40547 / 100000)
            (by rw [show lam_bar * (((13 / 3 : ℝ) + 9 / 2) / 2 - 4) = 15 / 16 by unfold lam_bar; norm_num]; exact exp_upper_15_16)
            (by unfold lam_bar; norm_num)
            (by norm_num) (by norm_num) (by norm_num; linarith [log_5_2_ge])
            (by norm_num; linarith [log_3_2_le]) (by unfold d4_bar lam_bar A_bar; norm_num)) s ⟨by linarith, h3⟩
      · by_cases h4 : s ≤ 14 / 3
        · exact m4_on_subinterval (a := 9 / 2) (b := 14 / 3) (by norm_num) (by norm_num) (by norm_num)
            (m4_point (e_hi := 37155 / 10000) (log_x2_lo := 91629 / 100000) (log_x3_hi := 40547 / 100000)
              (by rw [show lam_bar * (((9 / 2 : ℝ) + 14 / 3) / 2 - 4) = 21 / 16 by unfold lam_bar; norm_num]; exact exp_upper_21_16)
              (by unfold lam_bar; norm_num)
              (by norm_num) (by norm_num) (by norm_num; linarith [log_5_2_ge])
              (by norm_num; linarith [log_3_2_le]) (by unfold d4_bar lam_bar A_bar; norm_num))
            (m4_point (e_hi := 37155 / 10000) (log_x2_lo := 98082 / 100000) (log_x3_hi := 51083 / 100000)
              (by rw [show lam_bar * (((9 / 2 : ℝ) + 14 / 3) / 2 - 4) = 21 / 16 by unfold lam_bar; norm_num]; exact exp_upper_21_16)
              (by unfold lam_bar; norm_num)
              (by norm_num) (by norm_num) (by norm_num; linarith [log_8_3_ge])
              (by norm_num; linarith [log_5_3_le]) (by unfold d4_bar lam_bar A_bar; norm_num)) s ⟨by linarith, h4⟩
        · by_cases h5 : s ≤ 29 / 6
          · exact m4_on_subinterval (a := 14 / 3) (b := 29 / 6) (by norm_num) (by norm_num) (by norm_num)
              (m4_point (e_hi := 54060 / 10000) (log_x2_lo := 98082 / 100000) (log_x3_hi := 51083 / 100000)
                (by rw [show lam_bar * (((14 / 3 : ℝ) + 29 / 6) / 2 - 4) = 27 / 16 by unfold lam_bar; norm_num]; exact exp_upper_27_16)
                (by unfold lam_bar; norm_num)
                (by norm_num) (by norm_num) (by norm_num; linarith [log_8_3_ge])
                (by norm_num; linarith [log_5_3_le]) (by unfold d4_bar lam_bar A_bar; norm_num))
              (m4_point (e_hi := 54060 / 10000) (log_x2_lo := 104145 / 100000) (log_x3_hi := 60614 / 100000)
                (by rw [show lam_bar * (((14 / 3 : ℝ) + 29 / 6) / 2 - 4) = 27 / 16 by unfold lam_bar; norm_num]; exact exp_upper_27_16)
                (by unfold lam_bar; norm_num)
                (by norm_num) (by norm_num) (by norm_num; linarith [log_17_6_ge])
                (by norm_num; linarith [log_11_6_le]) (by unfold d4_bar lam_bar A_bar; norm_num)) s ⟨by linarith, h5⟩
          · exact m4_on_subinterval (a := 29 / 6) (b := 5) (by norm_num) (by norm_num) (by norm_num)
              (m4_point (e_hi := 78657 / 10000) (log_x2_lo := 104145 / 100000) (log_x3_hi := 60614 / 100000)
                (by rw [show lam_bar * (((29 / 6 : ℝ) + 5) / 2 - 4) = 33 / 16 by unfold lam_bar; norm_num]; exact exp_upper_33_16)
                (by unfold lam_bar; norm_num)
                (by norm_num) (by norm_num) (by norm_num; linarith [log_17_6_ge])
                (by norm_num; linarith [log_11_6_le]) (by unfold d4_bar lam_bar A_bar; norm_num))
              (m4_point (e_hi := 78657 / 10000) (log_x2_lo := 109861 / 100000) (log_x3_hi := 69315 / 100000)
                (by rw [show lam_bar * (((29 / 6 : ℝ) + 5) / 2 - 4) = 33 / 16 by unfold lam_bar; norm_num]; exact exp_upper_33_16)
                (by unfold lam_bar; norm_num)
                (by norm_num) (by norm_num) (by norm_num; linarith [log_3_bounds.1])
                (by norm_num; linarith [log_2_bounds.2]) (by unfold d4_bar lam_bar A_bar; norm_num)) s ⟨by linarith, hs5⟩

/-! ### 5. Global Monotonicity and Finite-Interval Differential Inequalities -/

theorem Fbar_antitone : AntitoneOn Fbar (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx1 : 1 ≤ x := hx
  have hA_pos : 0 < A_bar := by unfold A_bar; norm_num
  have hd4_pos : 0 < d4_bar := by unfold d4_bar; norm_num
  have hd22_pos : 0 < d22_bar := mul_pos hd4_pos (Real.exp_pos _)
  have hF_34_le : ∀ s ∈ Set.Icc (3 : ℝ) 4, sF34 s / s ≤ A_bar / 3 := fun s hs ↦
    (sF34_div_antitone ⟨le_rfl, by norm_num⟩ hs hs.1).trans
      (div_le_div_of_nonneg_right three_mul_Fbar_three_le_A_bar_aux (by norm_num))
  have hF_34_ge : ∀ s ∈ Set.Icc (3 : ℝ) 4, 1 + d4_bar ≤ sF34 s / s := fun s hs ↦ by
    have := sF34_div_antitone hs ⟨by norm_num, le_rfl⟩ hs.2
    dsimp only at this; rw [sF34_four] at this; linarith
  have h422_anti : AntitoneOn (fun s ↦ 1 + d4_bar * Real.exp (-lam_bar * (s - 4))) (Set.Icc 4 22) :=
    fun a _ b _ hab ↦ by
      dsimp only
      have harg : -lam_bar * (b - 4) ≤ -lam_bar * (a - 4) := by unfold lam_bar; linarith
      have := Real.exp_le_exp.mpr harg
      nlinarith
  have h22_anti : AntitoneOn (fun s ↦ 1 + d22_bar * Real.exp (-(s - 22) / 2)) (Set.Ici 22) :=
    fun a _ b _ hab ↦ by
      dsimp only
      have := Real.exp_le_exp.mpr (show -(b - 22) / 2 ≤ -(a - 22) / 2 by linarith)
      nlinarith
  have h422_le : ∀ s ∈ Set.Icc (4 : ℝ) 22, 1 + d4_bar * Real.exp (-lam_bar * (s - 4)) ≤ 1 + d4_bar :=
    fun s hs ↦ by
      have := h422_anti ⟨le_rfl, by norm_num⟩ hs hs.1
      simpa using this
  have h422_ge : ∀ s ∈ Set.Icc (4 : ℝ) 22, 1 + d22_bar ≤ 1 + d4_bar * Real.exp (-lam_bar * (s - 4)) :=
    fun s hs ↦ by
      have := h422_anti hs ⟨by norm_num, le_rfl⟩ hs.2
      dsimp only [d22_bar]; norm_num at this ⊢; exact this
  have h22_le : ∀ s : ℝ, 22 ≤ s → 1 + d22_bar * Real.exp (-(s - 22) / 2) ≤ 1 + d22_bar :=
    fun s hs ↦ by have := h22_anti le_rfl hs hs; simpa using this
  have hstep1 : 1 + d22_bar ≤ 1 + d4_bar := by
    have := h422_ge 4 ⟨le_rfl, by norm_num⟩; simpa using this
  have hstep2 : 1 + d4_bar ≤ A_bar / 3 :=
    (hF_34_ge 3 ⟨le_rfl, by norm_num⟩).trans (hF_34_le 3 ⟨le_rfl, by norm_num⟩)
  by_cases hx3 : x ≤ 3
  · rw [Fbar_eq_A_bar_div hx3]
    by_cases hy3 : y ≤ 3
    · rw [Fbar_eq_A_bar_div hy3]; exact div_le_div_of_nonneg_left hA_pos.le (by linarith) hxy
    · have hAx : A_bar / 3 ≤ A_bar / x := div_le_div_of_nonneg_left hA_pos.le (by linarith) hx3
      by_cases hy4 : y ≤ 4
      · unfold Fbar; rw [ite_eq_right hy3, ite_eq_left hy4]
        exact (hF_34_le y ⟨by linarith, hy4⟩).trans hAx
      · by_cases hy22 : y ≤ 22
        · unfold Fbar; rw [ite_eq_right hy3, ite_eq_right hy4, ite_eq_left hy22]
          exact (h422_le y ⟨by linarith, hy22⟩).trans (hstep2.trans hAx)
        · rw [Fbar_tail (by linarith)]
          exact (h22_le y (by linarith)).trans (hstep1.trans (hstep2.trans hAx))
  · by_cases hx4 : x ≤ 4
    · have hxF : Fbar x = sF34 x / x := by unfold Fbar; rw [ite_eq_right hx3, ite_eq_left hx4]
      rw [hxF]
      have hxge : 1 + d4_bar ≤ sF34 x / x := hF_34_ge x ⟨by linarith, hx4⟩
      by_cases hy4 : y ≤ 4
      · unfold Fbar; rw [ite_eq_right (by linarith), ite_eq_left hy4]
        exact sF34_div_antitone ⟨by linarith, hx4⟩ ⟨by linarith, hy4⟩ hxy
      · by_cases hy22 : y ≤ 22
        · unfold Fbar; rw [ite_eq_right (by linarith), ite_eq_right hy4, ite_eq_left hy22]
          exact (h422_le y ⟨by linarith, hy22⟩).trans hxge
        · rw [Fbar_tail (by linarith)]
          exact (h22_le y (by linarith)).trans (hstep1.trans hxge)
    · by_cases hx22 : x ≤ 22
      · have hxF : Fbar x = 1 + d4_bar * Real.exp (-lam_bar * (x - 4)) := by
          unfold Fbar; rw [ite_eq_right hx3, ite_eq_right hx4, ite_eq_left hx22]
        rw [hxF]
        by_cases hy22 : y ≤ 22
        · unfold Fbar; rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left hy22]
          exact h422_anti ⟨by linarith, hx22⟩ ⟨by linarith, hy22⟩ hxy
        · rw [Fbar_tail (by linarith)]
          exact (h22_le y (by linarith)).trans (h422_ge x ⟨by linarith, hx22⟩)
      · rw [Fbar_tail (by linarith), Fbar_tail (by linarith)]
        exact h22_anti (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hxy

theorem fbar_monotone : MonotoneOn fbar (Set.Ici 2) := by
  intro x hx y hy hxy
  have hx2 : 2 ≤ x := hx
  have hd4_pos : 0 < d4_bar := by unfold d4_bar; norm_num
  have hd22_pos : 0 < d22_bar := mul_pos hd4_pos (Real.exp_pos _)
  have h422_mono : MonotoneOn (fun s ↦ 1 - d4_bar * Real.exp (-lam_bar * (s - 4))) (Set.Icc 4 22) :=
    fun a _ b _ hab ↦ by
      dsimp only
      have harg : -lam_bar * (b - 4) ≤ -lam_bar * (a - 4) := by unfold lam_bar; linarith
      have := Real.exp_le_exp.mpr harg
      nlinarith
  have h22_mono : MonotoneOn (fun s ↦ 1 - d22_bar * Real.exp (-(s - 22) / 2)) (Set.Ici 22) :=
    fun a _ b _ hab ↦ by
      dsimp only
      have := Real.exp_le_exp.mpr (show -(b - 22) / 2 ≤ -(a - 22) / 2 by linarith)
      nlinarith
  have hf24_le : ∀ s ∈ Set.Icc (2 : ℝ) 4, f24 s ≤ 1 - d4_bar := fun s hs ↦ by
    have := f24_strictMono.monotoneOn hs ⟨by norm_num, le_rfl⟩ hs.2
    have h4 : f24 4 = 1 - d4_bar := by unfold f24 C0_bar; norm_num
    linarith
  have h422_ge : ∀ s ∈ Set.Icc (4 : ℝ) 22, 1 - d4_bar ≤ 1 - d4_bar * Real.exp (-lam_bar * (s - 4)) :=
    fun s hs ↦ by have := h422_mono ⟨le_rfl, by norm_num⟩ hs hs.1; simpa using this
  have h422_le : ∀ s ∈ Set.Icc (4 : ℝ) 22, 1 - d4_bar * Real.exp (-lam_bar * (s - 4)) ≤ 1 - d22_bar :=
    fun s hs ↦ by
      have := h422_mono hs ⟨by norm_num, le_rfl⟩ hs.2
      dsimp only [d22_bar]; norm_num at this ⊢; exact this
  have h22_ge : ∀ s : ℝ, 22 ≤ s → 1 - d22_bar ≤ 1 - d22_bar * Real.exp (-(s - 22) / 2) :=
    fun s hs ↦ by have := h22_mono le_rfl hs hs; simpa using this
  have hstep : 1 - d4_bar ≤ 1 - d22_bar := by
    have := h422_le 4 ⟨le_rfl, by norm_num⟩; simpa using this
  by_cases hx4 : x ≤ 4
  · have hxf : fbar x = f24 x := by unfold fbar; rw [ite_eq_left hx4]
    rw [hxf]
    by_cases hy4 : y ≤ 4
    · unfold fbar; rw [ite_eq_left hy4]
      exact f24_strictMono.monotoneOn ⟨hx2, hx4⟩ ⟨by linarith, hy4⟩ hxy
    · by_cases hy22 : y ≤ 22
      · unfold fbar; rw [ite_eq_right hy4, ite_eq_left hy22]
        exact (hf24_le x ⟨hx2, hx4⟩).trans (h422_ge y ⟨by linarith, hy22⟩)
      · rw [fbar_tail (by linarith)]
        exact (hf24_le x ⟨hx2, hx4⟩).trans (hstep.trans (h22_ge y (by linarith)))
  · by_cases hx22 : x ≤ 22
    · have hxf : fbar x = 1 - d4_bar * Real.exp (-lam_bar * (x - 4)) := by
        unfold fbar; rw [ite_eq_right hx4, ite_eq_left hx22]
      rw [hxf]
      by_cases hy22 : y ≤ 22
      · unfold fbar; rw [ite_eq_right (by linarith), ite_eq_left hy22]
        exact h422_mono ⟨by linarith, hx22⟩ ⟨by linarith, hy22⟩ hxy
      · rw [fbar_tail (by linarith)]
        exact (h422_le x ⟨by linarith, hx22⟩).trans (h22_ge y (by linarith))
    · rw [fbar_tail (by linarith), fbar_tail (by linarith)]
      exact h22_mono (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hxy

private lemma seam_22_23 {s : ℝ} (hs22 : 22 ≤ s) (_hs23 : s ≤ 23) :
    d4_bar * Real.exp (-lam_bar * (s - 5)) ≤
      d22_bar * (s / 2 - 1) * Real.exp (-(s - 22) / 2) := by
  unfold d22_bar
  have hd4 : 0 < d4_bar := by unfold d4_bar; norm_num
  have hrew : d4_bar * Real.exp (-lam_bar * 18) * (s / 2 - 1) * Real.exp (-(s - 22) / 2) =
      d4_bar * ((s / 2 - 1) * Real.exp (-lam_bar * 18 - (s - 22) / 2)) := by
    rw [show -lam_bar * 18 - (s - 22) / 2 = -lam_bar * 18 + -(s - 22) / 2 by ring, Real.exp_add]
    ring
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_ hd4.le
  have hexp_le : Real.exp (-lam_bar * (s - 5) - (-lam_bar * 18 - (s - 22) / 2)) ≤ s / 2 - 1 := by
    have harg : -lam_bar * (s - 5) - (-lam_bar * 18 - (s - 22) / 2) ≤ 9 / 4 := by
      unfold lam_bar; linarith
    exact (Real.exp_le_exp.mpr harg).trans (exp_upper_9_4.trans (by linarith))
  have hpos : 0 < Real.exp (-lam_bar * 18 - (s - 22) / 2) := Real.exp_pos _
  have := mul_le_mul_of_nonneg_right hexp_le hpos.le
  rwa [← Real.exp_add, sub_add_cancel] at this

private lemma tail_ge_23 {s : ℝ} (hs23 : 23 ≤ s) :
    d22_bar * Real.exp (-(s - 23) / 2) ≤
      d22_bar * (s / 2 - 1) * Real.exp (-(s - 22) / 2) := by
  have hd22 : 0 < d22_bar := mul_pos (by unfold d4_bar; norm_num) (Real.exp_pos _)
  have h1 : Real.exp (1 / 2) ≤ s / 2 - 1 := exp_upper_half.trans (by linarith)
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(s - 22) / 2)).le
  rw [← Real.exp_add, show (1 : ℝ) / 2 + -(s - 22) / 2 = -(s - 23) / 2 by ring] at h2
  nlinarith

private lemma tail_5_22 {s : ℝ} (hs5 : 5 ≤ s) :
    d4_bar * Real.exp (-lam_bar * (s - 5)) ≤
      d4_bar * (lam_bar * s - 1) * Real.exp (-lam_bar * (s - 4)) := by
  have hd4 : 0 < d4_bar := by unfold d4_bar; norm_num
  have h1 : Real.exp lam_bar ≤ lam_bar * s - 1 := by
    unfold lam_bar; exact exp_upper_9_4.trans (by linarith)
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-lam_bar * (s - 4))).le
  rw [← Real.exp_add, show lam_bar + -lam_bar * (s - 4) = -lam_bar * (s - 5) by ring] at h2
  nlinarith

private lemma mul_Fbar_piece_le {u v : ℝ} (hu : 3 ≤ u) (huv : u ≤ v)
    (hcase : (v ≤ 4) ∨ (4 ≤ u ∧ v ≤ 22) ∨ (22 ≤ u)) :
    v * Fbar v - u * Fbar u ≤ (v - u) * fbar (v - 1) := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  rcases hcase with hv4 | ⟨hu4, hv22⟩ | hu22
  · -- Piece [3, 4]: s * Fbar s = sF34 s (wait: at s = 3, Fbar 3 = A_bar / 3 ≥ sF34 3 / 3!)
    have hF3 : sF34 u ≤ u * Fbar u := by
      rcases eq_or_lt_of_le hu with rfl | hgt
      · unfold Fbar; rw [ite_eq_left le_rfl]; field_simp; exact three_mul_Fbar_three_le_A_bar_aux
      · unfold Fbar; rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
        field_simp [show u ≠ 0 by linarith]; exact le_rfl
    have hFv : v * Fbar v = sF34 v := by
      unfold Fbar; rw [ite_eq_right (by linarith), ite_eq_left hv4]; field_simp [show v ≠ 0 by linarith]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope sF34 (fun x ↦ fLow23 (x - 1)) hlt
      (fun x hx ↦ (hasDerivAt_sF34 (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx ↦ hasDerivAt_sF34 (by linarith [hx.1]))
    have hdiff : sF34 v - sF34 u = (v - u) * fLow23 (c - 1) := by
      have hne : v - u ≠ 0 := by linarith
      field_simp [hne] at hslope; linarith
    have hfc : fLow23 (c - 1) ≤ fbar (v - 1) := by
      have h1 := fLow23_le_f24 (u := c - 1) (by linarith [hc.1])
      have h2 := fbar_monotone (by linarith [hc.1] : (2 : ℝ) ≤ c - 1)
        (by linarith [hc.2] : (2 : ℝ) ≤ v - 1) (by linarith [hc.2])
      have hc_eq : fbar (c - 1) = f24 (c - 1) := by unfold fbar; rw [ite_eq_left (by linarith [hc.2])]
      rw [hc_eq] at h2; linarith
    rw [hFv]; nlinarith
  · -- Piece [4, 22]
    let g : ℝ → ℝ := fun x ↦ x * (1 + d4_bar * Real.exp (-lam_bar * (x - 4)))
    have hg_eq : ∀ x ∈ Set.Icc (4 : ℝ) 22, x * Fbar x = g x := fun x hx ↦ by
      rcases eq_or_lt_of_le hx.1 with rfl | hgt
      · unfold Fbar g; rw [ite_eq_right (by norm_num), ite_eq_left le_rfl, sF34_four]
        field_simp; simp
      · unfold Fbar g; rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left hx.2]
    have hg_deriv : ∀ x, HasDerivAt g (L3 x) x := fun x ↦ by
      unfold g L3
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-lam_bar * (y - 4)))
          (-lam_bar * Real.exp (-lam_bar * (x - 4))) x := by
        have ha : HasDerivAt (fun y : ℝ ↦ -lam_bar * (y - 4)) (-lam_bar) x := by
          simpa using ((hasDerivAt_id x).sub_const 4).const_mul (-lam_bar)
        simpa [mul_comm] using ha.exp
      have h3 : HasDerivAt (fun y : ℝ ↦ 1 + d4_bar * Real.exp (-lam_bar * (y - 4)))
          (d4_bar * (-lam_bar * Real.exp (-lam_bar * (x - 4)))) x :=
        (h2.const_mul d4_bar).const_add 1
      refine ((hasDerivAt_id x).mul h3).congr_deriv ?_
      simp only [id_eq]; ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g L3 hlt
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hg_deriv x)
    have hdiff : g v - g u = (v - u) * L3 c := by
      have hne : v - u ≠ 0 := by linarith
      field_simp [hne] at hslope; linarith
    have hL3c : L3 c ≤ fbar (c - 1) := by
      by_cases hc5 : c ≤ 5
      · have := m3_on_45 (by linarith [hc.1]) hc5
        unfold fbar; rw [ite_eq_left (by linarith)]; exact this
      · have h5 : 5 ≤ c := by linarith
        have := tail_5_22 h5
        unfold L3 fbar
        rw [ite_eq_right (by linarith), ite_eq_left (by linarith [hc.2]),
          show c - 1 - 4 = c - 5 by ring]
        linarith
    have hmono := fbar_monotone (by linarith [hc.1] : (2 : ℝ) ≤ c - 1)
      (by linarith [hc.2] : (2 : ℝ) ≤ v - 1) (by linarith [hc.2])
    rw [hg_eq v ⟨by linarith, hv22⟩, hg_eq u ⟨hu4, by linarith⟩, hdiff]
    nlinarith
  · -- Piece [22, ∞)
    let g : ℝ → ℝ := fun x ↦ x * (1 + d22_bar * Real.exp (-(x - 22) / 2))
    let g' : ℝ → ℝ := fun x ↦ 1 + d22_bar * (1 - x / 2) * Real.exp (-(x - 22) / 2)
    have hg_eq : ∀ x : ℝ, 22 ≤ x → x * Fbar x = g x := fun x hx ↦ by rw [Fbar_tail hx]
    have hg_deriv : ∀ x, HasDerivAt g (g' x) x := fun x ↦ by
      unfold g g'
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y - 22) / 2))
          ((-1 / 2) * Real.exp (-(x - 22) / 2)) x := by
        have ha : HasDerivAt (fun y : ℝ ↦ -(y - 22) / 2) (-1 / 2) x := by
          simpa using (((hasDerivAt_id x).sub_const 22).neg).div_const 2
        simpa [mul_comm] using ha.exp
      have h3 : HasDerivAt (fun y : ℝ ↦ 1 + d22_bar * Real.exp (-(y - 22) / 2))
          (d22_bar * ((-1 / 2) * Real.exp (-(x - 22) / 2))) x :=
        (h2.const_mul d22_bar).const_add 1
      refine ((hasDerivAt_id x).mul h3).congr_deriv ?_
      simp only [id_eq]; ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hg_deriv x)
    have hdiff : g v - g u = (v - u) * g' c := by
      have hne : v - u ≠ 0 := by linarith
      field_simp [hne] at hslope; linarith
    have hgc : g' c ≤ fbar (c - 1) := by
      by_cases hc23 : c ≤ 23
      · have h1 := seam_22_23 (by linarith [hc.1]) hc23
        unfold g' fbar; rw [ite_eq_right (by linarith [hc.1]), ite_eq_left (by linarith),
          show c - 1 - 4 = c - 5 by ring]
        linarith
      · have h1 := tail_ge_23 (by linarith : 23 ≤ c)
        rw [fbar_tail (by linarith : 22 ≤ c - 1)]
        unfold g'; rw [show c - 1 - 22 = c - 23 by ring]; linarith
    have hmono := fbar_monotone (by linarith [hc.1] : (2 : ℝ) ≤ c - 1)
      (by linarith [hc.2] : (2 : ℝ) ≤ v - 1) (by linarith [hc.2])
    rw [hg_eq v (by linarith), hg_eq u hu22, hdiff]
    nlinarith

/-- Global finite-interval differential upper bound for `s ↦ s * Fbar s` on `[3, ∞)`. -/
theorem mul_Fbar_sub_le {u v : ℝ} (hu : 3 ≤ u) (huv : u ≤ v) :
    v * Fbar v - u * Fbar u ≤ (v - u) * fbar (v - 1) := by
  by_cases hv4 : v ≤ 4
  · exact mul_Fbar_piece_le hu huv (Or.inl hv4)
  · by_cases hu4 : u ≤ 4
    · have h1 := mul_Fbar_piece_le hu hu4 (Or.inl le_rfl)
      have h2 := mul_Fbar_sub_le_4 (u := 4) (v := v) le_rfl (by linarith)
      have hm := fbar_monotone (by norm_num : (2 : ℝ) ≤ 4 - 1) (by linarith : (2 : ℝ) ≤ v - 1)
        (by linarith)
      nlinarith
    · exact mul_Fbar_sub_le_4 (by linarith) huv
where
  mul_Fbar_sub_le_4 {u v : ℝ} (hu : 4 ≤ u) (huv : u ≤ v) :
      v * Fbar v - u * Fbar u ≤ (v - u) * fbar (v - 1) := by
    by_cases hv22 : v ≤ 22
    · exact mul_Fbar_piece_le (by linarith) huv (Or.inr (Or.inl ⟨hu, hv22⟩))
    · by_cases hu22 : u ≤ 22
      · have h1 := mul_Fbar_piece_le (by linarith) hu22 (Or.inr (Or.inl ⟨hu, le_rfl⟩))
        have h2 := mul_Fbar_piece_le (by norm_num) (by linarith : 22 ≤ v) (Or.inr (Or.inr le_rfl))
        have hm := fbar_monotone (by norm_num : (2 : ℝ) ≤ 22 - 1) (by linarith : (2 : ℝ) ≤ v - 1)
          (by linarith)
        nlinarith
      · exact mul_Fbar_piece_le (by linarith) huv (Or.inr (Or.inr (by linarith)))

private lemma mul_fbar_piece_ge {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v)
    (hcase : (v ≤ 4) ∨ (4 ≤ u ∧ v ≤ 22) ∨ (22 ≤ u)) :
    (v - u) * Fbar (v - 1) ≤ v * fbar v - u * fbar u := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  rcases hcase with hv4 | ⟨hu4, hv22⟩ | hu22
  · -- Piece [2, 4]: x * fbar x = C0_bar + A_bar * log (x - 1)
    let g : ℝ → ℝ := fun x ↦ C0_bar + A_bar * Real.log (x - 1)
    have hg_eq : ∀ x ∈ Set.Icc (2 : ℝ) 4, x * fbar x = g x := fun x hx ↦ by
      unfold fbar f24 g; rw [ite_eq_left hx.2]; field_simp [show x ≠ 0 by linarith [hx.1]]
    have hg_deriv : ∀ x ∈ Set.Ioo u v, HasDerivAt g (A_bar / (x - 1)) x := fun x hx ↦ by
      have hx1 : 0 < x - 1 := by linarith [hx.1]
      have h1 : HasDerivAt (fun y : ℝ ↦ Real.log (y - 1)) ((x - 1)⁻¹) x := by
        have := (Real.hasDerivAt_log hx1.ne').comp x ((hasDerivAt_id x).sub_const 1)
        simpa [Function.comp_def] using this
      refine ((h1.const_mul A_bar).const_add C0_bar).congr_deriv ?_
      simp [div_eq_mul_inv]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ A_bar / (x - 1)) hlt
      (fun x hx ↦ by
        have hx1 : 0 < x - 1 := by linarith [hx.1]
        have h1 : HasDerivAt (fun y : ℝ ↦ Real.log (y - 1)) ((x - 1)⁻¹) x := by
          have := (Real.hasDerivAt_log hx1.ne').comp x ((hasDerivAt_id x).sub_const 1)
          simpa [Function.comp_def] using this
        exact ((h1.const_mul A_bar).const_add C0_bar).continuousAt.continuousWithinAt)
      hg_deriv
    have hdiff : g v - g u = (v - u) * (A_bar / (c - 1)) := by
      have hne : v - u ≠ 0 := by linarith
      field_simp [hne, show c - 1 ≠ 0 by linarith [hc.1]] at hslope ⊢; linarith
    have hFv : Fbar (v - 1) ≤ A_bar / (c - 1) := by
      rw [Fbar_eq_A_bar_div (by linarith)]
      have hA : 0 ≤ A_bar := by unfold A_bar; norm_num
      exact div_le_div_of_nonneg_left hA (by linarith [hc.1]) (by linarith [hc.2])
    rw [hg_eq v ⟨by linarith, hv4⟩, hg_eq u ⟨hu, by linarith⟩, hdiff]
    nlinarith
  · -- Piece [4, 22]
    let g : ℝ → ℝ := fun x ↦ x * (1 - d4_bar * Real.exp (-lam_bar * (x - 4)))
    have hg_eq : ∀ x ∈ Set.Icc (4 : ℝ) 22, x * fbar x = g x := fun x hx ↦ by
      rcases eq_or_lt_of_le hx.1 with rfl | hgt
      · rw [fbar_four]; unfold g; simp
      · unfold fbar g; rw [ite_eq_right (by linarith), ite_eq_left hx.2]
    have hg_deriv : ∀ x, HasDerivAt g (R4 x) x := fun x ↦ by
      unfold g R4
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-lam_bar * (y - 4)))
          (-lam_bar * Real.exp (-lam_bar * (x - 4))) x := by
        have ha : HasDerivAt (fun y : ℝ ↦ -lam_bar * (y - 4)) (-lam_bar) x := by
          simpa using ((hasDerivAt_id x).sub_const 4).const_mul (-lam_bar)
        simpa [mul_comm] using ha.exp
      have h3 : HasDerivAt (fun y : ℝ ↦ 1 - d4_bar * Real.exp (-lam_bar * (y - 4)))
          (-(d4_bar * (-lam_bar * Real.exp (-lam_bar * (x - 4))))) x :=
        (h2.const_mul d4_bar).const_sub (1 : ℝ)
      refine ((hasDerivAt_id x).mul h3).congr_deriv ?_
      simp only [id_eq]; ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g R4 hlt
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hg_deriv x)
    have hdiff : g v - g u = (v - u) * R4 c := by
      have hne : v - u ≠ 0 := by linarith
      field_simp [hne] at hslope; linarith
    have hR4c : Fbar (c - 1) ≤ R4 c := by
      by_cases hc5 : c ≤ 5
      · have := m4_on_45 (by linarith [hc.1]) hc5
        unfold Fbar; rw [ite_eq_right (by linarith [hc.1]), ite_eq_left (by linarith)]; exact this
      · have h5 : 5 ≤ c := by linarith
        have := tail_5_22 h5
        unfold R4 Fbar
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith [hc.2]),
          show c - 1 - 4 = c - 5 by ring]
        linarith
    have hanti := Fbar_antitone (by linarith [hc.1] : (1 : ℝ) ≤ c - 1)
      (by linarith [hc.2] : (1 : ℝ) ≤ v - 1) (by linarith [hc.2])
    rw [hg_eq v ⟨by linarith, hv22⟩, hg_eq u ⟨hu4, by linarith⟩, hdiff]
    nlinarith
  · -- Piece [22, ∞)
    let g : ℝ → ℝ := fun x ↦ x * (1 - d22_bar * Real.exp (-(x - 22) / 2))
    let g' : ℝ → ℝ := fun x ↦ 1 - d22_bar * (1 - x / 2) * Real.exp (-(x - 22) / 2)
    have hg_eq : ∀ x : ℝ, 22 ≤ x → x * fbar x = g x := fun x hx ↦ by rw [fbar_tail hx]
    have hg_deriv : ∀ x, HasDerivAt g (g' x) x := fun x ↦ by
      unfold g g'
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y - 22) / 2))
          ((-1 / 2) * Real.exp (-(x - 22) / 2)) x := by
        have ha : HasDerivAt (fun y : ℝ ↦ -(y - 22) / 2) (-1 / 2) x := by
          simpa using (((hasDerivAt_id x).sub_const 22).neg).div_const 2
        simpa [mul_comm] using ha.exp
      have h3 : HasDerivAt (fun y : ℝ ↦ 1 - d22_bar * Real.exp (-(y - 22) / 2))
          (-(d22_bar * ((-1 / 2) * Real.exp (-(x - 22) / 2)))) x :=
        (h2.const_mul d22_bar).const_sub (1 : ℝ)
      refine ((hasDerivAt_id x).mul h3).congr_deriv ?_
      simp only [id_eq]; ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hg_deriv x)
    have hdiff : g v - g u = (v - u) * g' c := by
      have hne : v - u ≠ 0 := by linarith
      field_simp [hne] at hslope; linarith
    have hgc : Fbar (c - 1) ≤ g' c := by
      by_cases hc23 : c ≤ 23
      · have h1 := seam_22_23 (by linarith [hc.1]) hc23
        unfold g' Fbar
        rw [ite_eq_right (by linarith [hc.1]), ite_eq_right (by linarith [hc.1]),
          ite_eq_left (by linarith), show c - 1 - 4 = c - 5 by ring]
        linarith
      · have h1 := tail_ge_23 (by linarith : 23 ≤ c)
        rw [Fbar_tail (by linarith : 22 ≤ c - 1)]
        unfold g'; rw [show c - 1 - 22 = c - 23 by ring]; linarith
    have hanti := Fbar_antitone (by linarith [hc.1] : (1 : ℝ) ≤ c - 1)
      (by linarith [hc.2] : (1 : ℝ) ≤ v - 1) (by linarith [hc.2])
    rw [hg_eq v (by linarith), hg_eq u hu22, hdiff]
    nlinarith

/-- Global finite-interval differential lower bound for `s ↦ s * fbar s` on `[2, ∞)`. -/
theorem mul_fbar_sub_ge {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    (v - u) * Fbar (v - 1) ≤ v * fbar v - u * fbar u := by
  by_cases hv4 : v ≤ 4
  · exact mul_fbar_piece_ge hu huv (Or.inl hv4)
  · by_cases hu4 : u ≤ 4
    · have h1 := mul_fbar_piece_ge hu hu4 (Or.inl le_rfl)
      have h2 := mul_fbar_sub_ge_4 le_rfl (by linarith : 4 ≤ v)
      have hm := Fbar_antitone (by norm_num : (1 : ℝ) ≤ 4 - 1) (by linarith : (1 : ℝ) ≤ v - 1)
        (by linarith)
      nlinarith
    · exact mul_fbar_sub_ge_4 (by linarith) huv
where
  mul_fbar_sub_ge_4 {u v : ℝ} (hu : 4 ≤ u) (huv : u ≤ v) :
      (v - u) * Fbar (v - 1) ≤ v * fbar v - u * fbar u := by
    by_cases hv22 : v ≤ 22
    · exact mul_fbar_piece_ge (by linarith) huv (Or.inr (Or.inl ⟨hu, hv22⟩))
    · by_cases hu22 : u ≤ 22
      · have h1 := mul_fbar_piece_ge (by linarith) hu22 (Or.inr (Or.inl ⟨hu, le_rfl⟩))
        have h2 := mul_fbar_piece_ge (by norm_num) (by linarith : 22 ≤ v) (Or.inr (Or.inr le_rfl))
        have hm := Fbar_antitone (by norm_num : (1 : ℝ) ≤ 22 - 1) (by linarith : (1 : ℝ) ≤ v - 1)
          (by linarith)
        nlinarith
      · exact mul_fbar_piece_ge (by linarith) huv (Or.inr (Or.inr (by linarith)))

/-! ### 6. Contraction Error Envelopes for the Discrete Peeling Induction -/

/-- Upper-sieve error envelope `hPlus s` (strictly positive, antitone on `[1, ∞)`). -/
@[expose] def hPlus (s : ℝ) : ℝ :=
  if s < 3 then 305 / (100 * s) else Real.exp (3 - s)

/-- Lower-sieve error envelope `hMinus s` (strictly positive, antitone on `[2, ∞)`). -/
@[expose] def hMinus (s : ℝ) : ℝ :=
  if s < 3 then (305 / 100 + (345 / 100) * Real.log (2 / (s - 1))) / s else Real.exp (3 - s)

theorem hPlus_pos {s : ℝ} (hs : 1 ≤ s) : 0 < hPlus s := by
  unfold hPlus; split_ifs <;> positivity

theorem hMinus_pos {s : ℝ} (hs : 2 ≤ s) : 0 < hMinus s := by
  unfold hMinus
  split_ifs with h3
  · have hlog : 0 ≤ Real.log (2 / (s - 1)) :=
      Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
    positivity
  · positivity

theorem hPlus_le_hMinus {s : ℝ} (hs : 2 ≤ s) : hPlus s ≤ hMinus s := by
  unfold hPlus hMinus
  split_ifs with h3
  · have hlog : 0 ≤ Real.log (2 / (s - 1)) :=
      Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
    rw [show (305 : ℝ) / (100 * s) = (305 / 100) / s by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  · exact le_rfl

theorem hPlus_antitone : AntitoneOn hPlus (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx1 : 1 ≤ x := hx
  unfold hPlus
  by_cases hx3 : x < 3
  · rw [ite_eq_left hx3]
    by_cases hy3 : y < 3
    · rw [ite_eq_left hy3]
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    · rw [ite_eq_right hy3]
      have h1 : Real.exp (3 - y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2 : (1 : ℝ) ≤ 305 / (100 * x) := by rw [one_le_div (by linarith)]; linarith
      exact h1.trans h2
  · rw [ite_eq_right hx3, ite_eq_right (by linarith)]
    exact Real.exp_le_exp.mpr (by linarith)

theorem hMinus_antitone : AntitoneOn hMinus (Set.Ici 2) := by
  intro x hx y hy hxy
  have hx2 : 2 ≤ x := hx
  unfold hMinus
  by_cases hx3 : x < 3
  · rw [ite_eq_left hx3]
    by_cases hy3 : y < 3
    · rw [ite_eq_left hy3]
      have hlog_le : Real.log (2 / (y - 1)) ≤ Real.log (2 / (x - 1)) :=
        Real.log_le_log (div_pos two_pos (by linarith))
          (div_le_div_of_nonneg_left zero_le_two (by linarith) (by linarith))
      have hnum_nn : 0 ≤ (305 : ℝ) / 100 + (345 / 100) * Real.log (2 / (y - 1)) := by
        have : 0 ≤ Real.log (2 / (y - 1)) :=
          Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
        linarith
      exact div_le_div₀ (by linarith) (by linarith) (by linarith) hxy
    · rw [ite_eq_right hy3]
      have h1 : Real.exp (3 - y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hlog : 0 ≤ Real.log (2 / (x - 1)) :=
        Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
      have h2 : (1 : ℝ) ≤ (305 / 100 + (345 / 100) * Real.log (2 / (x - 1))) / x := by
        rw [one_le_div (by linarith)]; linarith
      exact h1.trans h2
  · rw [ite_eq_right hx3, ite_eq_right (by linarith)]
    exact Real.exp_le_exp.mpr (by linarith)

/-- Elementary antiderivative `FvH` for the `[3, 4]` contraction envelope. -/
@[expose] def FvH (v : ℝ) : ℝ :=
  (4 * v - v ^ 2 / 2) * (Real.log 2 - Real.log v) + (4 * v - v ^ 2 / 4)

private lemma hasDerivAt_FvH {v : ℝ} (hv : 0 < v) :
    HasDerivAt FvH ((4 - v) * (Real.log 2 - Real.log v)) v := by
  unfold FvH
  have h1 : HasDerivAt (fun x : ℝ ↦ 4 * x - x ^ 2 / 2) (4 - v) v := by
    have := ((hasDerivAt_id v).const_mul 4).sub ((hasDerivAt_pow 2 v).div_const 2)
    exact this.congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.log 2 - Real.log x) (-v⁻¹) v :=
    (Real.hasDerivAt_log hv.ne').const_sub (Real.log 2)
  have h3 : HasDerivAt (fun x : ℝ ↦ 4 * x - x ^ 2 / 4) (4 - v / 2) v := by
    have := ((hasDerivAt_id v).const_mul 4).sub ((hasDerivAt_pow 2 v).div_const 4)
    exact this.congr_deriv (by ring)
  refine ((h1.mul h2).add h3).congr_deriv ?_
  field_simp [hv.ne']; ring

/-- Explicit antiderivative `intUH s` upper-bounding $\int_s^4 h_-(t - 1)\,dt$ on `[3, 4]`. -/
@[expose] def intUH (s : ℝ) : ℝ :=
  (305 / 100) * (Real.log 3 - Real.log (s - 1)) +
    (345 / 600) * (FvH 2 - FvH (s - 2))

private lemma hasDerivAt_intUH {s : ℝ} (hs : 2 < s) :
    HasDerivAt intUH
      (-((305 / 100) / (s - 1) +
        (345 / 600) * (6 - s) * (Real.log 2 - Real.log (s - 2)))) s := by
  unfold intUH
  have hs1 : 0 < s - 1 := by linarith
  have hs2 : 0 < s - 2 := by linarith
  have hl : HasDerivAt (fun x : ℝ ↦ Real.log (x - 1)) ((s - 1)⁻¹) s := by
    have := (Real.hasDerivAt_log hs1.ne').comp s ((hasDerivAt_id s).sub_const 1)
    simpa [Function.comp_def] using this
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.log 3 - Real.log (x - 1)) (-(s - 1)⁻¹) s :=
    hl.const_sub (Real.log 3)
  have hf : HasDerivAt (fun x : ℝ ↦ FvH (x - 2))
      ((4 - (s - 2)) * (Real.log 2 - Real.log (s - 2))) s := by
    have := (hasDerivAt_FvH hs2).comp s ((hasDerivAt_id s).sub_const 2)
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun x : ℝ ↦ FvH 2 - FvH (x - 2))
      (-((4 - (s - 2)) * (Real.log 2 - Real.log (s - 2)))) s :=
    hf.const_sub (FvH 2)
  refine ((h1.const_mul (305 / 100)).add (h2.const_mul (345 / 600))).congr_deriv ?_
  field_simp [hs1.ne']; ring

/-- Elementary bucket upper bound for `hMinus (u - 1)` on `[3, 4]` via `intUH`. -/
theorem hMinus_interval_le_intUH {u v : ℝ} (hu : 3 ≤ u) (huv : u ≤ v) (hv : v ≤ 4) :
    (v - u) * hMinus (u - 1) ≤ intUH u - intUH v + (v - u) * (hMinus (u - 1) - hMinus (v - 1)) := by
  -- Actually for the decreasing integrand hMinus(t - 1), on [u, v] the LOWER endpoint is u:
  -- int_u^v hMinus(t-1) dt <= intUH u - intUH v, and (v - u) * hMinus(v - 1) <= intUH u - intUH v!
  have hsec : ∀ c ∈ Set.Ioo u v, hMinus (c - 1) ≤
      (305 / 100) / (c - 1) + (345 / 600) * (6 - c) * (Real.log 2 - Real.log (c - 2)) := fun c hc ↦ by
    unfold hMinus
    rw [ite_eq_left (by linarith [hc.2])]
    have hlog_eq : Real.log (2 / (c - 1 - 1)) = Real.log 2 - Real.log (c - 2) := by
      rw [show c - 1 - 1 = c - 2 by ring, Real.log_div two_ne_zero (by linarith [hc.1])]
    rw [hlog_eq]
    have hlog_nn : 0 ≤ Real.log 2 - Real.log (c - 2) :=
      sub_nonneg.mpr (Real.log_le_log (by linarith [hc.1]) (by linarith [hc.2]))
    have hinv : 1 / (c - 1) ≤ (6 - c) / 6 := by
      rw [div_le_div_iff₀ (by linarith [hc.1]) (by norm_num)]
      nlinarith [hc.1, hc.2]
    have hrew : ((305 : ℝ) / 100 + (345 / 100) * (Real.log 2 - Real.log (c - 2))) / (c - 1) =
        (305 / 100) / (c - 1) + (345 / 100) * (Real.log 2 - Real.log (c - 2)) * (1 / (c - 1)) := by
      field_simp [show c - 1 ≠ 0 by linarith [hc.1]]
    rw [hrew]
    have : (345 / 100) * (Real.log 2 - Real.log (c - 2)) * (1 / (c - 1)) ≤
        (345 / 100) * (Real.log 2 - Real.log (c - 2)) * ((6 - c) / 6) := by
      gcongr
    linarith
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (-intUH)
    (fun x ↦ (305 / 100) / (x - 1) + (345 / 600) * (6 - x) * (Real.log 2 - Real.log (x - 2)))
    hlt
    (fun x hx ↦ (hasDerivAt_intUH (by linarith [hx.1])).neg.continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      have h := (hasDerivAt_intUH (s := x) (by linarith [hx.1])).neg
      simpa only [neg_neg] using h)
  have hdiff : intUH u - intUH v =
      (v - u) * ((305 / 100) / (c - 1) + (345 / 600) * (6 - c) * (Real.log 2 - Real.log (c - 2))) := by
    have hne : v - u ≠ 0 := by linarith
    have hc1 : c - 1 ≠ 0 := by linarith [hc.1]
    simp only [Pi.neg_apply] at hslope
    field_simp [hne, hc1] at hslope ⊢; linarith
  have hm := hMinus_antitone (by linarith [hc.1] : (2 : ℝ) ≤ c - 1)
    (by linarith [hc.2] : (2 : ℝ) ≤ v - 1) (by linarith [hc.2])
  have hle := hsec c hc
  nlinarith

/-- Key contraction inequality on `[3, 4]`:
`1.045 * intUH s + 1.03 ≤ 0.95 * s * exp (3 - s)` for all `s ∈ [3, 4]`. -/
theorem contraction_34 {s : ℝ} (hs3 : 3 ≤ s) (hs4 : s ≤ 4) :
    (1045 / 1000 : ℝ) * intUH s + 103 / 100 ≤ (95 / 100) * s * Real.exp (3 - s) := by
  let g : ℝ → ℝ := fun x ↦ (95 / 100) * x * Real.exp (3 - x) - ((1045 / 1000) * intUH x + 103 / 100)
  suffices hg : 0 ≤ g s by dsimp only [g] at hg; linarith
  have hg_deriv : ∀ x ∈ Set.Icc (3 : ℝ) 4, HasDerivAt g
      ((95 / 100) * (1 - x) * Real.exp (3 - x) +
        (1045 / 1000) * ((305 / 100) / (x - 1) +
          (345 / 600) * (6 - x) * (Real.log 2 - Real.log (x - 2)))) x := fun x hx ↦ by
    unfold g
    have he : HasDerivAt (fun y : ℝ ↦ Real.exp (3 - y)) (-Real.exp (3 - x)) x := by
      have ha : HasDerivAt (fun y : ℝ ↦ 3 - y) (-1) x := (hasDerivAt_id x).const_sub (3 : ℝ)
      simpa using ha.exp
    have h1 := ((hasDerivAt_id x).const_mul (95 / 100)).mul he
    have h2 : HasDerivAt (fun y : ℝ ↦ (1045 / 1000) * intUH y + 103 / 100)
        ((1045 / 1000) * (-((305 / 100) / (x - 1) +
          (345 / 600) * (6 - x) * (Real.log 2 - Real.log (x - 2))))) x :=
      ((hasDerivAt_intUH (s := x) (by linarith [hx.1])).const_mul (1045 / 1000)).add_const (103 / 100)
    exact ((h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp only [id_eq]; ring)
  have hg_mono : MonotoneOn g (Set.Icc 3 4) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 3 4)
      (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (hg_deriv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hg_deriv x ⟨hx.1.le, hx.2.le⟩).deriv]
    set y := x - 3
    have hy0 : 0 ≤ y := by linarith [hx.1]
    have hy1 : y ≤ 1 := by linarith [hx.2]
    have hx1 : 0 < x - 1 := by linarith [hx.1]
    have hx1_eq : x - 1 = 2 + y := by simp only [y]; ring
    set eb := 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24
    have heb_pos : 0 < eb := by dsimp only [eb]; positivity
    have heb_le : eb ≤ Real.exp y := by
      have hs := Real.sum_le_exp_of_nonneg hy0 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
      dsimp only [eb]; norm_num at hs ⊢; linarith
    have he_inv : Real.exp (3 - x) ≤ 1 / eb := by
      rw [show 3 - x = -y by simp only [y]; ring, Real.exp_neg, one_div]
      exact inv_anti₀ heb_pos heb_le
    have hl_ge : (1 - y) / 2 ≤ Real.log 2 - Real.log (x - 2) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (x - 2) / 2 by linarith [hx.1])
      rw [Real.log_div (by linarith [hx.1]) two_ne_zero] at h1
      simp only [y]; linarith
    have h6_ge : 6 ≤ (6 - x) * (x - 1) := by
      have : (6 - x) * (x - 1) = (3 - y) * (2 + y) := by simp only [y]; ring
      rw [this]; nlinarith
    have h1 : (95 / 100 : ℝ) * (x - 1) * Real.exp (3 - x) ≤ (95 / 100) * (2 + y) / eb := by
      have := mul_le_mul_of_nonneg_left he_inv (show 0 ≤ (95 / 100 : ℝ) * (x - 1) by linarith [hx.1])
      rw [hx1_eq] at this
      linarith [show (95 / 100 : ℝ) * (2 + y) * (1 / eb) = (95 / 100) * (2 + y) / eb by ring]
    have h2 : (4775 / 1000 - 1725 / 1000 * y) / (2 + y) ≤
        (305 / 100) / (x - 1) + (345 / 600) * (6 - x) * (Real.log 2 - Real.log (x - 2)) := by
      rw [hx1_eq, div_le_iff₀ (show 0 < 2 + y by linarith)]
      have hmul : ((305 / 100 : ℝ) / (2 + y) +
            (345 / 600) * (6 - x) * (Real.log 2 - Real.log (x - 2))) * (2 + y) =
          305 / 100 + (345 / 600) * ((6 - x) * (x - 1)) * (Real.log 2 - Real.log (x - 2)) := by
        rw [hx1_eq]; field_simp [show 2 + y ≠ 0 by linarith]
      rw [hmul]
      have : (345 / 600 : ℝ) * 6 * ((1 - y) / 2) ≤
          (345 / 600) * ((6 - x) * (x - 1)) * (Real.log 2 - Real.log (x - 2)) := by
        have hnn1 : 0 ≤ (1 - y) / 2 := by linarith
        nlinarith
      linarith
    have hbern : 0 ≤ (1045 / 1000 : ℝ) * eb * (4775 / 1000 - 1725 / 1000 * y) -
        (95 / 100) * (2 + y) ^ 2 := by
      have hid : (1045 / 1000 : ℝ) * eb * (4775 / 1000 - 1725 / 1000 * y) -
          (95 / 100) * (2 + y) ^ 2 =
          (9519 / 8000) * (1 - y) ^ 5 + (42693 / 8000) * y * (1 - y) ^ 4 +
          (147041 / 16000) * y ^ 2 * (1 - y) ^ 3 + (354217 / 48000) * y ^ 3 * (1 - y) ^ 2 +
          (159581 / 64000) * y ^ 4 * (1 - y) + (1577 / 19200) * y ^ 5 := by
        dsimp only [eb]; ring
      rw [hid]
      have h1y : 0 ≤ 1 - y := by linarith
      positivity
    have hdiv : (95 / 100 : ℝ) * (2 + y) / eb ≤
        (1045 / 1000) * ((4775 / 1000 - 1725 / 1000 * y) / (2 + y)) := by
      rw [show (1045 / 1000 : ℝ) * ((4775 / 1000 - 1725 / 1000 * y) / (2 + y)) =
          (1045 / 1000) * (4775 / 1000 - 1725 / 1000 * y) / (2 + y) by ring,
        div_le_div_iff₀ heb_pos (show 0 < 2 + y by linarith)]
      linarith [show (95 / 100 : ℝ) * (2 + y) * (2 + y) = (95 / 100) * (2 + y) ^ 2 by ring,
        show (1045 / 1000 : ℝ) * (4775 / 1000 - 1725 / 1000 * y) * eb =
          (1045 / 1000) * eb * (4775 / 1000 - 1725 / 1000 * y) by ring]
    linarith [show (95 / 100 : ℝ) * (1 - x) * Real.exp (3 - x) =
        -((95 / 100) * (x - 1) * Real.exp (3 - x)) by ring]
  have hg3 : 0 ≤ g 3 := by
    unfold g intUH FvH
    have ⟨hl2_lo, hl2_hi⟩ := log_2_bounds
    have ⟨hl3_lo, hl3_hi⟩ := log_3_bounds
    norm_num [Real.log_one]
    linarith
  exact hg3.trans (hg_mono ⟨le_rfl, by norm_num⟩ ⟨hs3, hs4⟩ hs3)

/-- Contraction on `[4, ∞)`: `(103 / 100) * exp (4 - s) ≤ 95 / 100 * s * exp (3 - s)`. -/
theorem contraction_ge4 {s : ℝ} (hs4 : 4 ≤ s) :
    (103 / 100 : ℝ) * Real.exp (4 - s) ≤ (95 / 100) * s * Real.exp (3 - s) := by
  have h1 : (103 / 100 : ℝ) * Real.exp 1 ≤ (95 / 100) * s := by
    have := exp_upper_one; linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (3 - s)).le
  rw [mul_assoc, ← Real.exp_add, show (1 : ℝ) + (3 - s) = 4 - s by ring] at h2
  linarith

end MersennePrimes.LinearSieve
