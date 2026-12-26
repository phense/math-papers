module

public import VonKochPrimeError.Signed
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSums
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# An adaptive Hann window

With u = log x, split the zeros at exp(4) √x / u. The first moment of
the window controls both sides of the pole term.
-/

public section
open Real MeasureTheory ExplicitPrimeAbundancy
namespace MathPapers.VonKochPrimeError

@[expose] noncomputable def splitLog (u : ℝ) := u - 2 * log u + 8
@[expose] noncomputable def band (v : ℝ) := v^2 / (16 * π) - 18/125 * v + 7
@[expose] noncomputable def envelope (u : ℝ) := 2 * band (splitLog u) + 13/100 * u + 3

private lemma pole {L : ℝ} (hl : 0 < L) (hs : L ≤ 1/100) :
    exp L * (hannLaplace L 1).re ≤ 1 + 51/100 * L := by
  rw [hannLaplace_one_eq_real, Complex.ofReal_re, ← intervalIntegral.integral_const_mul]
  have hw := continuous_hannWeight L
  have he : (∫ t in (0:ℝ)..L, (1 + 51/50 * (L - t)) * hannWeight L t) =
      1 + 51/100 * L := by
    have hh : (fun t ↦ (1 + 51/50 * (L - t)) * hannWeight L t) =
        fun t ↦ (1 + 51/50 * L) * hannWeight L t - 51/50 * (t * hannWeight L t) := by
      ext; ring
    have h₁ : IntervalIntegrable (fun t ↦ (1 + 51/50 * L) * hannWeight L t) volume 0 L :=
      (hw.intervalIntegrable _ _).const_mul _
    have h₂ : IntervalIntegrable (fun t ↦ 51/50 * (t * hannWeight L t)) volume 0 L :=
      ((continuous_id.mul hw).intervalIntegrable _ _).const_mul _
    rw [hh, intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_hannWeight hl, integral_mul_hannWeight hl]
    ring
  rw [← he]
  refine intervalIntegral.integral_mono_on hl.le
    ((continuous_const.mul ((continuous_exp.comp continuous_neg).mul hw)).intervalIntegrable _ _)
    ((Continuous.mul (by fun_prop) hw).intervalIntegrable _ _) ?_
  intro t ht
  rw [← mul_assoc, ← exp_add, ← sub_eq_add_neg]
  refine mul_le_mul_of_nonneg_right ?_ (hannWeight_nonneg hl t)
  have h : (1 - (L-t)) * exp (L-t) ≤ 1 := by
    calc
      _ ≤ exp (-(L-t)) * exp (L-t) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(L-t))]) (exp_pos _).le
      _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  apply le_of_mul_le_mul_left _ (show 0 < 1 - (L-t) by linarith [ht.1])
  nlinarith [ht.1,ht.2, mul_nonneg (sub_nonneg.mpr ht.2)
    (show 0 ≤ 1/100 - (L-t) by linarith [ht.1])]

private lemma parameters {x : ℝ} (hx : exp 80 ≤ x) :
    let u := log x
    let z := exp (splitLog u)
    750000 ≤ z ∧ z ≤ x ∧ 4 * π / √z ≤ u / (4 * √x) ∧
    0 ≤ band (splitLog u) ∧ band (splitLog u) ≤ u^2 := by
  obtain ⟨hu,ha,hm⟩ := log_margin hx
  have hp : 0 < x := by linarith
  let u := log x
  change 80 ≤ u at hu
  have h0 : 0 < u := by linarith
  have e4 : 52 ≤ exp 4 ∧ exp 4 ≤ 60 := by
    rw [show (4:ℝ) = (4:ℕ) * (1:ℝ) by norm_num, exp_nat_mul]
    constructor
    · exact le_trans (by norm_num : (52:ℝ) ≤ (27/10:ℝ)^4)
        (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
    · exact (pow_le_pow_left₀ (exp_pos _).le (show exp 1 ≤ 11/4 by linarith [exp_one_lt_d9]) 4).trans
        (by norm_num)
  have hv : 40 ≤ splitLog u := by
    have hl := log_le_sub_one_of_pos (show 0 < u / exp 4 by positivity)
    rw [log_div h0.ne' (exp_pos _).ne', log_exp] at hl
    have hh : u / exp 4 ≤ u / 4 := by gcongr; linarith [e4.1]
    unfold splitLog; linarith
  have hle : splitLog u ≤ u := by
    have hl : 4 ≤ log u := (le_log_iff_exp_le h0).mpr (by linarith [e4.2])
    unfold splitLog; linarith
  have hid : √(exp (splitLog u)) * u = exp 4 * √x := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [log_mul (by positivity) h0.ne', log_mul (by positivity) (by positivity),
      log_sqrt (by positivity), log_sqrt hp.le, log_exp, log_exp]
    unfold splitLog u; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (by linarith [exp_15_2_gt] : (750000:ℝ) ≤ exp (152/10))
      (exp_le_exp.mpr (by linarith))
  · exact (exp_le_exp.mpr hle).trans_eq (exp_log hp)
  · rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm u, hid]
    nlinarith [mul_le_mul_of_nonneg_right (show 16 * π ≤ exp 4 by linarith [e4.1,pi_lt_d2])
      (sqrt_nonneg x)]
  · unfold band
    have h : splitLog u ^ 2 / 64 ≤ splitLog u ^ 2 / (16 * π) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [pi_lt_d2])
    nlinarith
  · unfold band
    have h : splitLog u ^ 2 / (16 * π) ≤ splitLog u ^ 2 / 48 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith [pi_gt_three])
    change _ ≤ u^2
    nlinarith

private lemma budget {u r v q : ℝ} (hu : 80 ≤ u) (hm : 30000000000 * u^2 ≤ r)
    (hv : 0 ≤ v) (hle : v ≤ u) (hq : q ≤ u^2) :
    136 + (v^2 + 28*v + 41) + 2 * (u/4) * q ≤ r * u / 400 := by
  have h : 136 + (v^2 + 28*v + 41) ≤ 2*u^2 := by nlinarith
  have ht := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ u)
  nlinarith [mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ u),
    mul_le_mul_of_nonneg_right hu (sq_nonneg u)]

private lemma sides (rh : RiemannHypothesis) {x : ℝ} (hx : exp 80 ≤ x) :
    |Chebyshev.psi x - x| ≤ √x * (envelope (log x) - 3) := by
  obtain ⟨hu,ha,hm⟩ := log_margin hx
  obtain ⟨hz,hzx,hL,hq,hqu⟩ := parameters hx
  let u := log x
  let r := √x
  let v := splitLog u
  let z := exp v
  let L := 4 * π / √z
  let q := band v
  change 80 ≤ u at hu
  change 30000000000 * u^2 ≤ r at hm
  change 750000 ≤ z at hz
  change z ≤ x at hzx
  change L ≤ u / (4 * r) at hL
  change 0 ≤ q at hq
  have hp : 0 < x := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hl : 0 < L := by unfold L z; positivity
  have hv : 0 ≤ v := by
    rw [← log_exp v]; exact log_nonneg (by change 1 ≤ z; linarith)
  have hvu : v ≤ u := (le_log_iff_exp_le hp).mpr hzx
  have hLr := (le_div_iff₀ (by positivity : 0 < 4*r)).mp hL
  have hsmall : L ≤ 1/100 := by
    apply le_of_mul_le_mul_right _ hr
    nlinarith
  have hcost : x * L ≤ r * u / 4 := by
    have hr2 : r^2 = x := sq_sqrt hp.le
    nlinarith only [mul_le_mul_of_nonneg_right hLr hr.le, congrArg (· * L) hr2]
  have hbound : ∀ y : ℝ, 0 < y → ∀ T : ℝ, 1 ≤ T → zetaZeroSum L y T ≤ √y * q := by
    intro y hy T _
    have h := zetaZeroSum_le_of_rh rh T hz hy
    rw [show log z = v from log_exp v] at h
    exact h
  have hrest : ∀ y : ℝ, x ≤ y → 136 + hannLeftLineBound L y + 2 * (u/4) * q ≤ r*u/400 := by
    intro y hy
    have h := hannLeftLineBound_le_log_poly hz (hzx.trans hy)
    rw [show log z = v from log_exp v] at h
    exact (add_le_add_left (add_le_add_right h 136) _).trans (budget hu hm hv hvu hqu)
  have hU : 0 ≤ r*u := mul_nonneg hr.le (by linarith)
  change |Chebyshev.psi x - x| ≤ r * (2*q + 13/100*u + 3 - 3)
  rw [abs_le]
  constructor
  · have hlo := hann_psi_lower_bound hl (by linarith : L ≤ 1) (by linarith : 1 ≤ x)
      (hbound x hp) (fun T _ ↦ zetaZeroSum_one_one_le T)
    change x * (1 - L/2) - (135 + 2 * (1/2)) - hannLeftLineBound L x - 2 * (r*q) ≤ _ at hlo
    linarith [hrest x le_rfl, mul_nonneg (by linarith : 0 ≤ u) hq]
  · let y := x * exp L
    have hy : x ≤ y := le_mul_of_one_le_right hp.le (one_le_exp hl.le)
    have hhi := le_hann_chebyshevPsi_mul_exp hl hp
    have hf := (abs_le.mp (hann_explicit_formula_abs_le hl (by linarith : L ≤ 1)
      (by linarith : 1 ≤ y) (hbound y (hp.trans_le hy)))).2
    have hd := (abs_le.mp (abs_logDeriv_riemannZeta_zero_re_le
      (fun T _ ↦ zetaZeroSum_one_one_le T))).1
    have hb : √y ≤ r + u/4 := by
      have hs : exp L ≤ 1 + 2*L := by
        have h : (1-L)*exp L ≤ 1 := by
          calc
            _ ≤ exp (-L)*exp L :=
              mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (-L)]) (exp_pos _).le
            _ = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
        nlinarith
      rw [sqrt_le_iff]
      exact ⟨by linarith, by
        unfold y
        nlinarith [mul_le_mul_of_nonneg_left hs hp.le, show r^2 = x from sq_sqrt hp.le]⟩
    have hm' : y * (hannLaplace L 1).re ≤ x * (1 + 51/100 * L) := by
      unfold y
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (pole hl hsmall) hp.le
    change Chebyshev.psi x ≤ ∫ t in (0:ℝ)..L, Chebyshev.psi (y * exp (-t)) * hannWeight L t at hhi
    linarith only [hhi,hf,hd,hm',hcost,hrest y hy,mul_le_mul_of_nonneg_right hb hq]

/-- A common envelope for four errors, with the offset allowed to vary pointwise. -/
theorem adaptive_bound (rh : RiemannHypothesis) {x c : ℝ} (hx : exp 80 ≤ x) (hc : |c| ≤ 2) :
    let B := √x * envelope (log x)
    |Chebyshev.psi x - x| < B ∧ |Chebyshev.theta x - x| < B ∧
    |(⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x - c| * log x < B := by
  obtain ⟨hu,ha,_⟩ := log_margin hx
  have h := abs_le.mp (sides rh hx)
  have ht := psi_sub_theta_le_two_point_two_sqrt (by linarith : 750000 ≤ x)
  have hs : 0 < √x := by positivity
  have hl : 0 < log x := by linarith
  have hd := signed_transfer rh hx hc
  unfold defect at hd
  have h₁ := mul_lt_mul_of_pos_right hd.1 hl
  have h₂ := mul_lt_mul_of_pos_right hd.2 hl
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hl.ne'] at h₁ h₂
  have hw : √x / log x ^ 2 * log x ≤ √x / 10 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left (show 10 * log x ≤ log x ^ 2 by nlinarith) hs.le]
  have hθ := Chebyshev.theta_le_psi x
  dsimp only
  rw [abs_lt, abs_lt, ← abs_of_pos hl, ← abs_mul, abs_of_pos hl] -- combine the last absolute value
  rw [abs_lt]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · linarith
  · linarith [show 0 < √x / log x ^ 2 * log x by positivity]

private lemma saving_budget {u d : ℝ} (hu : 80 ≤ u) (hd : 0 ≤ d)
    (hl : d + 8 ≤ 2 * log u) :
    envelope u ≤ u^2 / (8 * π) - (d*(2*u-d)/(252/10) + 36/125*(u-d) - 13/100*u - 17) := by
  have hp : 0 < u := by linarith
  have hv : splitLog u ≤ u - d := by unfold splitLog; linarith
  have hv' : 8 ≤ splitLog u := by
    have hh := log_le_sub_one_of_pos (show 0 < u/2 by positivity)
    rw [log_div hp.ne' (by norm_num)] at hh
    unfold splitLog; linarith [log_two_lt_d9]
  have hdiff : (u - splitLog u) * (u + splitLog u) / (8 * π) ≥
      (u - splitLog u) * (u + splitLog u) / (252/10) := by
    exact div_le_div_of_nonneg_left (by apply mul_nonneg <;> linarith) (by positivity)
      (by linarith [pi_lt_d2])
  unfold envelope band
  rw [show 2 * (splitLog u ^ 2 / (16 * π) - 18/125 * splitLog u + 7) =
    u^2 / (8 * π) - (u - splitLog u) * (u + splitLog u) / (8 * π) -
      36/125 * splitLog u + 14 by field_simp; ring]
  nlinarith [mul_nonneg (show 0 ≤ u - d - splitLog u by linarith)
    (show 0 ≤ u - d + splitLog u - (252/10)*(36/125) by linarith)]

theorem envelope_saving {u : ℝ} (hu : 120 ≤ u) :
    envelope u ≤ u^2 / (8 * π) - u / 8 := by
  have hp : 0 < u := by linarith
  have he : exp 19 ≤ (120:ℝ)^4 := by
    rw [show (19:ℝ) = (19:ℕ) * (1:ℝ) by norm_num, exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le
      (show exp 1 ≤ 272/100 by linarith [exp_one_lt_d9]) 19).trans (by norm_num)
  have hl := log_le_log (exp_pos _) (he.trans (pow_le_pow_left₀ (by norm_num) hu _))
  rw [log_exp, log_pow] at hl
  push_cast at hl
  exact (saving_budget (u := u) (d := 3/2) (by linarith) (by norm_num) (by linarith)).trans
    (by linarith)

/-- One threshold for all four functions. -/
theorem common_saving (rh : RiemannHypothesis) {x c : ℝ} (hx : exp 120 ≤ x) (hc : |c| ≤ 2) :
    let B := √x * (log x ^ 2 / (8 * π) - log x / 8)
    |Chebyshev.psi x - x| < B ∧ |Chebyshev.theta x - x| < B ∧
    |(⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x - c| * log x < B := by
  obtain ⟨h₁,h₂,h₃⟩ := adaptive_bound rh ((exp_le_exp.mpr (by norm_num : (80:ℝ) ≤ 120)).trans hx) hc
  have h := mul_le_mul_of_nonneg_left (envelope_saving
    ((le_log_iff_exp_le ((exp_pos _).trans_le hx)).mpr hx)) (sqrt_nonneg x)
  exact ⟨h₁.trans_le h, h₂.trans_le h, h₃.trans_le h⟩

/-- A stronger saving at the original threshold, also for the prime count. -/
theorem strong_saving (rh : RiemannHypothesis) {x c : ℝ} (hx : exp 400 ≤ x) (hc : |c| ≤ 2) :
    let B := √x * (log x ^ 2 / (8 * π) - 17/40 * log x)
    |Chebyshev.psi x - x| < B ∧ |Chebyshev.theta x - x| < B ∧
    |(⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x - c| * log x < B := by
  have hu := (le_log_iff_exp_le ((exp_pos _).trans_le hx)).mpr hx
  have he : exp (299/50) ≤ (400:ℝ) := by
    have h : exp 6 ≤ (408:ℝ) := by
      rw [show (6:ℝ) = (6:ℕ) * (1:ℝ) by norm_num, exp_nat_mul]
      exact (pow_le_pow_left₀ (exp_pos _).le
        (show exp 1 ≤ 272/100 by linarith [exp_one_lt_d9]) 6).trans (by norm_num)
    have hm := mul_le_mul_of_nonneg_left (add_one_le_exp (1/50)) (exp_pos (299/50)).le
    rw [← exp_add, show (299:ℝ)/50+1/50 = 6 by norm_num] at hm
    linarith
  have hl := (le_log_iff_exp_le (show 0 < log x by linarith)).mpr (he.trans hu)
  have hb : envelope (log x) ≤ log x ^ 2 / (8 * π) - 17/40 * log x :=
    (saving_budget (u := log x) (d := 99/25) (by linarith) (by norm_num) (by linarith)).trans
      (by linarith)
  obtain ⟨h₁,h₂,h₃⟩ := adaptive_bound rh ((exp_le_exp.mpr (by norm_num : (80:ℝ) ≤ 400)).trans hx) hc
  have h := mul_le_mul_of_nonneg_left hb (sqrt_nonneg x)
  exact ⟨h₁.trans_le h, h₂.trans_le h, h₃.trans_le h⟩

/-- An explicit sufficient threshold for any prescribed linear saving. -/
theorem arbitrary_saving (rh : RiemannHypothesis) (C : ℝ) {x c : ℝ}
    (hx : exp (exp (13 * (|C| + 1) + 4)) ≤ x) (hc : |c| ≤ 2) :
    let B := √x * (log x ^ 2 / (8 * π) - C * log x)
    |Chebyshev.psi x - x| < B ∧ |Chebyshev.theta x - x| < B ∧
    |(⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x - c| * log x < B := by
  have h₀ := (le_log_iff_exp_le ((exp_pos _).trans_le hx)).mpr hx
  have hu : 80 ≤ log x := by
    have ha := exp_le_exp.mpr (show (5:ℝ) ≤ 13 * (|C|+1)+4 by linarith [abs_nonneg C])
    rw [show (5:ℝ) = (5:ℕ) * (1:ℝ) by norm_num, exp_nat_mul] at ha
    exact le_trans (by norm_num : (80:ℝ) ≤ (27/10:ℝ)^5)
      ((pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9] : (27:ℝ)/10 ≤ exp 1) 5).trans
        (ha.trans h₀))
  have hl := (le_log_iff_exp_le (by linarith : 0 < log x)).mpr h₀
  let d := 26*(|C|+1)
  have hd : 0 ≤ d := by unfold d; positivity
  have hdu : d ≤ log x := by
    have hh := log_le_sub_one_of_pos (show 0 < log x / 2 by linarith)
    rw [log_div (by linarith) (by norm_num)] at hh
    unfold d
    linarith [log_two_lt_d9]
  have hb : envelope (log x) ≤ log x ^ 2 / (8 * π) - C * log x := by
    refine (saving_budget hu hd (by unfold d; linarith)).trans ?_
    have hC : (252/10)*(C+1) ≤ d := by unfold d; linarith [le_abs_self C, abs_nonneg C]
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hdu), mul_le_mul_of_nonneg_right hC
      (show 0 ≤ log x by linarith)]
  obtain ⟨h₁,h₂,h₃⟩ := adaptive_bound rh ((le_log_iff_exp_le ((exp_pos _).trans_le hx)).mp hu) hc
  have h := mul_le_mul_of_nonneg_left hb (sqrt_nonneg x)
  exact ⟨h₁.trans_le h, h₂.trans_le h, h₃.trans_le h⟩

end MathPapers.VonKochPrimeError
