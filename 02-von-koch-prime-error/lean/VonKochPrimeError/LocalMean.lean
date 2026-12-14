module

public import VonKochPrimeError.Spectrum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A local second-moment inequality

Integrating on two intervals gives a product of two Fourier factors.
This gives a summable frequency kernel without a spacing assumption.
The proof also works when different indices have the same frequency.
-/

@[expose] public section
open Real Set Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate

namespace MathPapers.VonKochPrimeError.Spectrum
noncomputable section

private def factor (a b w : ℝ) : ℂ := ∫ t in a..b, phase w t

private lemma factor_bound (a b w : ℝ) : ‖factor a b w‖ ≤ |b-a| := by
  simpa only [factor,one_mul] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (f := phase w) (C := 1) (fun t _ => (norm_phase w t).le)

private lemma factor_decay (a b w : ℝ) : ‖factor a b w‖ * |w| ≤ 2 := by
  by_cases hw : w = 0
  · simp [hw]
  have hw' : Complex.I * (w:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr hw)
  have he : factor a b w * (Complex.I * w) = phase w b - phase w a := by
    unfold factor phase
    rw [integral_exp_mul_complex hw',div_mul_cancel₀ _ hw']
  have hh := (congrArg norm he).le.trans (norm_sub_le _ _)
  rw [norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,one_mul,
    norm_phase,norm_phase] at hh
  linarith

private lemma product_bound (A w : ℝ) :
    ‖factor (A-1) (A+1) w * factor 0 1 w‖ ≤ 6 / (1+w^2) := by
  let a := ‖factor (A-1) (A+1) w‖
  let b := ‖factor 0 1 w‖
  have ha : a ≤ 2 := by
    simpa only [show A+1-(A-1) = 2 by ring,abs_of_pos (by norm_num : (0:ℝ)<2)]
      using factor_bound (A-1) (A+1) w
  have hb : b ≤ 1 := by simpa using factor_bound 0 1 w
  have h : a*b ≤ 2*1 := mul_le_mul ha hb (norm_nonneg _) (by norm_num)
  have hh : (a*|w|)*(b*|w|) ≤ 2*2 :=
    mul_le_mul (factor_decay (A-1) (A+1) w) (factor_decay 0 1 w)
      (by unfold b; positivity) (by norm_num)
  rw [mul_mul_mul_comm,← sq |w|,sq_abs] at hh
  rw [norm_mul,le_div_iff₀ (by positivity)]
  change a*b*(1+w^2) ≤ 6
  linarith

private lemma phase_product (u v t x : ℝ) :
    phase u (t+x) * conj (phase v (t+x)) = phase (u-v) x * phase (u-v) t := by
  unfold phase
  rw [← Complex.exp_conj,← Complex.exp_add,← Complex.exp_add]
  push_cast
  simp only [map_mul,map_add,Complex.conj_I,Complex.conj_ofReal]
  congr 1
  ring

variable {ι : Type*}

private def poly (S : Finset ι) (a : ι → ℂ) (w : ι → ℝ) (t : ℝ) :=
  ∑ i ∈ S, a i * phase (w i) t

private lemma poly_continuous (S : Finset ι) (a : ι → ℂ) (w : ι → ℝ) :
    Continuous (poly S a w) := by unfold poly phase; fun_prop

private lemma poly_square (S : Finset ι) (a : ι → ℂ) (w : ι → ℝ) (t x : ℝ) :
    ((‖poly S a w (t+x)‖^2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, a i * conj (a j) * phase (w i-w j) x * phase (w i-w j) t := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,poly,map_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,← mul_assoc, mul_assoc (a i),mul_comm (phase _ _) (conj (a j)),
    ← mul_assoc, mul_assoc (a i * conj (a j)),phase_product]
  ring

private lemma integrate_poly (S : Finset ι) (a : ι → ℂ) (w : ι → ℝ) (u v : ℝ) :
    (∫ t in u..v, poly S a w t) = ∑ i ∈ S, a i * factor u v (w i) := by
  have hc (i : ι) : Continuous (fun t => a i * phase (w i) t) := by unfold phase; fun_prop
  unfold poly
  rw [intervalIntegral.integral_finsetSum fun i _ => (hc i).intervalIntegrable ..]
  exact sum_congr rfl fun _ _ => intervalIntegral.integral_const_mul _ _


private lemma inner_average (S : Finset ι) (a : ι → ℂ) (w : ι → ℝ) (A x : ℝ) :
    ((∫ t in A-1..A+1, ‖poly S a w (t+x)‖ ^ 2 : ℝ) : ℂ) =
    poly (S ×ˢ S) (fun p => a p.1 * conj (a p.2) * factor (A-1) (A+1) (w p.1 - w p.2))
      (fun p => w p.1 - w p.2) x := by
  rw [← intervalIntegral.integral_ofReal]
  let d (p : ι × ι) := w p.1 - w p.2
  let c (p : ι × ι) := a p.1 * conj (a p.2) * phase (d p) x
  calc
    _ = ∫ t in A-1..A+1, poly (S ×ˢ S) c d t := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [poly_square,poly,sum_product]
    _ = _ := by
      rw [integrate_poly,poly]
      exact sum_congr rfl fun p _ => by unfold c d; ring

private lemma average_bound (S : Finset ι) (a : ι → ℂ) (w : ι → ℝ) (A : ℝ) :
    (∫ t in A..A+1, ‖poly S a w t‖ ^ 2) ≤
      ∑ i ∈ S, ∑ j ∈ S, ‖a i‖ * ‖a j‖ * (6 / (1 + (w i - w j)^2)) := by
  let f (t : ℝ) := ‖poly S a w t‖ ^ 2
  let g (x : ℝ) := ∫ t in A-1..A+1, f (t+x)
  let c (p : ι × ι) := a p.1 * conj (a p.2) * factor (A-1) (A+1) (w p.1-w p.2)
  let d (p : ι × ι) := w p.1-w p.2
  have he (x : ℝ) : (g x : ℂ) = poly (S ×ˢ S) c d x := inner_average S a w A x
  have hg : Continuous g := by
    have hh : g = fun x => (poly (S ×ˢ S) c d x).re := by
      ext x
      rw [← he,Complex.ofReal_re]
    rw [hh]
    exact Complex.continuous_re.comp (poly_continuous _ _ _)
  have hf : Continuous f := (poly_continuous _ _ _).norm.pow _
  have hlo : (∫ t in A..A+1, f t) ≤ ∫ x in (0:ℝ)..1, g x := by
    have hm (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : (∫ t in A..A+1, f t) ≤ g x := by
      unfold g
      rw [intervalIntegral.integral_comp_add_right]
      exact intervalIntegral.integral_mono_interval (by linarith [hx.2])
        (by linarith) (by linarith [hx.1]) (Eventually.of_forall fun _ => sq_nonneg _)
        (hf.intervalIntegrable ..)
    simpa using intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (continuous_const.intervalIntegrable ..) (hg.intervalIntegrable ..) hm
  refine hlo.trans ((le_abs_self _).trans ?_)
  rw [← Real.norm_eq_abs,← Complex.norm_real,← intervalIntegral.integral_ofReal]
  simp_rw [he]
  rw [integrate_poly,Finset.sum_product]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
  unfold c d
  rw [mul_assoc (a _ * _),norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (product_bound A _) (by positivity)

/-- Weighted local mean square without any minimal spacing of the frequencies. -/
theorem local_mean (S : Finset ι) (m : ι → ℝ) (hm : ∀ i ∈ S, 0 ≤ m i)
    (a : ι → ℂ) (w : ι → ℝ) (A : ℝ) :
    (∫ t in A..A+1, ‖∑ i ∈ S, (m i : ℂ) * a i * phase (w i) t‖ ^ 2) ≤
      6 * ∑ i ∈ S, m i * ‖a i‖ ^ 2 * ∑ j ∈ S, m j / (1+(w i-w j)^2) := by
  let b (i j : ι) := m i * ‖a i‖ ^ 2 * (m j / (1+(w i-w j)^2))
  have hs : ∑ i ∈ S, ∑ j ∈ S, b j i = ∑ i ∈ S, ∑ j ∈ S, b i j := sum_comm
  refine (average_bound S (fun i => (m i : ℂ) * a i) w A).trans ?_
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, 3 * (b i j + b j i) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      have hn := mul_nonneg (mul_nonneg (hm i hi) (hm j hj)) (sq_nonneg (‖a i‖-‖a j‖))
      unfold b
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_nonneg (hm i hi),abs_of_nonneg (hm j hj),sub_sq_comm (w j) (w i)]
      field_simp
      linarith
    _ = _ := by
      simp only [← mul_sum,sum_add_distrib,hs]
      simp only [b,← mul_sum]
      ring

end
end MathPapers.VonKochPrimeError.Spectrum
