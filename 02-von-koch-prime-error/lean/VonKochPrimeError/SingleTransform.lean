module

public import VonKochPrimeError.Multiplier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import PaperLib.NumberTheory.RiemannHypothesis.Generalized

/-!
# The prime sum and its Laplace integral

Factoring out a prime translation by log p also factors out the norm of
the corresponding Dirichlet coefficient. This proves absolute
integrability before we exchange the integral and the sum over primes.
-/

@[expose] public section
open Real Set Filter MeasureTheory
open scoped Topology
open MathPapers.LindelofHypothesis

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

private def summand (f : ℝ → ℝ) (z : ℂ) (p : Nat.Primes) (t : ℝ) : ℂ :=
  primeLogWeight p * ((f (t-log p.val):ℂ)*Complex.exp (-z*t))

private def coefficient (z : ℂ) (p : Nat.Primes) : ℂ :=
  primeLogWeight p * Complex.exp (-z*(log p.val:ℂ))

private lemma summand_vanishes {f : ℝ → ℝ} (hf : ∀ t < 0, f t = 0) (z : ℂ) (p : Nat.Primes) {t : ℝ}
    (ht : t ≤ 0) : summand f z p t = 0 := by
  have hl := log_pos (show (1:ℝ) < p.val by exact_mod_cast p.prop.one_lt)
  rw [summand,hf _ (by linarith),Complex.ofReal_zero,zero_mul,mul_zero]

private lemma prime_coefficients {z : ℂ} (hz : 0 < z.re) :
    HasSum (coefficient z) (primeContinuation (1+z)) := by
  have h := primeContinuation_hasSum (z := 1+z) (by simp; linarith)
  unfold coefficient
  simpa only [show (1:ℂ) - (1+z) = -z by ring] using h

private lemma sum_norm {f : ℝ → ℝ} (hf : ∀ t < 0, f t = 0) {z : ℂ} (hz : 0 < z.re) :
    Summable fun p => ∫ t in Ioi (0:ℝ), ‖summand f z p t‖ := by
  let G (t : ℝ) := ‖(f t:ℂ) * Complex.exp (-z*t)‖
  refine ((prime_coefficients hz).summable.norm.mul_right (∫ t, G t)).congr ?_
  intro p
  have hn : ∀ t ∉ Ioi (0:ℝ), ‖summand f z p t‖ = 0 := fun _ h => by
    rw [summand_vanishes hf z p (not_lt.mp h),norm_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hn,
    ← integral_sub_right_eq_self G (log p.val),← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only [G,coefficient,summand]
  rw [← norm_mul,Complex.ofReal_sub]
  congr 1
  rw [mul_assoc,mul_left_comm (Complex.exp _),← Complex.exp_add,
    show -z*(log p.val:ℂ) + -z*((t:ℂ)-(log p.val:ℂ)) = -z*t by ring]

/-- For every bounded measurable response with support in [0,∞),
the transform of the weighted prime sum has the same prime factor.
This includes responses with a jump at zero. -/
theorem laplace_accumulate {f : ℝ → ℝ} (hf : ∀ t < 0, f t = 0) (hm : Measurable f)
    {B : ℝ} (hb : ∀ t, |f t| ≤ B) {z : ℂ} (hz : 0 < z.re) :
    laplace (accumulate f) z = laplace f z * primeContinuation (1+z) := by
  have hi (p : Nat.Primes) : Integrable (summand f z p) (volume.restrict (Ioi 0)) := by
    have hh : Measurable (fun t => f (t-log p.val)) :=
      hm.comp (measurable_id.sub_const _)
    exact (laplace_integrable hh (B := B) (fun _ _ => hb _) hz).const_mul _
  have he (p : Nat.Primes) :
      ∫ t in Ioi (0:ℝ), summand f z p t = laplace f z * coefficient z p := by
    have hl := log_pos (show (1:ℝ) < p.val by exact_mod_cast p.prop.one_lt)
    unfold summand
    rw [integral_const_mul,← show laplace (fun t => f (t-log p.val)) z =
      ∫ t in Ioi (0:ℝ), (f (t-log p.val):ℂ)*Complex.exp (-z*t) from rfl,
      laplace_translate_right hf hl.le,coefficient]
    ring
  have hs (t : ℝ) :
      ∑' p, summand f z p t = (accumulate f t:ℂ)*Complex.exp (-z*t) := by
    rw [accumulate,Complex.ofReal_tsum,← tsum_mul_right]
    refine tsum_congr fun p => ?_
    simp only [summand,Complex.ofReal_mul,mul_assoc]
  unfold laplace
  simp_rw [← hs]
  rw [← integral_tsum_of_summable_integral_norm hi (sum_norm hf hz)]
  simp_rw [he]
  rw [tsum_mul_left,(prime_coefficients hz).tsum_eq,laplace]

lemma sample_nonneg {P : ℝ} (hp : 0 < P) (t : ℝ) : 0 ≤ sample P t := by
  rw [sample_eq]
  exact tsum_nonneg fun p => mul_nonneg (primeLogWeight_pos p).le ((admissible hp).nonneg _)

theorem laplace_sample {P : ℝ} (hp : 0 < P) {z : ℂ} (hz : 0 < z.re) :
    laplace (sample P) z = multiplier P z * primeContinuation (1+z) := by
  have he : sample P = accumulate (response P) := by
    ext t
    rw [sample_eq,accumulate]
    refine tsum_congr fun p => ?_
    simp only [response,window,neg_sub]
  have hb (t : ℝ) : |response P t| ≤ 1 := by
    rw [abs_of_nonneg (response_bounds hp t).1]
    exact (response_bounds hp t).2
  rw [he,laplace_accumulate (fun _ hv => response_zero hp hv.le)
    (response_continuous P).measurable hb hz,laplace_response hp hz]

/-- The nonnegative function to which we will apply Landau's theorem. -/
def deficit (P C α t : ℝ) : ℝ := P + C * exp (-α*t) - sample P t

def Upper (P C α : ℝ) : Prop := ∀ t : ℝ, 0 ≤ t → sample P t ≤ P + C * exp (-α*t)

theorem deficit_continuous (P C α : ℝ) : Continuous (deficit P C α) :=
  Continuous.sub (by fun_prop) (sample_continuous P)

private lemma allowance {C α t : ℝ} (hc : 0 ≤ C) (ha : 0 < α) (ht : 0 ≤ t) :
    C * exp (-α*t) ≤ C := mul_le_of_le_one_right hc (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht))

theorem deficit_integrable {P C α : ℝ} (hp : 0 < P) (hc : 0 ≤ C) (ha : 0 < α)
    (hu : Upper P C α) (σ : ℝ) (hs : 0 < σ) :
    IntegrableOn (fun t => deficit P C α t * exp (-σ*t)) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0).const_mul (P+C)).mono' ?_ ?_
  · exact ((deficit_continuous P C α).mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hn : 0 ≤ deficit P C α t := sub_nonneg.mpr (hu t ht.le)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hn (exp_pos _).le)]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    unfold deficit
    linarith [allowance hc ha ht.le,sample_nonneg hp t]

theorem laplace_deficit {P C α : ℝ} (hp : 0 < P) (hc : 0 ≤ C) (ha : 0 < α)
    (hu : Upper P C α) (z : ℂ) (hz : 0 < z.re) :
    laplace (deficit P C α) z = deficitTransform (multiplier P) C α z := by
  have he {w : ℂ} (hw : 0 < w.re) :
      IntegrableOn (fun t : ℝ => Complex.exp (-w*t)) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simpa using hw : (-w).re < 0) 0
  have h₁ : 0 < (z+α).re := by simp; linarith
  have hi := laplace_integrable (sample_continuous P).measurable (B := P+C) (fun t ht => by
    rw [abs_of_nonneg (sample_nonneg hp t)]
    exact (hu t ht).trans (add_le_add_right (allowance hc ha ht) _)) hz
  have hj : IntegrableOn (fun t : ℝ => (P:ℂ)*Complex.exp (-z*t) +
      (C:ℂ)*Complex.exp (-(z+α)*t)) (Ioi 0) :=
    ((he hz).const_mul (P:ℂ)).add ((he h₁).const_mul (C:ℂ))
  have hh (t : ℝ) : (deficit P C α t:ℂ)*Complex.exp (-z*t) =
      (P:ℂ)*Complex.exp (-z*t) + (C:ℂ)*Complex.exp (-(z+α)*t) -
      (sample P t:ℂ)*Complex.exp (-z*t) := by
    have h₀ : Complex.exp (-(z+α)*t) = Complex.exp (-(α:ℂ)*t)*Complex.exp (-z*t) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    simp only [deficit,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_exp,Complex.ofReal_neg,h₀]
    ring
  have hl := laplace_sample hp hz
  unfold laplace at hl ⊢
  simp_rw [hh]
  rw [integral_sub hj hi,integral_add ((he hz).const_mul (P:ℂ)) ((he h₁).const_mul (C:ℂ)),
    integral_const_mul,integral_const_mul,exp_integral hz,exp_integral h₁,hl,
    deficit_eq (by intro h; simp [h] at hz),multiplier_zero]
  ring


/-- Any eventual one-sided error bound can be extended over the
initial compact interval by changing the constant. -/
theorem extend_upper {P C α : ℝ} (h : ∀ᶠ t : ℝ in atTop,
    sample P t ≤ P + C * exp (-α*t)) : ∃ B : ℝ, 0 ≤ B ∧ Upper P B α := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  let f (t : ℝ) := (sample P t - P) * exp (α*t)
  have hc : Continuous f := ((sample_continuous P).sub continuous_const).mul (by fun_prop)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := 0) (b := T) |>.image hc).bddAbove
  refine ⟨max 0 (max C M),le_max_left ..,fun t ht => ?_⟩
  rcases le_total T t with h|h
  · exact (hT t h).trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_left ..)) (exp_pos _).le) _)
  have hm : f t ≤ M := hM ⟨t,⟨ht,h⟩,rfl⟩
  rw [neg_mul,exp_neg,← div_eq_mul_inv,← sub_le_iff_le_add',le_div_iff₀ (exp_pos _)]
  exact hm.trans (le_max_of_le_right (le_max_right ..))

/-- A single fixed period and a single fixed window detect every
zero strictly to the right of 1-α. -/
theorem zero_free {P C α : ℝ} (hp : 0 < P) (ha : 0 < α) (ha' : α ≤ 1/2)
    (h : ∀ᶠ t : ℝ in atTop, sample P t ≤ P + C * exp (-α*t))
    {ρ : ℂ} (hl : 1-α < ρ.re) (hr : ρ.re < 1) : riemannZeta ρ ≠ 0 := by
  intro hζ
  obtain ⟨B,hB,hu⟩ := extend_upper h
  have hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ deficit P B α t := fun t ht => sub_nonneg.mpr (hu t ht)
  let z := ρ-1
  have hz : -α < z.re := by simp [z]; linarith
  have hz' : z.re < 0 := by simp [z]; linarith
  have he : riemannZeta (1+z) = 0 := by rw [show 1+z = ρ by unfold z; ring,hζ]
  have hk (w : ℂ) (hw : -α < w.re) : AnalyticAt ℂ (multiplier P) w :=
    multiplier_analytic _ (by linarith)
  exact multiplier_visible hp (by linarith : -(1/2) < z.re) hz' (hidden_zero ha' hk
    (deficit_continuous P B α).measurable hn (deficit_integrable hp hB ha hu)
    (laplace_deficit hp hB ha hu) hz hz' he)

theorem rh_of_upper {P C : ℝ} (hp : 0 < P)
    (h : ∀ᶠ t : ℝ in atTop, sample P t ≤ P + C * exp (-(1/2)*t)) :
    RiemannHypothesis := by
  rw [riemannHypothesis_iff_ne_zero_of_half_lt_re]
  intro ρ hl _
  rcases le_or_gt 1 ρ.re with hρ|hρ
  · exact riemannZeta_ne_zero_of_one_le_re hρ
  exact zero_free hp (by norm_num) le_rfl h (by linarith) hρ

theorem rh_of_sign {P : ℝ} (hp : 0 < P) (h : ∀ᶠ t : ℝ in atTop, sample P t ≤ P) :
    RiemannHypothesis := rh_of_upper (C := 0) hp (by simpa using h)

end
end MathPapers.VonKochPrimeError.Single
