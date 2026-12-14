module

public import VonKochPrimeError.LargeValues
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Local moments of all positive integer orders

The constant outside the factorial is independent of the order.
The proof keeps the whole distribution estimate before taking moments.
-/

@[expose] public section
open Real Set Filter MeasureTheory Chebyshev
open scoped ENNReal Topology

namespace MathPapers.VonKochPrimeError.Spectrum
noncomputable section

/-- Layer cake with an exponential tail, stated for arbitrary finite measures. -/
theorem factorial_moment {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : AEMeasurable f μ) (hn : ∀ x, 0 ≤ f x)
    {C : ℝ} (hc : 0 ≤ C) (ht : ∀ t : ℝ, 0 < t → μ.real {x | t ≤ f x} ≤ C * exp (-t))
    {n : ℕ} (hn' : 0 < n) :
    Integrable (fun x => f x ^ n) μ ∧ ∫ x, f x ^ n ∂μ ≤ C * n.factorial := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
  let g (t : ℝ) := ((k:ℝ)+1) * t^k
  have hg (t : ℝ) : ∫ s in 0..t, g s = t^(k+1) := by
    unfold g
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (by omega : k+1 ≠ 0),
      sub_zero,mul_div_cancel₀ _ (by positivity)]
  have he := lintegral_comp_eq_lintegral_meas_le_mul μ
    (Eventually.of_forall hn) hf (g := g)
    (fun t _ => (show Continuous g by unfold g; fun_prop).intervalIntegrable ..)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht' => by
      change 0 < t at ht'; unfold g; positivity))
  simp_rw [hg] at he
  let G (t : ℝ) := C * (k+1:ℝ) * (exp (-t) * t^k)
  have hi : IntegrableOn G (Set.Ioi 0) volume := by
    have h := Real.GammaIntegral_convergent (by positivity : 0 < (k:ℝ)+1)
    simp only [add_sub_cancel_right,rpow_natCast] at h
    exact h.const_mul _
  have hev : ∫ t in Set.Ioi 0, G t = C * ((k+1).factorial : ℝ) := by
    have h := Real.Gamma_eq_integral (by positivity : 0 < (k:ℝ)+1)
    rw [Real.Gamma_nat_eq_factorial] at h
    simp only [add_sub_cancel_right,rpow_natCast] at h
    unfold G
    rw [integral_const_mul,← h,Nat.factorial_succ]
    push_cast
    ring
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    change 0 < t at ht'
    change 0 ≤ G t
    unfold G
    positivity
  have hle : (∫⁻ x, ENNReal.ofReal (f x ^ (k+1)) ∂μ) ≤
      ENNReal.ofReal (C * ((k+1).factorial:ℝ)) := by
    rw [he,← hev,ofReal_integral_eq_lintegral_ofReal hi hnn]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t hpos
    change 0 < t at hpos
    have hu := ENNReal.ofReal_le_ofReal (ht t hpos)
    rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)] at hu
    refine (mul_le_mul_left hu _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold g G
    exact le_of_eq (by ring)
  have hpos : 0 ≤ᵐ[μ] (fun x => f x ^ (k+1)) := Eventually.of_forall fun x => pow_nonneg (hn _) _
  have hint : Integrable (fun x => f x ^ (k+1)) μ :=
    ⟨(hf.pow_const _).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hpos).mpr
      (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint,(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint hpos]
  exact hle


lemma joint_nonneg (x : ℝ) : 0 ≤ jointError x :=
  div_nonneg (le_max_of_le_left (abs_nonneg _)) (sqrt_nonneg _)

lemma joint_measurable {X : ℝ} (hx : 2 ≤ X) :
    AEMeasurable jointError (volume.restrict (Set.Icc X (2*X))) := by
  have hp : Monotone (fun t : ℝ => (⌊t⌋₊.primeCounting:ℝ)) :=
    fun _ _ h => Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono h))
  have hl : Monotone (fun x : ℝ => TauCeti.Real.logIntegral (max x 2)) :=
    fun _ _ h => logIntegral_mono (le_max_right ..) (max_le_max h le_rfl)
  let F (t : ℝ) := max |psi t - t| (max |theta t - t|
    ((|(⌊t⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral (max t 2)|+2)*log t)) / √t
  have h : Measurable F := by
    have mabs {f : ℝ → ℝ} (hf : Measurable f) : Measurable (fun x => |f x|) :=
      continuous_abs.measurable.comp hf
    exact ((mabs (psi_mono.measurable.sub measurable_id)).max
      ((mabs (theta_mono.measurable.sub measurable_id)).max
        (((mabs (hp.measurable.sub hl.measurable)).add measurable_const).mul
          Real.measurable_log))).div continuous_sqrt.measurable
  refine h.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp only [F,jointError,max_eq_left (hx.trans ht.1)]

/-- Root of the normalized, joint error in units adapted to the spectral mass. -/
def rootError (x : ℝ) : ℝ := √(2*π*jointError x)

theorem root_moments (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ n : ℕ, 0 < n →
      IntegrableOn (fun x => rootError x^n) (Set.Icc X (2*X)) volume ∧
        ∫ x in Set.Icc X (2*X), rootError x^n ≤ C * X * n.factorial := by
  obtain ⟨C,hC,h⟩ := large_values rh
  refine ⟨C,hC,fun X hx n hn => ?_⟩
  have hx₀ : 0 < X := by linarith
  have hm : AEMeasurable rootError (volume.restrict (Set.Icc X (2*X))) :=
    continuous_sqrt.measurable.comp_aemeasurable
      (aemeasurable_const.mul (joint_measurable hx))
  refine factorial_moment hm (fun x => sqrt_nonneg _) (by positivity) ?_ hn
  intro t ht
  rw [measureReal_def,Measure.restrict_apply' measurableSet_Icc,← measureReal_def]
  have hv : 0 ≤ t^2 / (2*π) := by positivity
  have he := h X hx _ hv
  rw [mul_div_cancel₀ _ (by positivity : 2*π ≠ 0),sqrt_sq ht.le] at he
  refine le_trans (measureReal_mono ?_ (measure_ne_top_of_subset
    (show {x ∈ Set.Icc X (2*X) | t^2 / (2*π) ≤ jointError x} ⊆ Set.Icc X (2*X)
      from fun _ hh => hh.1) measure_Icc_lt_top.ne)) he
  intro x h'
  have hg : t ≤ √(2*π*jointError x) := h'.1
  refine ⟨h'.2,(div_le_iff₀' (by positivity)).mpr ?_⟩
  exact (pow_le_pow_left₀ ht.le hg 2).trans_eq (sq_sqrt
    (mul_nonneg (by positivity) (joint_nonneg x)))

/-- Uniform in the interval and in the order. The estimate can be used
with a moment that grows as a function of X. -/
theorem joint_moments (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ k : ℕ, 0 < k →
      IntegrableOn (fun x => jointError x^k) (Set.Icc X (2*X)) volume ∧
      ∫ x in Set.Icc X (2*X), jointError x^k ≤ C * X * (2*k).factorial / (2*π)^k := by
  obtain ⟨C,hC,h⟩ := root_moments rh
  refine ⟨C,hC,fun X hx k hk => ?_⟩
  obtain ⟨hi,he⟩ := h X hx (2*k) (by omega)
  have heq (x : ℝ) : rootError x ^ (2*k) = (2*π)^k * jointError x ^ k := by
    rw [rootError,pow_mul,sq_sqrt (mul_nonneg (by positivity) (joint_nonneg x)),mul_pow]
  simp_rw [heq] at hi he
  rw [integral_const_mul] at he
  refine ⟨?_,(le_div_iff₀' (by positivity)).mpr he⟩
  have hp : (2*π)^k ≠ 0 := by positivity
  have hi' := hi.const_mul ((2*π)^k)⁻¹
  simpa only [IntegrableOn,inv_mul_cancel_left₀ hp] using hi'

end
end MathPapers.VonKochPrimeError.Spectrum
