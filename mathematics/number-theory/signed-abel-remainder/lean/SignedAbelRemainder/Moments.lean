module

public import SignedAbelRemainder.Multiplicity
public import Mathlib.Probability.Moments.Variance

/-! # Exact first and second moments with resonances and multiplicities -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

open VonKochPrimeError.Single
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped ComplexConjugate
open Complex (ZetaZeroSupport zetaZeroMult)
open ProbabilityTheory

theorem wave_centered (rh : RiemannHypothesis) {j : ℕ} (hj : 0 < j) :
    (∫ z, wave j z ∂haarK) = 0 := by
  have h := (wave_spectrum rh j).integral.tsum_eq
  simpa only [ite_eq_right (frequency_ne rh hj _),tsum_zero,integral_complex_ofReal,
    eq_comm (a := (0:ℂ)),Complex.ofReal_eq_zero] using h

theorem centered (rh : RiemannHypothesis) {n : ℕ} (hn : 2 ≤ n) :
    (∫ z, observable n z ∂haarK) = 0 := by
  rw [show observable n = fun z ↦ coeff n * wave (n/2) z from rfl,integral_const_mul,
    wave_centered rh (show 0 < n/2 by omega),mul_zero]

/-- Summation is now over distinct zeros. The amplitudes include multiplicities. -/
def crossTerm (j k : ℕ) (p : ZetaZeroSupport × ZetaZeroSupport) : ℝ :=
  if frequency j p.1 = frequency k p.2 then (amplitude p.1 * conj (amplitude p.2)).re else 0

theorem wave_cross (rh : RiemannHypothesis) (j k : ℕ) :
    HasSum (crossTerm j k) (∫ z, wave j z * wave k z ∂haarK) := by
  have h := ((wave_spectrum rh j).mul (wave_spectrum rh k).conj).integral
  simp only [Complex.conj_ofReal,← Complex.ofReal_mul,integral_complex_ofReal] at h
  have hr := Complex.hasSum_re h
  rw [Complex.ofReal_re] at hr
  refine hr.congr_fun fun p ↦ ?_
  simp only [crossTerm,← sub_eq_add_neg,sub_eq_zero]
  split <;> simp

theorem covariance_formula (rh : RiemannHypothesis) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    covariance (observable m) (observable n) haarK =
      coeff m * coeff n * ∑' p, crossTerm (m/2) (n/2) p := by
  rw [covariance,centered rh hm,centered rh hn,(wave_cross rh _ _).tsum_eq,← integral_const_mul]
  simp only [sub_zero,observable]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_mul_mul_comm ..)

def diagonal : ℝ := ∑' ρ, (zetaZeroMult ρ : ℝ)^2 / ‖(ρ:ℂ)‖^4

lemma amplitude_sq (ρ : ZetaZeroSupport) :
    (amplitude ρ * conj (amplitude ρ)).re = (zetaZeroMult ρ : ℝ)^2 / ‖(ρ:ℂ)‖^4 := by
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,amplitude,norm_mul,
    Complex.norm_natCast,norm_div,norm_one,norm_pow]
  ring

lemma diagonal_sum (rh : RiemannHypothesis) {j : ℕ} (hj : 0 < j) :
    (∑' p, crossTerm j j p) = diagonal := by
  rw [(wave_cross rh j j).summable.tsum_prod,diagonal]
  refine tsum_congr fun ρ ↦ ?_
  rw [tsum_eq_single ρ]
  · rw [crossTerm,ite_eq_left rfl,amplitude_sq]
  · intro σ h
    have he : frequency j ρ ≠ frequency j σ := fun e ↦ h (frequency_inj rh hj e).symm
    simp only [crossTerm,ite_eq_right he]

theorem variance_formula (rh : RiemannHypothesis) {n : ℕ} (hn : 2 ≤ n) :
    variance (observable n) haarK = coeff n ^ 2 * diagonal := by
  rw [← covariance_self (observable_cont rh n).measurable.aemeasurable,
    covariance_formula rh hn hn,diagonal_sum rh (by omega),sq]

theorem variance_pair (rh : RiemannHypothesis) :
    variance (observable 4) haarK = 4 * variance (observable 2) haarK := by
  rw [variance_formula rh (by decide),variance_formula rh (by decide),coeff_four,coeff_two]
  ring

end
end MathPapers.SignedAbel
