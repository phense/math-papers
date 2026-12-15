module

public import SignedAbelRemainder.Covariance
public import Mathlib.Probability.Independence.Integration

/-! # The mixed cubic moment detects dependence even without covariance -/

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

abbrev Triple := (ZetaZeroSupport × ZetaZeroSupport) × ZetaZeroSupport

/-- Two conjugated factors put the forced relation on the diagonal. -/
def cubicTerm (j k : ℕ) (p : Triple) : ℝ :=
  if frequency j p.1.1 = frequency k p.1.2 + frequency k p.2 then
    (amplitude p.1.1 * conj (amplitude p.1.2) * conj (amplitude p.2)).re else 0

theorem wave_cubic (rh : RiemannHypothesis) (j k : ℕ) :
    HasSum (cubicTerm j k) (∫ z, wave j z * (wave k z)^2 ∂haarK) := by
  have hc := (wave_spectrum rh k).conj
  have h := (((wave_spectrum rh j).mul hc).mul hc).integral
  simp only [Complex.conj_ofReal,← Complex.ofReal_mul,integral_complex_ofReal] at h
  have hr := Complex.hasSum_re h
  rw [Complex.ofReal_re] at hr
  simp only [sq,← mul_assoc]
  refine hr.congr_fun fun p ↦ ?_
  have he (x y z : ℝ) : x + -y + -z = 0 ↔ x = y+z := by constructor <;> intro <;> linarith
  simp only [cubicTerm,he]
  split <;> simp

lemma cubic_nonpos (rh : RiemannHypothesis) (j k : ℕ) (p : Triple) : cubicTerm j k p ≤ 0 := by
  unfold cubicTerm
  split
  · exact ((amplitude_sector rh _).triple_neg (amplitude_sector rh _).conj
      (amplitude_sector rh _).conj).le
  · exact le_rfl

lemma twice_frequency (j : ℕ) (ρ : ZetaZeroSupport) :
    frequency j ρ = frequency (2*j) ρ + frequency (2*j) ρ := by
  simp only [frequency,speed,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem doubling_cubic_neg (rh : RiemannHypothesis) (j : ℕ) :
    (∫ z, wave j z * (wave (2*j) z)^2 ∂haarK) < 0 := by
  obtain ⟨ρ⟩ := zeros_nonempty
  have hs := (wave_cubic rh j (2*j)).neg
  apply neg_pos.mp
  rw [← hs.tsum_eq]
  refine hs.summable.tsum_pos (fun p ↦ neg_nonneg.mpr (cubic_nonpos rh _ _ p))
    ((ρ,ρ),ρ) (neg_pos.mpr ?_)
  rw [cubicTerm,ite_eq_left (twice_frequency j ρ)]
  exact (amplitude_sector rh ρ).triple_neg (amplitude_sector rh ρ).conj
    (amplitude_sector rh ρ).conj

theorem pair_cubic (rh : RiemannHypothesis) :
    (∫ x, x.1 * x.2^2 ∂law pair) = -4 * ∑' p, cubicTerm 1 2 p := by
  rw [law_integral (pair_cont rh) (by fun_prop),(wave_cubic rh 1 2).tsum_eq,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [pair]
  ring

theorem pair_cubic_pos (rh : RiemannHypothesis) :
    0 < ∫ x, x.1 * x.2^2 ∂law pair := by
  rw [pair_cubic rh,(wave_cubic rh 1 2).tsum_eq]
  exact mul_pos_of_neg_of_neg (by norm_num) (doubling_cubic_neg rh 1)

lemma pair_first_centered (rh : RiemannHypothesis) : (∫ x, x.1 ∂law pair) = 0 := by
  rw [law_integral (pair_cont rh) continuous_fst]
  simp only [pair,integral_neg,wave_centered rh (show 0 < 1 by decide),neg_zero]

/-- Under RH alone the two coordinates of the limiting probability are dependent. -/
theorem pair_dependent (rh : RiemannHypothesis) :
    ¬ IndepFun Prod.fst Prod.snd (law pair) := by
  intro hi
  have h := hi.integral_fun_comp_mul_comp (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y^2)
    measurable_fst.aemeasurable measurable_snd.aemeasurable
    continuous_id'.aestronglyMeasurable (continuous_id'.pow 2).aestronglyMeasurable
  rw [pair_first_centered rh,zero_mul] at h
  exact (pair_cubic_pos rh).ne' h

end
end MathPapers.SignedAbel
