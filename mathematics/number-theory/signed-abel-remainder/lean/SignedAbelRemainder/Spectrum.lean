module

public import SignedAbelRemainder.Joint
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Absolutely summable spectra and their products -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

open VonKochPrimeError.Single
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped ComplexConjugate

variable {ι κ : Type*}

lemma HasFrequency.norm {f : K → ℂ} {w : ℝ} (hf : HasFrequency f w)
    (hc : Continuous f) (z : K) : ‖f z‖ = 1 := by
  refine congrFun (orbit_dense.equalizer hc.norm (continuous_const (y := (1:ℝ))) ?_) z
  funext t
  simp only [Function.comp_apply,hf t,phase_norm]

def HasSpectrum (f : K → ℂ) (a : ι → ℂ) (w : ι → ℝ) : Prop :=
  (Summable fun i ↦ ‖a i‖) ∧ ∃ χ : ι → K → ℂ, (∀ i, Continuous (χ i)) ∧
    (∀ i, HasFrequency (χ i) (w i)) ∧ ∀ z, f z = ∑' i, a i * χ i z

variable {f g : K → ℂ} {a : ι → ℂ} {b' : κ → ℂ} {v : ι → ℝ} {w : κ → ℝ}

lemma HasSpectrum.conj (hf : HasSpectrum f a v) :
    HasSpectrum (fun z ↦ conj (f z)) (fun i ↦ conj (a i)) (fun i ↦ -v i) := by
  obtain ⟨ha,χ,hc,hw,he⟩ := hf
  refine ⟨by simpa only [Complex.norm_conj] using ha,fun i z ↦ conj (χ i z),
    fun i ↦ (hc i).star,fun i ↦ (hw i).conj,fun z ↦ ?_⟩
  simp only [he,Complex.conj_tsum,map_mul]

/-- Tensor product of two absolutely convergent character expansions. -/
theorem HasSpectrum.mul (hf : HasSpectrum f a v) (hg : HasSpectrum g b' w) :
    HasSpectrum (fun z ↦ f z * g z) (fun i : ι × κ ↦ a i.1 * b' i.2)
      (fun i ↦ v i.1 + w i.2) := by
  obtain ⟨ha,χ,hχ,hv,hf⟩ := hf
  obtain ⟨hb,ξ,hξ,hw,hg⟩ := hg
  refine ⟨ha.mul_norm hb,fun i z ↦ χ i.1 z * ξ i.2 z,
    fun i ↦ (hχ _).mul (hξ _),fun i ↦ (hv _).mul (hw _),fun z ↦ ?_⟩
  have ha' : Summable (fun i ↦ ‖a i * χ i z‖) := by
    simpa only [norm_mul,fun i ↦ (hv i).norm (hχ i) z,mul_one] using ha
  have hb' : Summable (fun i ↦ ‖b' i * ξ i z‖) := by
    simpa only [norm_mul,fun i ↦ (hw i).norm (hξ i) z,mul_one] using hb
  dsimp only
  rw [hf,hg,tsum_mul_tsum_of_summable_norm ha' hb']
  exact tsum_congr fun _ ↦ mul_mul_mul_comm ..

/-- Integration extracts exactly the frequency-zero atoms. -/
theorem HasSpectrum.integral [Countable ι] (hf : HasSpectrum f a v) :
    HasSum (fun i ↦ if v i = 0 then a i else 0) (∫ z, f z ∂haarK) := by
  obtain ⟨ha,χ,hc,hw,he⟩ := hf
  have hi (i : ι) : Integrable (fun z ↦ a i * χ i z) haarK :=
    haar_integrable ((continuous_const (y := a i)).mul (hc i))
  have hs : Summable (fun i ↦ ∫ z, ‖a i * χ i z‖ ∂haarK) := by
    simpa only [norm_mul,fun i z ↦ (hw i).norm (hc i) z,mul_one,
      integral_const,probReal_univ,one_smul] using ha
  simp_rw [he]
  refine (hasSum_integral_of_summable_integral_norm hi hs).congr_fun fun i ↦ ?_
  rw [integral_const_mul,(hw i).integral (hc i)]
  split <;> simp

end
end MathPapers.SignedAbel
