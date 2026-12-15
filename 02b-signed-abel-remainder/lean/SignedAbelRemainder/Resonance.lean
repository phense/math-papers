module

public import SignedAbelRemainder.Orbit
import Mathlib.MeasureTheory.Group.Integral

/-! # Continuous-time resonance on the compact group -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

open VonKochPrimeError.Single
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped ComplexConjugate

lemma phase_sum_freq (v w t : ℝ) :
    phase (v+w) t = phase v t * phase w t := by
  simp [phase,add_mul,Complex.exp_add]

/-- The frequency is determined on the dense one-parameter subgroup. -/
def HasFrequency (f : K → ℂ) (w : ℝ) : Prop := ∀ t, f (orbit t) = phase w t

lemma HasFrequency.mul {f g : K → ℂ} {v w : ℝ}
    (hf : HasFrequency f v) (hg : HasFrequency g w) :
    HasFrequency (fun z ↦ f z * g z) (v+w) :=
  fun t ↦ by simp only [hf t,hg t,phase_sum_freq]

lemma HasFrequency.conj {f : K → ℂ} {w : ℝ} (hf : HasFrequency f w) :
    HasFrequency (fun z ↦ conj (f z)) (-w) :=
  fun t ↦ by simp only [hf t,phase_conj]

lemma coord_frequency (p : PhaseIndex) : HasFrequency (coord p) (freq p) :=
  coord_orbit p

lemma HasFrequency.translate {f : K → ℂ} {w : ℝ} (hf : HasFrequency f w)
    (hc : Continuous f) (s : ℝ) :
    (fun z ↦ f (orbit s * z)) = (fun z ↦ phase w s * f z) := by
  refine orbit_dense.equalizer (hc.comp (continuous_const.mul continuous_id'))
    (continuous_const.mul hc) ?_
  funext t
  simp only [Function.comp_apply,← orbit_add,hf _,phase_add]

theorem HasFrequency.integral {f : K → ℂ} {w : ℝ} (hf : HasFrequency f w)
    (hc : Continuous f) :
    (∫ z, f z ∂haarK) = if w = 0 then 1 else 0 := by
  by_cases hw : w = 0
  · have h : f = fun _ ↦ 1 := by
      apply orbit_dense.equalizer hc continuous_const
      funext t
      simp [hf t,hw,phase]
    simp [h,hw]
  rw [ite_eq_right hw]
  have h := integral_mul_left_eq_self (μ := haarK) f (orbit (π/w))
  have hs : phase w (π/w) = -1 := by
    rw [phase,mul_div_cancel₀ _ hw,Complex.exp_pi_mul_I]
  rw [hf.translate hc,integral_const_mul,hs,neg_one_mul] at h
  exact neg_eq_self.mp h

def monomial (s : Finset PhaseIndex) (m : PhaseIndex → ℤ) (z : K) : ℂ :=
  ∏ p ∈ s, coord p z ^ m p

lemma monomial_cont (s : Finset PhaseIndex) (m : PhaseIndex → ℤ) :
    Continuous (monomial s m) :=
  continuous_finsetProd _ fun p _ ↦ (coord_cont p).zpow₀ _ fun z ↦
    Or.inl (norm_ne_zero_iff.mp (by rw [coord_norm]; norm_num))

lemma monomial_frequency (s : Finset PhaseIndex) (m : PhaseIndex → ℤ) :
    HasFrequency (monomial s m) (∑ p ∈ s, (m p:ℝ) * freq p) := by
  intro t
  simp only [monomial,coord_orbit,phase,Finset.sum_mul,Complex.ofReal_sum,
    Complex.exp_sum,← Complex.exp_int_mul]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  push_cast
  ring_nf

/-- All signed finite relations, including repetitions, without an independence premise. -/
theorem resonance (s : Finset PhaseIndex) (m : PhaseIndex → ℤ) :
    (∫ z, monomial s m z ∂haarK) =
      if ∑ p ∈ s, (m p:ℝ) * freq p = 0 then 1 else 0 :=
  (monomial_frequency s m).integral (monomial_cont s m)

end
end MathPapers.SignedAbel
