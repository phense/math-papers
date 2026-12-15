module

public import SignedAbelRemainder.FourthRoot
public import SignedAbelRemainder.Transfer
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # The real-valued waves on the common phase group -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

open VonKochPrimeError.Single
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped ComplexConjugate

def wave (j : ℕ) (z : K) : ℝ := (∑' i, amp 0 i * coord (j,i) z).re

def observable (n : ℕ) (z : K) : ℝ := coeff n * wave (n/2) z

lemma coord_scaled (j : ℕ) (i : ZetaZeroIdx) (u : ℝ) :
    coord (j,i) (orbit u) = phase (ordinate i) (speed j*u) := by
  rw [coord_orbit,freq,phase,phase,mul_assoc]

lemma wave_orbit (j : ℕ) (u : ℝ) : wave j (orbit u) = A 0 (speed j*u) := by
  simp only [wave,coord_scaled,A]

lemma wave_complex_cont (rh : RiemannHypothesis) (j : ℕ) :
    Continuous (fun z ↦ ∑' i, amp 0 i * coord (j,i) z) :=
  continuous_tsum (fun _ ↦ continuous_const.mul (coord_cont _)) (amp_summable rh 0)
    (fun _ _ ↦ by rw [norm_mul,coord_norm,mul_one])

theorem wave_cont (rh : RiemannHypothesis) (j : ℕ) : Continuous (wave j) :=
  Complex.continuous_re.comp (wave_complex_cont rh j)

theorem wave_series (rh : RiemannHypothesis) (j : ℕ) (z : K) :
    (wave j z:ℂ) = ∑' i, amp 0 i * coord (j,i) z := by
  refine congrFun (orbit_dense.equalizer
    (Complex.continuous_ofReal.comp (wave_cont rh j)) (wave_complex_cont rh j) ?_) z
  funext t
  simp only [Function.comp_apply,wave_orbit,A_series,coord_scaled]

lemma observable_cont (rh : RiemannHypothesis) (n : ℕ) : Continuous (observable n) :=
  continuous_const.mul (wave_cont rh _)

lemma observable_orbit (n : ℕ) (u : ℝ) : observable n (orbit u) = model n u := by
  rw [observable,wave_orbit,model]

lemma observable_two (z : K) : observable 2 z = -wave 1 z := by
  rw [observable,coeff_two,neg_one_mul]

lemma observable_four (z : K) : observable 4 z = 2 * wave 2 z := by
  rw [observable,coeff_four]

theorem square_phase (i : ZetaZeroIdx) (z : K) : coord (1,i) z = coord (2,i) z ^ 2 := by
  refine congrFun (orbit_dense.equalizer (coord_cont (1,i)) ((coord_cont (2,i)).pow 2) ?_) z
  funext t
  change coord (1,i) (orbit t) = coord (2,i) (orbit t) ^ 2
  rw [coord_scaled,coord_scaled,sq,← phase_add]
  norm_num [speed]
  ring_nf

end
end MathPapers.SignedAbel
