module

public import OneSidedSmoothing.SecantAverage

/-!
# A one-sided secant of the integrated Chebyshev formula
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

open PaperLib.LSeries Chebyshev

def integrated (x : ℝ) := ∫ t in (0 : ℝ)..x, psi t

def trivialPart (x : ℝ) :=
  1/2 * log ((x+1)/(x-1)) + x/2 * log (1-x⁻¹^2)

def fixedError := 5 + |log (2*π)|

variable {x r s : ℝ}

theorem trivial_bound (hx : 2 ≤ x) : |trivialPart x| ≤ 1 :=
  (abs_trivialZeroTerm_le hx).trans ((div_le_iff₀ (by linarith : 0 < x)).mpr (by linarith))

theorem Side.integrated_bound (hs : Side s) (hx : 0 < x) (hr : 0 < r)
    (he : 0 ≤ s*(r-1)) :
    s*psi x ≤ (integrated ((x+s)*r) - integrated (x*r)) / r := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_psi 0 (x*r)) (intervalIntegrable_psi (x*r) ((x+s)*r))
  have hc : s*psi x*r = ∫ _ in x*r..(x+s)*r, psi x := by
    rw [intervalIntegral.integral_const,smul_eq_mul]
    ring
  rw [le_div_iff₀ hr,hc,integrated,integrated,← hadd,add_sub_cancel_left]
  rcases hs with rfl|rfl
  · have hh : x ≤ x*r := by nlinarith
    exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (intervalIntegrable_psi _ _) (fun _ ht ↦ psi_mono (hh.trans ht.1))
  · have hh : x*r ≤ x := by nlinarith
    rw [intervalIntegral.integral_symm,intervalIntegral.integral_symm (f := psi),neg_le_neg_iff]
    exact intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_psi _ _)
      intervalIntegrable_const (fun _ ht ↦ psi_mono (ht.2.trans hh))

theorem Side.formula (hs : Side s) (hx : 5 ≤ x) (hr : r ∈ Icc (1/2 : ℝ) 2) :
    (integrated ((x+s)*r) - integrated (x*r)) / r =
      (s*x+1/2)*r - (secantSum x s r).re - s*log (2*π)
        - (trivialPart ((x+s)*r)-trivialPart (x*r))/r := by
  have hx' : 1 < x := by linarith
  have hr' : 0 < r := by linarith [hr.1]
  have ha : 1 < x*r := by nlinarith [hr.1]
  have hb : 1 < (x+s)*r := by nlinarith [hr.1,hs.between.1]
  rw [integrated,integrated,chebyshev_psi1_explicit_formula hb,chebyshev_psi1_explicit_formula ha,
    ← hs.secant_identity hx' hr',zeroPart,zeroPart]
  unfold zetaTerm trivialPart
  rcases hs with rfl|rfl <;> field_simp <;> ring

theorem Side.psi_pointwise (hs : Side s) (hx : 5 ≤ x) (hr : r ∈ Icc (1/2 : ℝ) 2)
    (he : 0 ≤ s*(r-1)) :
    s*(psi x-x) ≤ x*|r-1| + fixedError - (secantSum x s r).re := by
  have hr' : 0 < r := by linarith [hr.1]
  have h := hs.integrated_bound (by linarith : 0 < x) hr' he
  rw [hs.formula hx hr] at h
  have ht : |(trivialPart ((x+s)*r)-trivialPart (x*r))/r| ≤ 4 := by
    rw [abs_div,abs_of_pos hr',div_le_iff₀ hr']
    refine (abs_sub _ _).trans ?_
    have ha : 2 ≤ x*r := by nlinarith [hr.1]
    have hb : 2 ≤ (x+s)*r := by nlinarith [hr.1,hs.between.1]
    linarith [trivial_bound ha,trivial_bound hb,hr.1]
  have hl : -s*log (2*π) ≤ |log (2*π)| := by
    simpa only [abs_mul,abs_neg,hs.abs,one_mul] using le_abs_self (-s*log (2*π))
  have hs' : s*(r-1) ≤ |r-1| := by
    simpa only [abs_mul,hs.abs,one_mul] using le_abs_self (s*(r-1))
  unfold fixedError
  linarith [mul_le_mul_of_nonneg_left hs' (by linarith : 0 ≤ x),hr.2,(abs_le.mp ht).1]

end Prime

end MathPapers.OneSidedSmoothing
