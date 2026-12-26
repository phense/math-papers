module

public import SignedAbelRemainder.Signs

/-! # A strict half-plane constraint on the joint support -/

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

lemma InSector.quadratic {a z : ℂ} (ha : InSector a) (hz : ‖z‖ = 1) :
    0 < -(a*z^2).re + 4*(a*z).re - 4*a.re := by
  have hx : z.re ≤ 1 := (Complex.re_le_norm _).trans hz.le
  have hy : |z.im| ≤ 1 := (Complex.abs_im_le_norm _).trans hz.le
  have hb : 3 * (a.im * z.im) < -a.re := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 3)) ha
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hy)
  have he : z.re*z.re + z.im*z.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz,one_pow]
  have h₁ := mul_lt_mul_of_pos_right hb (show 0 < 4 - 2*z.re by linarith)
  have h₂ := mul_nonneg (neg_nonneg.mpr ha.re_neg.le)
    (show 0 ≤ (6 * (1-z.re)-1)^2 + 5 by positivity)
  have h₃ := congrArg (fun t ↦ a.re * t) he
  rw [sq,Complex.mul_re,Complex.mul_re,Complex.mul_im,Complex.mul_re]
  linarith only [h₁,h₂,h₃]

lemma grouped_real (rh : RiemannHypothesis) (j : ℕ) (z : K) :
    HasSum (fun ρ ↦ (amplitude ρ * coord (j,firstCopy ρ) z).re) (wave j z) := by
  simpa only [Complex.ofReal_re] using Complex.hasSum_re (grouped_wave rh j z)

theorem pair_half_plane (rh : RiemannHypothesis) (z : K) :
    2 * (pair (orbit 0)).2 < (pair z).1 + 2 * (pair z).2 := by
  have hs := ((grouped_real rh 1 z).neg.add ((grouped_real rh 2 z).mul_left 4)).sub
    ((grouped_real rh 2 (orbit 0)).mul_left 4)
  have hp (ρ : ZetaZeroSupport) :
      0 < -(amplitude ρ * coord (1,firstCopy ρ) z).re +
        4*(amplitude ρ * coord (2,firstCopy ρ) z).re -
        4*(amplitude ρ * coord (2,firstCopy ρ) (orbit 0)).re := by
    have ho : coord (2,firstCopy ρ) (orbit 0) = 1 := by simp [coord_orbit,phase]
    rw [ho,mul_one,square_phase]
    exact (amplitude_sector rh ρ).quadratic (coord_norm _ _)
  obtain ⟨ρ⟩ := zeros_nonempty
  have h := hs.summable.tsum_pos (fun σ ↦ (hp σ).le) ρ (hp ρ)
  rw [hs.tsum_eq] at h
  simp only [pair]
  linarith

lemma pair_coordinates (z : K) : pair z = (observable 2 z,observable 4 z) := by
  rw [observable_two,observable_four]
  rfl

theorem pair_support_constraint (rh : RiemannHypothesis) {x y : ℝ}
    (h : (x,y) ∈ (law pair).support) :
    2 * (pair (orbit 0)).2 < x + 2*y := by
  rw [law_support (pair_cont rh)] at h
  obtain ⟨z,hz⟩ := h
  simpa only [hz] using pair_half_plane rh z

theorem pair_support_strict (rh : RiemannHypothesis) :
    (law pair).support ⊂ (range (observable 2) ×ˢ range (observable 4)) := by
  constructor
  · rw [law_support (pair_cont rh)]
    rintro _ ⟨z,rfl⟩
    rw [pair_coordinates]
    exact ⟨mem_range_self _,mem_range_self _⟩
  · intro h
    obtain ⟨z,hz⟩ := (observable_signs rh (show 2 ≤ 2 by decide)
      (by rw [coeff_two]; norm_num)).1
    have h' := pair_support_constraint rh (x := observable 2 z) (y := observable 4 (orbit 0))
      (h ⟨mem_range_self _,mem_range_self _⟩)
    rw [pair_coordinates] at h'
    dsimp only at h'
    linarith

end
end MathPapers.SignedAbel
