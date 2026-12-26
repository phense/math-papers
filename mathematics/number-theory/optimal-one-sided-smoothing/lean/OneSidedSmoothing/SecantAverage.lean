module

public import OneSidedSmoothing.ZeroSecant

/-!
# Averaging a secant before taking absolute values
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

open Complex (ZetaZeroIdx zetaZeroVal)
open PaperLib.LSeries

variable {x s r : ℝ} {ν : Measure ℝ}

theorem zeros_countable : Countable ZetaZeroIdx := by
  let S (n : ℕ) := {i : ZetaZeroIdx | (zetaZeroVal i).im ∈ Icc (-(n:ℝ)) n}
  have hh : (⋃ n, S n).Countable := countable_iUnion (fun n ↦
    (Complex.finite_zetaZeroIdx_im_mem_Icc (-(n:ℝ)) n).countable)
  have he : (⋃ n, S n) = univ := by
    refine eq_univ_iff_forall.mpr fun i ↦ ?_
    obtain ⟨n,hn⟩ := exists_nat_gt |(zetaZeroVal i).im|
    exact mem_iUnion.mpr ⟨n,abs_le.mp hn.le⟩
  rw [he,countable_univ_iff] at hh
  exact hh

theorem secant_term_norm (x s : ℝ) (hr : 0 < r) (hRH : RiemannHypothesis)
    (i : ZetaZeroIdx) :
    ‖zetaSecant x s i * (r : ℂ)^zetaZeroVal i‖ = ‖zetaSecant x s i‖ * √r := by
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hr,
    Complex.zetaZeroVal_re_eq_half_of_rh hRH,← Real.sqrt_eq_rpow]

theorem Dilation.secants (h : Dilation s ν) (hs : Side s) (hx : 1 < x)
    (hRH : RiemannHypothesis) :
    Integrable (secantSum x s) ν ∧
    HasSum (fun i ↦ zetaSecant x s i * ∫ r, (r : ℂ)^zetaZeroVal i ∂ν)
      (∫ r, secantSum x s r ∂ν) := by
  let : Countable ZetaZeroIdx := zeros_countable
  let F (i : ZetaZeroIdx) (r : ℝ) := zetaSecant x s i * (r : ℂ)^zetaZeroVal i
  have hi (i : ZetaZeroIdx) : Integrable (F i) ν :=
    (h.mellin hs zero_lt_one (Complex.zetaZeroVal_re_eq_half_of_rh hRH i)).1.const_mul _
  have ht := (hs.summable hx).norm
  constructor
  · have hm : AEStronglyMeasurable (secantSum x s) ν :=
      AEStronglyMeasurable.tsum (f := F) (fun i ↦ (hi i).aestronglyMeasurable)
    refine (h.root.int.const_mul (∑' i, ‖zetaSecant x s i‖)).mono' hm ?_
    filter_upwards [h.pos] with r hr
    have hg : Summable (fun i ↦ ‖F i r‖) :=
      (ht.mul_right √r).congr (fun i ↦ (secant_term_norm x s hr hRH i).symm)
    refine (norm_tsum_le_tsum_norm hg).trans_eq ?_
    simp only [F,secant_term_norm x s hr hRH,tsum_mul_right]
  · have hg : Summable (fun i ↦ ∫ r, ‖F i r‖ ∂ν) := by
      refine (ht.mul_right (average ν Real.sqrt)).congr (fun i ↦ ?_)
      rw [average, ← integral_const_mul]
      exact integral_congr_ae (h.pos.mono fun r hr ↦ (secant_term_norm x s hr hRH i).symm)
    exact (hasSum_integral_of_summable_integral_norm hi hg).congr_fun
      (fun i ↦ by unfold F; rw [integral_const_mul])

theorem Dilation.secant_bound (h : Dilation s ν) (hs : Side s) (hx : 1 < x)
    (hRH : RiemannHypothesis) (hi : Summable (mellinFee ν)) :
    2*π * ‖∫ r, secantSum x s r ∂ν‖ ≤ (√x+1) * ∑' i, mellinFee ν i := by
  have ht := (h.secants hs hx hRH).2
  rw [← le_div_iff₀' (by positivity : 0 < 2*π)]
  apply ht.norm_le_of_bounded ((hi.hasSum.mul_left (√x+1)).div_const (2*π))
  intro i
  rw [norm_mul,mellinFee]
  refine (mul_le_mul_of_nonneg_right (hs.secant_norm hx hRH i) (norm_nonneg _)).trans_eq ?_
  field_simp

end Prime

end MathPapers.OneSidedSmoothing
