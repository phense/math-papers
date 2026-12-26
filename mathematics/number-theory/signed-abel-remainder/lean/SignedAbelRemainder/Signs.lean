module

public import SignedAbelRemainder.Covariance
public import SignedAbelRemainder.Extrema

/-! # Active coordinates attain both signs with positive lower time share -/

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

lemma observable_nonzero (rh : RiemannHypothesis) {n : ℕ} (hn : 2 ≤ n) (ha : coeff n ≠ 0) :
    ∃ z, observable n z ≠ 0 := by
  by_contra! hz
  have hp := (variance_pos_iff rh hn).mpr ha
  rw [variance_eq_integral (observable_cont rh n).measurable.aemeasurable,centered rh hn] at hp
  simp [hz] at hp

theorem observable_signs (rh : RiemannHypothesis) {n : ℕ} (hn : 2 ≤ n) (ha : coeff n ≠ 0) :
    (∃ z, observable n z < 0) ∧ (∃ z, 0 < observable n z) := by
  obtain ⟨z,hz⟩ := observable_nonzero rh hn ha
  have hc := observable_cont rh n
  have hi := haar_integrable hc
  constructor
  · by_contra! h
    exact (centered rh hn).not_gt (integral_pos_of_integrable_nonneg_ne_zero hc hi h hz)
  · by_contra! h
    have he := integral_pos_of_integrable_nonneg_ne_zero hc.neg hi.neg
      (fun z ↦ neg_nonneg.mpr (h z)) (neg_ne_zero.mpr hz)
    simp only [Pi.neg_apply,integral_neg,centered rh hn,neg_zero,lt_self_iff_false] at he

theorem active_extrema (rh : RiemannHypothesis) {n : ℕ} (hn : 2 ≤ n) (ha : coeff n ≠ 0)
    {r : ℝ} (hr : 0 < r) (c : ℝ) :
    liminf (R r c n) atTop < 0 ∧ 0 < limsup (R r c n) atTop := by
  obtain ⟨⟨z,hz⟩,⟨w,hw⟩⟩ := observable_signs rh hn ha
  have he := profile_extrema rh hn hr c
  have hlo : observable n z ∈ range (observable n) := mem_range_self _
  have hhi : observable n w ∈ range (observable n) := mem_range_self _
  rw [he] at hlo hhi
  exact ⟨hlo.1.trans_lt hz,hw.trans_le hhi.2⟩

theorem active_returns (rh : RiemannHypothesis) {n : ℕ} (hn : 2 ≤ n) (ha : coeff n ≠ 0)
    {r : ℝ} (hr : 0 < r) (c : ℝ) :
    ∃ δ > 0, ∃ d > 0, ∀ᶠ U in atTop,
      d < timeShare (R r c n) (Iio (-δ)) U ∧ d < timeShare (R r c n) (Ioi δ) U := by
  obtain ⟨⟨z,hz⟩,⟨w,hw⟩⟩ := observable_signs rh hn ha
  let δ := min (-observable n z) (observable n w) / 2
  have hd : 0 < δ := half_pos (lt_min (neg_pos.mpr hz) hw)
  have hlo : observable n z < -δ := by
    have := min_le_left (-observable n z) (observable n w)
    unfold δ
    linarith
  have hhi : δ < observable n w := by
    have := min_le_right (-observable n z) (observable n w)
    unfold δ
    linarith
  have h := positive_share (observable_cont rh n) (fun _ hu ↦ R_cont rh r c n hu)
    (observable_approx rh hn hr c)
  obtain ⟨a,ha',he⟩ := h z (Iio_mem_nhds hlo)
  obtain ⟨a',ha'',he'⟩ := h w (Ioi_mem_nhds hhi)
  refine ⟨δ,hd,min a a',lt_min ha' ha'',?_⟩
  filter_upwards [he,he'] with U hU hU'
  exact ⟨(min_le_left _ _).trans_lt hU,(min_le_right _ _).trans_lt hU'⟩

end
end MathPapers.SignedAbel
