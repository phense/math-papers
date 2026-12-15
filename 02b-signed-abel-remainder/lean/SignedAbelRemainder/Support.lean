module

public import SignedAbelRemainder.Joint
public import Mathlib.MeasureTheory.Measure.Support

/-! # Support, return frequencies and joint cluster values -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] {F : K → E} {X : ℝ → E}

theorem law_support [MeasurableSpace E] [BorelSpace E] (hc : Continuous F) :
    (law F).support = range F := by
  rw [Measure.support_eq_forall_isOpen]
  ext x
  constructor
  · intro hx
    by_contra hn
    have ho := (isCompact_range hc).isClosed.isOpen_compl
    have h := hx _ hn ho
    rw [law,Measure.map_apply hc.measurable ho.measurableSet] at h
    simp at h
  · rintro ⟨z,rfl⟩ W hz ho
    rw [law,Measure.map_apply hc.measurable ho.measurableSet]
    exact (ho.preimage hc).measure_pos haarK ⟨z,hz⟩

def timeShare (X : ℝ → E) (W : Set E) (U : ℝ) : ℝ :=
  (U-b)⁻¹ * volume.real (X ⁻¹' W ∩ Ioc b U)

omit [NormedAddCommGroup E] in
lemma mean_le_share {W : Set E} {g : E → ℝ} (h1 : ∀ y, g y ≤ 1) (h0 : ∀ y ∉ W, g y = 0)
    {U : ℝ} (hu : b < U) (hi : IntervalIntegrable (g ∘ X) volume b U) :
    timeMean (g ∘ X) U ≤ timeShare X W U := by
  have hint : Integrable (g ∘ X) (volume.restrict (Ioc b U)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).mp hi
  rw [timeMean,smul_eq_mul,intervalIntegral.integral_of_le hu.le,timeShare]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sub_nonneg.mpr hu.le))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := X ⁻¹' W) (f := g ∘ X)
    (fun u ↦ h0 (X u))]
  refine (integral_mono hint.restrict (integrable_const (1:ℝ)) (fun u ↦ h1 (X u))).trans ?_
  rw [setIntegral_const,smul_eq_mul,mul_one,Measure.real,Measure.real,
    Measure.restrict_apply' measurableSet_Ioc]

/-- Every neighborhood of a point in the compact image has positive lower time share. -/
theorem positive_share (hc : Continuous F)
    (hx : ∀ U ≥ b, ContinuousOn X (Icc b U))
    (ht : Tendsto (fun u ↦ X u - F (orbit u)) atTop (𝓝 0))
    (z : K) {W : Set E} (hw : W ∈ 𝓝 (F z)) :
    ∃ c > 0, ∀ᶠ U in atTop, c < timeShare X W U := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hw
  let g (y : E) := max (1 - dist y (F z) / ε) 0
  have hg : Continuous g := by unfold g; fun_prop
  have h0 (y : E) (hy : y ∉ W) : g y = 0 := by
    have h : ε ≤ dist y (F z) := le_of_not_gt (fun h ↦ hy (he h))
    exact max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hε).mpr (by simpa)))
  have h1 (y : E) : g y ≤ 1 :=
    max_le (sub_le_self _ (div_nonneg dist_nonneg hε.le)) zero_le_one
  have hp : 0 < ∫ y, g (F y) ∂haarK :=
    integral_pos_of_integrable_nonneg_ne_zero (x := z) (hg.comp hc)
      (haar_integrable (hg.comp hc)) (fun _ ↦ le_max_right _ _) (by simp [g])
  refine ⟨_,half_pos hp,?_⟩
  filter_upwards [eventually_gt_atTop b,(perturbed_mean hc hx ht hg).eventually
    (lt_mem_nhds (half_lt_self hp))] with U hU h
  exact h.trans_le (mean_le_share h1 h0 hU
    ((hg.comp_continuousOn (hx U hU.le)).intervalIntegrable_of_Icc hU.le))

omit [NormedAddCommGroup E] in
lemma share_frequently {W : Set E} {c : ℝ} (hc : 0 < c)
    (he : ∀ᶠ U in atTop, c < timeShare X W U) : ∃ᶠ u in atTop, X u ∈ W := by
  intro hn
  obtain ⟨V,hV⟩ := eventually_atTop.1 hn
  have h : Tendsto (fun U ↦ (U-b)⁻¹ * volume.real (Ioc b V)) atTop (𝓝 0) := by
    simpa using inv_length_zero.mul_const (volume.real (Ioc b V))
  obtain ⟨U,hU,hg,hl⟩ := ((eventually_gt_atTop b).and
    (he.and (h.eventually (gt_mem_nhds hc)))).exists
  have hs : X ⁻¹' W ∩ Ioc b U ⊆ Ioc b V :=
    fun u hu ↦ ⟨hu.2.1,le_of_not_gt (fun h ↦ hV u h.le hu.1)⟩
  exact hl.not_ge (hg.le.trans (mul_le_mul_of_nonneg_left
    (measureReal_mono hs (by simp [Real.volume_Ioc])) (inv_nonneg.mpr (sub_nonneg.mpr hU.le))))

theorem cluster_iff (hc : Continuous F)
    (hx : ∀ U ≥ b, ContinuousOn X (Icc b U))
    (ht : Tendsto (fun u ↦ X u - F (orbit u)) atTop (𝓝 0)) (x : E) :
    MapClusterPt x atTop X ↔ x ∈ range F := by
  constructor
  · intro h
    obtain ⟨ψ,hψ,hp⟩ := h.exists_seq_tendsto
    have hl := hψ.sub (ht.comp hp)
    simp only [Function.comp_def,sub_sub_cancel,sub_zero] at hl
    exact (isCompact_range hc).isClosed.mem_of_tendsto hl
      (Eventually.of_forall fun _ ↦ mem_range_self _)
  · rintro ⟨z,rfl⟩
    refine mapClusterPt_iff_frequently.mpr fun W hw ↦ ?_
    obtain ⟨_,hp,he⟩ := positive_share hc hx ht z hw
    exact share_frequently hp he

variable {ι : Type*} [Fintype ι] {n : ι → ℕ} {r : ι → ℝ}

theorem joint_support (rh : RiemannHypothesis) (n : ι → ℕ) :
    (law (vector n)).support = range (vector n) ∧
    IsCompact (range (vector n)) ∧ IsConnected (range (vector n)) :=
  ⟨law_support (vector_cont rh _),isCompact_range (vector_cont rh _),
    isConnected_range (vector_cont rh _)⟩

theorem joint_clusters (rh : RiemannHypothesis) (hn : ∀ i, 2 ≤ n i)
    (hr : ∀ i, 0 < r i) (c x : ι → ℝ) :
    MapClusterPt x atTop (path n r c) ↔ x ∈ (law (vector n)).support := by
  rw [(joint_support rh n).1]
  exact cluster_iff (vector_cont rh _) (path_cont rh _ _ _) (path_approx rh hn hr c) _

theorem joint_returns (rh : RiemannHypothesis) (hn : ∀ i, 2 ≤ n i)
    (hr : ∀ i, 0 < r i) (c : ι → ℝ) {x : ι → ℝ} (hx : x ∈ (law (vector n)).support)
    {W : Set (ι → ℝ)} (hw : W ∈ 𝓝 x) :
    ∃ d > 0, ∀ᶠ U in atTop, d < timeShare (path n r c) W U := by
  rw [(joint_support rh n).1] at hx
  obtain ⟨z,rfl⟩ := hx
  exact positive_share (vector_cont rh _) (path_cont rh _ _ _) (path_approx rh hn hr c) z hw
end
end MathPapers.SignedAbel
