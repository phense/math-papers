-- Modified in the Math Papers port to Lean 4.36. See vendor/openai-math/NOTICE.md.
module

public import OAI.LinearAlgebra.SpectralBooks.TriangleWidth
public import OAI.LinearAlgebra.SpectralBooks.WidthSphere
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public section

/-! # Gaussian and spherical forms of mean width -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal RealInnerProductSpace
section

open AffineBernstein
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "S" => sphere (0 : E) 1
local notation "σ₀" => Measure.toSphere (volume : Measure E)

-- The Gaussian Fourier integral gives the density directly in E.
private theorem gaussian_radial_density :
    ∃ a : ℝ, 0 < a ∧ stdGaussian E = (volume : Measure E).withDensity
      (fun x ↦ ENNReal.ofReal (a * Real.exp (-(1/2 : ℝ) * ‖x‖^2))) := by
  let Z := (Real.pi / (1/2 : ℝ)) ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hz : 0 < Z := by unfold Z; positivity
  let g (x : E) := Z⁻¹ * Real.exp (-(1/2 : ℝ) * ‖x‖^2)
  have hg (x : E) : 0 ≤ g x := by unfold g; positivity
  have hm : Measurable g := by unfold g; fun_prop
  have hi : ∫ x, g x = 1 := by
    unfold g
    rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num),
      inv_mul_cancel₀ hz.ne']
  have hf : Integrable g := by
    by_contra hn
    exact one_ne_zero (hi.symm.trans (integral_undef hn))
  have : IsFiniteMeasure ((volume : Measure E).withDensity (fun x ↦ ENNReal.ofReal (g x))) :=
    isFiniteMeasure_withDensity (by
      rw [← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall hg)]
      exact ENNReal.ofReal_ne_top)
  refine ⟨Z⁻¹, inv_pos.mpr hz, ?_⟩
  change stdGaussian E = (volume : Measure E).withDensity (fun x ↦ ENNReal.ofReal (g x))
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_stdGaussian, charFun_apply, integral_withDensity_eq_integral_toReal_smul
    hm.ennreal_ofReal (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  have he (x : E) : (ENNReal.ofReal (g x)).toReal •
      Complex.exp ((⟪x,t⟫ : ℂ) * Complex.I) =
      (Z:ℂ)⁻¹ * Complex.exp (-(1/2 : ℂ) * ‖x‖ ^ 2 + Complex.I * ⟪t,x⟫) := by
    rw [ENNReal.toReal_ofReal (hg _), Complex.real_smul, real_inner_comm x t, Complex.exp_add]
    unfold g
    push_cast
    ring
  simp_rw [he]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num)]
  have heZ : (Z:ℂ) = (Real.pi / (1/2 : ℂ)) ^ ((Module.finrank ℝ E : ℂ) / 2) := by
    unfold Z
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [← heZ, inv_mul_cancel_left₀ (by exact_mod_cast hz.ne' : (Z:ℂ) ≠ 0), Complex.I_sq]
  congr 1
  ring

private theorem exists_gaussian_factor (e : S) :
    ∃ k : ℝ, ∀ (f : E → ℝ) (_ : Measurable f)
      (_ : ∀ (r : ℝ), 0 < r → ∀ x, f (r • x) = r * f x),
      (∫ x, f x ∂stdGaussian E) = k * ∫ n : S, f n.1 ∂σ₀ := by
  have hne : (e : E) ≠ 0 := by
    intro h
    have he : ‖(e : E)‖ = 1 := by simp
    simp [h] at he
  let _ : Nontrivial E := ⟨_, _, hne⟩
  obtain ⟨a, ha, heq⟩ := gaussian_radial_density (E := E)
  let W (r : ℝ) := a * Real.exp (-(1/2 : ℝ) * r^2)
  let ν := Measure.volumeIoiPow (Module.finrank ℝ E - 1)
  let R := Set.Ioi (0 : ℝ)
  refine ⟨∫ r : R, W r * r ∂ν, fun f _ hscale ↦ ?_⟩
  have hw : Measurable (fun x : E ↦ W ‖x‖) := by unfold W; fun_prop
  rw [heq, integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  have hpos (x : E) : 0 ≤ W ‖x‖ := by unfold W; positivity
  simp only [ENNReal.toReal_ofReal (hpos _), smul_eq_mul]
  let g (x : E) := W ‖x‖ * f x
  have hφ := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.integral_comp
    (Homeomorph.measurableEmbedding _) (fun p ↦ g ((homeomorphUnitSphereProd E).symm p).1)
  have H : (∫ x, g x) = ∫ p : S × R, g (p.2.1 • p.1.1) ∂(σ₀).prod ν := by
    conv_lhs => rw [← restrict_compl_singleton (μ := (volume : Measure E)) 0,
      ← integral_subtype_comap (measurableSet_singleton _).compl g]
    simpa only [Function.comp_apply, Homeomorph.symm_apply_apply,
      homeomorphUnitSphereProd_symm_apply_coe] using hφ
  have hs (p : S × R) : g (p.2.1 • p.1.1) = f p.1.1 * (W p.2.1 * p.2.1) := by
    unfold g
    rw [hscale _ p.2.2, norm_smul, Real.norm_eq_abs, abs_of_pos p.2.2,
      mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
    ring
  change (∫ x, g x) = _
  rw [H]
  simp_rw [hs]
  rw [integral_prod_mul (fun n : S ↦ f n.1) (fun r : R ↦ W r * r), mul_comm]

/-- The normalized spherical integral agrees with the Gaussian width integral for
any measurable, positively homogeneous integrand of degree one. -/
theorem gaussian_integral_eq_widthSphereMeasure (e : S) (f : E → ℝ) (hf : Measurable f)
    (hscale : ∀ (r : ℝ), 0 < r → ∀ x, f (r • x) = r * f x) :
    Real.sqrt (2 * Real.pi) * (∫ x, f x ∂stdGaussian E) =
      ∫ n : S, f n.1 ∂widthSphereMeasure e := by
  classical
  obtain ⟨k, hk⟩ := exists_gaussian_factor e
  let seg (x : E) := max 0 ⟪x, (e : E)⟫
  have hseg : Real.sqrt (2 * Real.pi) * (∫ x, seg x ∂stdGaussian E) = 1 := by
    simpa only [meanWidth, support, Finset.sup'_insert (Finset.singleton_nonempty _),
      Finset.sup'_singleton, inner_zero_right, dist_zero_left, seg,
      mem_sphere_zero_iff_norm.mp e.prop] using meanWidth_pair (0 : E) (e : E)
  have hmoment := hk seg (measurable_const.max (by fun_prop)) (fun r hr x ↦ by
    simp [seg, real_inner_smul_left, mul_max_of_nonneg _ _ hr.le])
  change (∫ x, seg x ∂stdGaussian E) = k * segmentMoment e at hmoment
  rw [hmoment, ← mul_assoc] at hseg
  have hcal : Real.sqrt (2 * Real.pi) * k = (segmentMoment e)⁻¹ := by
    rw [← one_div, eq_div_iff (segmentMoment_pos e).ne']
    exact hseg
  rw [hk f hf hscale, ← mul_assoc, hcal, widthSphereMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (segmentMoment_pos e).le), smul_eq_mul]

/-- The two definitions of mean width in the flat diagonal law. -/
theorem meanWidth_eq_sphereIntegral (e : S) (T : Finset E) (hT : T.Nonempty) :
    meanWidth T hT = ∫ n : S, support T hT n.1 ∂widthSphereMeasure e := by
  apply gaussian_integral_eq_widthSphereMeasure
  · have heq : support T hT = T.sup' hT (fun x u ↦ ⟪u, x⟫) := by
      funext u
      exact (Finset.sup'_apply hT (fun (x u : E) ↦ ⟪u, x⟫) u).symm
    rw [heq]
    exact Finset.sup'_induction hT _ (p := fun f : E → ℝ ↦ Measurable f)
      (fun _ hg _ hh ↦ hg.max hh) (fun x _ ↦ by fun_prop)
  · intro r hr x
    unfold support
    simp only [real_inner_smul_left]
    exact (Finset.apply_sup'_eq_sup'_comp hT (r * ·)
      (fun b c ↦ mul_max_of_nonneg b c hr.le) (f := fun v ↦ ⟪x, v⟫)).symm

/-- The normal-cone increment on the unit sphere in the width-marginal formula. -/
theorem gaussian_normalConeIntegral_eq_sphereIntegral (e : S) (T : Finset E) (v : E) :
    Real.sqrt (2 * Real.pi) * (∫ w in normalConeAtZero T, max ⟪w, v⟫ 0 ∂stdGaussian E) =
      ∫ n : S in Subtype.val ⁻¹' normalConeAtZero T,
        max ⟪(n : E), v⟫ 0 ∂widthSphereMeasure e := by
  classical
  let C := normalConeAtZero T
  have hm : MeasurableSet C := measurableSet_normalConeAtZero T
  have hs (r : ℝ) (hr : 0 < r) (x : E) : r • x ∈ C ↔ x ∈ C := by
    change (∀ v ∈ T, ⟪r • x, v⟫ ≤ 0) ↔ (∀ v ∈ T, ⟪x, v⟫ ≤ 0)
    simp only [real_inner_smul_left, mul_nonpos_iff, hr.le, not_le_of_gt hr,
      true_and, false_and, or_false]
  have h := gaussian_integral_eq_widthSphereMeasure e
    (C.indicator fun w ↦ max ⟪w, v⟫ 0) ((by fun_prop : Measurable (fun w ↦ max ⟪w, v⟫ 0)).indicator hm)
    (fun r hr x ↦ by
      by_cases hx : x ∈ C
      · simp [Set.indicator_of_mem hx, Set.indicator_of_mem ((hs r hr x).2 hx),
          real_inner_smul_left, mul_max_of_nonneg _ _ hr.le]
      · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hs r hr x).1 hx)])
  rw [← integral_indicator hm, ← integral_indicator (hm.preimage measurable_subtype_coe)]
  exact h

/-- Translation adds a linear function to the support. Its Gaussian expectation vanishes. -/
theorem meanWidth_translate [DecidableEq E] (T : Finset E) (hT : T.Nonempty) (a : E) :
    meanWidth (T.image (· + a)) (hT.image _) = meanWidth T hT := by
  have heq (u : E) : support (T.image (· + a)) (hT.image _) u =
      support T hT u + ⟪u, a⟫ := by
    simp only [support, Finset.sup'_image, Function.comp_apply, inner_add_right,
      Finset.sup'_add]
  have hlin : (∫ u, ⟪u, a⟫ ∂stdGaussian E) = 0 := by
    simpa only [innerSL_apply_apply, real_inner_comm a] using
      integral_strongDual_stdGaussian (innerSL ℝ a)
  simp only [meanWidth, heq, integral_add (integrable_support T hT)
    ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const a), hlin, add_zero]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Embedding the sites linearly and isometrically preserves their mean width,
including when the ambient dimension increases. -/
theorem meanWidth_linearIsometry [DecidableEq F] (i : E →ₗᵢ[ℝ] F)
    (T : Finset E) (hT : T.Nonempty) :
    meanWidth (T.image i) (hT.image _) = meanWidth T hT := by
  let p := ContinuousLinearMap.adjoint i.toContinuousLinearMap
  have hmap : (stdGaussian F).map p = stdGaussian E := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply, integral_map p.continuous.aemeasurable (by fun_prop)]
    simp only [p, ContinuousLinearMap.adjoint_inner_left]
    change charFun (stdGaussian F) (i t) = charFun (stdGaussian E) t
    simp [charFun_stdGaussian]
  have heq (u : F) : support (T.image i) (hT.image _) u = support T hT (p u) := by
    simp only [support, Finset.sup'_image, Function.comp_apply, p,
      ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap]
  have h := integral_map p.continuous.aemeasurable
    (f := support T hT) (μ := stdGaussian F) (by
      rw [hmap]
      exact (integrable_support T hT).aestronglyMeasurable)
  rw [hmap] at h
  simp only [meanWidth, heq, h]

/-- The support-integral mean width is invariant under affine isometric embeddings. -/
theorem meanWidth_affineIsometry [DecidableEq F] (i : E →ᵃⁱ[ℝ] F)
    (T : Finset E) (hT : T.Nonempty) :
    meanWidth (T.image i) (hT.image _) = meanWidth T hT := by
  have heq : T.image i = (T.image i.linearIsometry).image (· + i 0) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x _
    simpa using i.map_vadd (0 : E) x
  rw [show meanWidth (T.image i) (hT.image _) =
      meanWidth ((T.image i.linearIsometry).image (· + i 0)) ((hT.image _).image _) by simp only [← heq],
    meanWidth_translate _ (hT.image _) _, meanWidth_linearIsometry i.linearIsometry T hT]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
