module

public import EulerIdonealNumbers.Fold
import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassMellin
import all TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
import PaperLib.NumberTheory.ClassFieldHecke.ArtinLFunction
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
import PaperLib.Analysis.MellinTransform.Strip
import PaperLib.NumberTheory.LSeries.DirichletEta.LandauPositivity
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The central ideal identity

We identify the kernel of the trivial ray class character by uniqueness
of the Mellin transform on Re s = 2. This avoids choosing bases for ideal
lattices and transferring Poisson summation between different embeddings.
-/

public section

namespace MathPapers.EulerIdonealNumbers.Central

open MeasureTheory Set NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields
  TauCeti.LFunctions TauCeti.Multiquadratic PaperLib.LSeries Complex
open scoped Real
noncomputable section

private abbrev pair (K : Type) [Field K] [NumberField K] :=
  rayClassFEPair (1 : PrimitiveRayClassCharacter K)

private theorem rate_base {q : ℕ} (hq : 0 < q) :
    rate (base q) = (2 * π) / Real.sqrt q := by
  have hb : (Real.exp (base q))^2 = Real.sqrt q / 2 := by
    rw [← Real.exp_nat_mul, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
    unfold base coord
    push_cast
    rw [show 2 * (Real.log q / 4 - 2 * (Real.log 2 / 4)) =
      Real.log q * (1/2) - Real.log 2 by ring, Real.exp_sub, Real.exp_log (by norm_num)]
  rw [rate,hb,div_div_eq_mul_div,mul_comm]

private theorem normalize {q : ℕ} (hq : 0 < q) (s : ℂ) :
    (q:ℂ) ^ (s/2) * Gammaℂ s = 2 * Gamma s / (rate (base q) : ℂ) ^ s := by
  have he := rate_base hq
  have hp := cpow_mul_ofReal_nonneg (Nat.cast_nonneg (α := ℝ) q) (1/2) s
  rw [← Real.sqrt_eq_rpow] at hp
  push_cast at hp
  rw [show 1/2*s = s/2 by ring] at hp
  rw [hp, Gammaℂ_def, he, ofReal_div, div_cpow_ofReal_nonneg (by positivity) (by positivity),
    ofReal_mul, ofReal_ofNat, cpow_neg, div_div_eq_mul_div]
  ring

variable {K : Type} [Field K] [NumberField K] {q : ℕ}

private theorem completed_eq (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K]
    (hd : discr K = -(q : ℤ)) (hq : 0 < q) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    (pair K).Λ s = 2 * Gamma s / (rate (base q) : ℂ)^s * dedekindZetaC K s := by
  let χ : PrimitiveRayClassCharacter K := 1
  have hc : nrComplexPlaces K = 1 := by
    have := IsTotallyComplex.finrank (K := K)
    omega
  have hp : (rayClassLFunctionData χ).polarOrder s = 0 := by
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    simp [χ, Ne.symm hs0, Ne.symm hs1]
  have hl : heckeLFunctionC (1 : RayClassCharacter (Modulus.one K)) = dedekindZetaC K := by
    rw [heckeLFunctionC_def, dedekindZetaC_def, RayClassCharacter.toUnitaryIdealWeight_one_modulus_one,
      TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one]
    congr 1
    funext z
    exact (TauCeti.dedekindZeta_eq_LSeries_normCoeff_one K z).symm
  have h := HasMeromorphicContinuation.completed_eq_mul_lFunction
    (rayClassLFunctionData_hasMeromorphicContinuation χ) hp
    (rayClassLFunctionData_gammaFactor_ne_zero χ hs)
  rw [rayClassLFunctionData_completed, rayClassLFunctionData_conductor,
    rayClassLFunctionData_gammaFactor, rayClassLFunctionData_lFunction_eq_heckeLFunctionC,
    show χ = 1 from rfl, PrimitiveRayClassCharacter.character_one, hl,
    PrimitiveRayClassCharacter.conductor_one, hd, IsTotallyComplex.nrRealPlaces_eq_zero, hc] at h
  rw [← normalize hq]
  simpa [pair] using h

private theorem trace_ae (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K]
    (hd : discr K = -(q : ℤ)) (hq : 0 < q) :
    (fun x ↦ (pair K).f x - (pair K).f₀) =ᵐ[volume.restrict (Ioi 0)] traceSum K (base q) := by
  apply ae_eq_of_mellin_vertical_eq (σ := 2)
    ((pair K).hasMellin (by norm_num [pair])).1
    (by simpa using traceSum_converges K (base q))
  intro y
  let s := ((2:ℝ):ℂ) + y * I
  have hs : 1 < s.re := by simp [s]
  have hn : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  rw [((pair K).hasMellin (s := s) hs).2, completed_eq hK hd hq (zero_lt_one.trans hs) hn,
    dedekindZetaC_eq_dedekindZeta hs, mellin_traceSum K _ hs]

private theorem half_factor (b : ℝ) :
    2 * Gamma (1/2) / (rate b : ℂ) ^ (1/2:ℂ) = 2 * (Real.exp b : ℂ) := by
  have hp (x : ℝ) (hx : 0 ≤ x) : (x:ℂ) ^ (1/2:ℂ) = ↑(Real.sqrt x) := by
    rw [Real.sqrt_eq_rpow,ofReal_cpow hx]; push_cast; rfl
  rw [Gamma_one_half_eq, hp _ Real.pi_pos.le, hp _ (by unfold rate; positivity), rate,
    Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq (Real.exp_pos b).le, ofReal_div]
  have hh : (↑(Real.sqrt π) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  field_simp

private theorem constant_eq [NeZero q] (hq : 4 < q) (hd : Int.IsFundamentalDiscr (-(q:ℤ)))
    [IsTotallyComplex (Quad q)] : (pair (Quad q)).f₀ = classCount hd := by
  have hK : Module.finrank ℚ (Quad q) = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hc : nrComplexPlaces (Quad q) = 1 := by
    have := IsTotallyComplex.finrank (K := Quad q)
    omega
  have hdisc : discr (Quad q) = -(q:ℤ) := QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hd
  have htor : NumberField.Units.torsionOrder (Quad q) = 2 := by
    rw [TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two hK,hdisc]
    split_ifs <;> omega
  have hcard : Nat.card (RayClassGroup (Modulus.one (Quad q))) = classCount hd := by
    unfold classCount
    rw [(TauCeti.QuadraticOrder.numberFieldOrder_eq_maximal_iff _ _).mpr hd]
    exact Nat.card_congr (oneEquivClassGroup.trans (maximalOrderPicEquiv (Quad q)).symm).toEquiv
  rw [pair,rayClassFEPair_f₀,rayClassKernelConst_def,ite_eq_left rfl,
    IsTotallyComplex.nrRealPlaces_eq_zero,hc,
    NumberField.Units.regulator_eq_one_of_isTotallyComplex_of_finrank_eq_two _ hK,htor,hcard]
  push_cast
  norm_num
  ring

@[expose] def realValue {q : ℕ} (hd : Int.IsFundamentalDiscr (-(q:ℤ))) (t : ℝ) : ℝ :=
  letI := hd.neZero_natAbs
  ((fundamentalDiscriminantCharCast ℂ _ hd).LFunction t).re

private theorem complex_field [NeZero q] (hd : Int.IsFundamentalDiscr (-(q:ℤ))) :
    IsTotallyComplex (Quad q) := by
  have hK : Module.finrank ℚ (Quad q) = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hdisc : discr (Quad q) = -(q:ℤ) := QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hd
  obtain ⟨θ,d,hmin,hgen,hsf⟩ := NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  apply NumberField.isTotallyComplex_of_minpoly_eq_X_sq_sub_C_of_neg hmin
  rw [discr_eq_fundamentalDiscriminant hmin hgen hsf, fundamentalDiscriminant_def] at hdisc
  have := NeZero.pos q
  split at hdisc <;> omega

private theorem zeta_re [NeZero q] (hd : Int.IsFundamentalDiscr (-(q:ℤ)))
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    (dedekindZetaC (Quad q) (t:ℂ)).re = (riemannZeta (t:ℂ)).re * realValue hd t := by
  have hK : Module.finrank ℚ (Quad q) = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hdisc : discr (Quad q) = -(q:ℤ) := QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hd
  have hc {D E : ℤ} (he : D = E) (hd : Int.IsFundamentalDiscr D)
      (hf : Int.IsFundamentalDiscr E) :
      (letI := hd.neZero_natAbs
       (fundamentalDiscriminantCharCast ℂ _ hd).LFunction (t:ℂ)) =
      (letI := hf.neZero_natAbs
       (fundamentalDiscriminantCharCast ℂ _ hf).LFunction (t:ℂ)) := by subst E; rfl
  rw [dedekindZetaC_eq_riemannZeta_mul_LFunction hK (by simpa using ht1.ne), mul_re,
    (PaperLib.DirichletEta.riemannZeta_ofReal_neg ht ht1).1, zero_mul, sub_zero]
  exact congrArg (fun z : ℂ ↦ (riemannZeta (t:ℂ)).re * z.re)
    (hc hdisc (isFundamentalDiscr_discr hK) hd)

private theorem half_re [NeZero q] (hq : 4 < q) (hd : Int.IsFundamentalDiscr (-(q:ℤ))) :
    ((pair (Quad q)).Λ (1/2)).re =
      2 * (Real.exp (base q) * (riemannZeta (1/2)).re * value hd) := by
  have hK : Module.finrank ℚ (Quad q) = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hdisc : discr (Quad q) = -(q:ℤ) := QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hd
  have := complex_field hd
  have hz := zeta_re hd (t := 1/2) (by norm_num) (by norm_num)
  simp only [realValue, ofReal_div, ofReal_one, ofReal_ofNat] at hz
  rw [completed_eq hK hdisc (by omega) (by norm_num) (by norm_num), half_factor]
  simp only [mul_re,mul_im,ofReal_re,ofReal_im,re_ofNat,im_ofNat,zero_mul,mul_zero,
    sub_zero,add_zero,hz,value]
  ring

/-- The normalized central identity, with no hypothesis on zeros or the class group. -/
theorem ideal_identity : IdealIdentity := by
  intro q hq0 hq hd
  have hK : Module.finrank ℚ (Quad q) = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hdisc : discr (Quad q) = -(q:ℤ) := QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hd
  have := complex_field hd
  have hg : (pair (Quad q)).g = (pair (Quad q)).f := by
    simp [pair, rayClassFEPair, PrimitiveRayClassCharacter.inv_one]
  have hc : (pair (Quad q)).g₀ = (pair (Quad q)).f₀ := by
    rw [pair, rayClassFEPair_f₀, rayClassFEPair_g₀, PrimitiveRayClassCharacter.inv_one]
  have h := folded_trace _ _ (pair (Quad q)) rfl (by simp [pair,rayClassRootNumber_one]) hg hc
    (trace_ae hK hdisc (by omega))
  rw [constant_eq hq hd] at h
  have hr := congrArg Complex.re h
  rw [half_re hq hd] at hr
  simp only [mul_re,sub_re,ofReal_re,ofReal_im,natCast_re,natCast_im,re_ofNat,im_ofNat,
    mul_zero,sub_zero] at hr
  linarith only [hr]

private theorem polar (P : WeakFEPair ℂ) (hk : P.k = 1) (he : P.ε = 1) (hc : P.g₀ = P.f₀)
    (t : ℝ) : (P.Λ₀ t).re = (P.Λ t).re + 1/t * P.f₀.re + 1/(1-t) * P.f₀.re := by
  rw [WeakFEPair.Λ₀_eq, hk, he, hc, ofReal_one, smul_eq_mul, smul_eq_mul, ← ofReal_one,
    ← ofReal_sub, ← ofReal_div, ← ofReal_div, add_re, add_re, re_ofReal_mul, re_ofReal_mul]

private theorem completed_nonpos [NeZero q] (hq : 4 < q) (hd : Int.IsFundamentalDiscr (-(q : ℤ)))
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (hs : 0 ≤ realValue hd t) :
    ((pair (Quad q)).Λ t).re ≤ 0 := by
  have hK : Module.finrank ℚ (Quad q) = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hdisc : discr (Quad q) = -(q:ℤ) := QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hd
  have := complex_field hd
  have hr : 0 < rate (base q) := by unfold rate; positivity
  rw [completed_eq hK hdisc (by omega) ht (by simpa using ht1.ne), Gamma_ofReal,
    ← ofReal_cpow hr.le, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_div, re_ofReal_mul,
    zeta_re hd ht ht1]
  have := Real.Gamma_pos_of_pos ht
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonpos_of_nonneg (PaperLib.DirichletEta.riemannZeta_ofReal_neg ht ht1).2.le hs)

/-- The extra polar mass available when the sign is known at t. -/
theorem center_of_sign_at [NeZero q] (hq : 4 < q) (hd : Int.IsFundamentalDiscr (-(q : ℤ)))
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (hs : 0 ≤ realValue hd t) :
    2 * (Real.exp (base q) * (riemannZeta (1/2)).re * value hd) ≤
      (1/t + 1/(1-t) - 4) * classCount hd := by
  have hK : Module.finrank ℚ (Quad q) = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hdisc : discr (Quad q) = -(q:ℤ) := QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hd
  have := complex_field hd
  have hg : (pair (Quad q)).g = (pair (Quad q)).f := by
    simp [pair, rayClassFEPair, PrimitiveRayClassCharacter.inv_one]
  have hc : (pair (Quad q)).g₀ = (pair (Quad q)).f₀ := by
    rw [pair, rayClassFEPair_f₀, rayClassFEPair_g₀, PrimitiveRayClassCharacter.inv_one]
  have he : (pair (Quad q)).ε = 1 := by simp [pair,rayClassRootNumber_one]
  have hu := completed_nonpos hq hd ht ht1 hs
  have hl := center_min _ _ (pair (Quad q)) rfl he hg hc (trace_ae hK hdisc (by omega)) t
  have hp := polar (pair (Quad q)) rfl he hc (1/2)
  rw [ofReal_div, ofReal_one, ofReal_ofNat, half_re hq hd] at hp
  rw [hp, polar _ rfl he hc, constant_eq hq hd, natCast_re] at hl
  linarith only [hl, hu]

/-- At 53/100 the loss relative to the central polar term is 9/2491. -/
theorem center_of_sign [NeZero q] (hq : 4 < q) (hd : Int.IsFundamentalDiscr (-(q : ℤ)))
    (hs : 0 ≤ realValue hd (53/100)) :
    Real.exp (base q) * (riemannZeta (1/2)).re * value hd ≤ margin * (2 * classCount hd) := by
  have hl := center_of_sign_at hq hd (by norm_num) (by norm_num) hs
  unfold margin
  linarith only [hl, Nat.cast_nonneg (α := ℝ) (classCount hd)]

end
end MathPapers.EulerIdonealNumbers.Central
