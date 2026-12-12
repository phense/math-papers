module

public import EulerIdonealNumbers.Hecke
import all EulerIdonealNumbers.Hecke
import all EulerIdonealNumbers.Fold
import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassMellin
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A real zero close to one for a small class number

Keep only the unit ideal in the first half of the folded integral.
A supporting line for the logarithm gives an integrable exponential minorant.
-/

public section

namespace MathPapers.EulerIdonealNumbers.Central

open TauCeti.GlobalNumberFields TauCeti.LFunctions MeasureTheory Set NumberField TauCeti.Multiquadratic Complex
open scoped Real nonZeroDivisors

noncomputable section

private theorem unit_term (K : Type) [Field K] [NumberField K] (b : ℝ)
    {x : ℝ} (hx : 0 < x) :
    2 * Real.exp (-(rate b) * x) ≤ (traceSum K b x).re := by
  have h := (summable_weight (K := K) b _ (Real.sqrt_pos.mpr hx)).le_tsum 1
    (fun _ _ ↦ (Real.exp_pos _).le)
  simp only [traceSum,mul_re,ofReal_re,im_ofNat,re_ofNat,zero_mul,sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ h
  simp only [weight, OneMemClass.coe_one, map_one, Nat.cast_one, mul_one, div_pow,
    Real.sq_sqrt hx.le, rate]
  exact le_of_eq (congrArg Real.exp (by ring))

private theorem folded_lower (K : Type) [Field K] [NumberField K] (b : ℝ)
    (P : WeakFEPair ℂ) (hk : P.k = 1) (he : P.ε = 1) (hg : P.g = P.f) (hc : P.g₀ = P.f₀)
    (ha : (fun x ↦ P.f x - P.f₀) =ᵐ[volume.restrict (Ioi 0)] traceSum K b)
    {a c t : ℝ} (ha' : a < 0)
    (h : ∀ x : ℝ, 1 < x → c + a*x ≤ Real.log x * (t-1) - rate b * x) :
    2 * Real.exp (c+a) / (-a) ≤ (P.Λ₀ t).re := by
  let f (s x : ℝ) := (x : ℂ) ^ ((s:ℂ)-1) • tailOne P.f_modif x
  have hi (s : ℝ) : Integrable (f s) (volume.restrict (Ioi 0)) := tail_converges P s
  have hr (s : ℝ) : (mellin (tailOne P.f_modif) s).re =
      ∫ x in Ioi (0:ℝ), (f s x).re := (integral_re (hi s)).symm
  have hir (s : ℝ) : Integrable (fun x ↦ (f s x).re) (volume.restrict (Ioi 0)) := (hi s).re
  let g (x : ℝ) := 2 * Real.exp c * Real.exp (a*x)
  have hg' : IntegrableOn g (Ioi 1) := (integrableOn_exp_mul_Ioi ha' 1).const_mul _
  have gi : IntegrableOn ((Ioi (1:ℝ)).indicator g) (Ioi 0) := by
    rw [integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
      inter_eq_left.mpr (Ioi_subset_Ioi zero_le_one)]
    exact hg'
  have ge : (∫ x in Ioi (0:ℝ), (Ioi (1:ℝ)).indicator g x) = 2 * Real.exp (c+a) / (-a) := by
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]
    unfold g
    rw [integral_const_mul, integral_exp_mul_Ioi ha', mul_one, Real.exp_add]
    ring
  rw [← ge, folded P hk he hg hc, ← ofReal_one, ← ofReal_sub, add_re, hr, hr,
    ← integral_add (hir _) (hir _)]
  apply integral_mono_ae gi ((hir _).add (hir _))
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ha] with x hx hxP
  have hx' : 0 < x := hx
  have hf (s : ℝ) : (f s x).re = x ^ (s-1) * (tailOne P.f_modif x).re := by
    simp only [f,smul_eq_mul,← ofReal_one,← ofReal_sub,← ofReal_cpow hx'.le,re_ofReal_mul]
  simp only [Pi.add_apply, hf]
  by_cases h1 : 1 < x
  · simp only [tailOne, indicator_of_mem (show x ∈ Ioi (1:ℝ) from h1)]
    rw [show P.f_modif x = P.f x - P.f₀ by simp [WeakFEPair.f_modif,h1,not_lt.mpr h1.le],
      show P.f x - P.f₀ = traceSum K b x from hxP]
    have hu := unit_term K b hx'
    have hp : 0 ≤ (traceSum K b x).re := le_trans (by positivity) hu
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ x ^ (t-1)))
    have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h x h1)) (by norm_num : (0:ℝ) ≤ 2)
    rw [Real.exp_add, sub_eq_add_neg, Real.exp_add, ← neg_mul] at hh
    rw [Real.rpow_def_of_pos hx']
    unfold g
    linarith only [hh]
  · simp [tailOne,h1]

private theorem minorant {y x t : ℝ} (hy : 100 ≤ y) (hx : 1 < x)
    (ht : 19/20 ≤ t) (ht1 : t < 1) (hl : (1-t) * Real.log y ≤ 1/16) :
    -1/16 + (-(13/2)/y)*x ≤ Real.log x * (t-1) - (2*π/y)*x := by
  have hp : 0 < y := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < x/y from div_pos (by linarith) hp)
  rw [Real.log_div (by linarith) hp.ne'] at h
  have hh : (1-t) * (Real.log x - Real.log y) ≤ (1-t) * (x/y) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hc : (1-t + 2*π) * (x/y) ≤ (13/2) * (x/y) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) (div_nonneg (by linarith) hp.le)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
  linarith only [hh,hl,hc]

variable {q : ℕ} [NeZero q]

/-- A nonnegative value close to one forces a large class number. -/
theorem class_lower_of_sign (hd : Int.IsFundamentalDiscr (-(q:ℤ))) (hq : 10^4 ≤ q)
    {t : ℝ} (ht : 19/20 ≤ t) (ht1 : t < 1) (hl : (1-t) * Real.log q ≤ 1/8)
    (hs : 0 ≤ realValue hd t) : (1-t) * Real.sqrt q / 4 < classCount hd := by
  have hK : Module.finrank ℚ (Quad q) = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hdisc : discr (Quad q) = -(q:ℤ) := QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hd
  have := complex_field hd
  have hg : (pair (Quad q)).g = (pair (Quad q)).f := by
    simp [pair, rayClassFEPair, PrimitiveRayClassCharacter.inv_one]
  have hc : (pair (Quad q)).g₀ = (pair (Quad q)).f₀ := by
    rw [pair, rayClassFEPair_f₀, rayClassFEPair_g₀, PrimitiveRayClassCharacter.inv_one]
  have he : (pair (Quad q)).ε = 1 := by simp [pair,rayClassRootNumber_one]
  have hu := completed_nonpos (by omega) hd (by linarith) ht1 hs
  have hy : 100 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast hq
  have hp : 0 < Real.sqrt q := by linarith
  have hh := folded_lower _ _ (pair (Quad q)) rfl he hg hc (trace_ae hK hdisc (by omega))
    (a := -(13/2)/Real.sqrt q) (c := -1/16) (t := t) (by exact div_neg_of_neg_of_pos (by norm_num) hp)
    (by
      rw [rate_base (by omega)]
      apply fun x hx ↦ minorant hy hx ht ht1 ?_
      rw [Real.log_sqrt (by positivity)]
      linarith)
  rw [polar _ rfl he hc, constant_eq (by omega) hd, natCast_re] at hh
  have ht0 : 0 < t := by linarith
  have h1 : 0 < 1-t := by linarith
  have he' : 87/100 < Real.exp (-1/16 + -(13/2)/Real.sqrt q) := by
    have hr : -(13/200) ≤ -(13/2)/Real.sqrt q := (le_div_iff₀ hp).mpr (by linarith)
    linarith [Real.add_one_le_exp (-1/16 + -(13/2)/Real.sqrt q)]
  have hw : 1/4 < t * (2 * Real.exp (-1/16 + -(13/2)/Real.sqrt q)) / (13/2) := by
    nlinarith
  apply lt_of_lt_of_le (b := t * (2 * Real.exp (-1/16 + -(13/2)/Real.sqrt q)) / (13/2) *
    ((1-t)*Real.sqrt q))
  · rw [div_eq_inv_mul]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  have hh' := hh.trans (add_le_add_left (add_le_add_left hu _) _)
  rw [neg_div (Real.sqrt q) (13/2:ℝ), neg_neg, div_div_eq_mul_div] at hh'
  field_simp at hh' ⊢
  linarith only [hh']

/-- For a sufficiently small class number, the interval has length 4h/√q. -/
theorem zero_near_one (hd : Int.IsFundamentalDiscr (-(q:ℤ))) (hq : 10^4 ≤ q)
    (hh : 32 * classCount hd * Real.log q ≤ Real.sqrt q) :
    letI := hd.neZero_natAbs
    ∃ β ∈ Ioo (1 - 4 * classCount hd / Real.sqrt q) 1,
      (fundamentalDiscriminantCharCast ℂ _ hd).LFunction β = 0 := by
  have hp : 0 < Real.sqrt q := by positivity
  have hc : 0 < (classCount hd : ℝ) := by
    exact_mod_cast (show 0 < classCount hd from Nat.card_pos)
  have hl : 5/2 ≤ Real.log q := by
    have h : Real.log (2^4) ≤ Real.log q := Real.log_le_log (by norm_num : (0:ℝ) < 2^4)
      (by exact_mod_cast (by omega : 2^4 ≤ q))
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  let t := 1 - 4 * (classCount hd : ℝ) / Real.sqrt q
  have ht1 : t < 1 := sub_lt_self _ (by positivity)
  have ht : 19/20 ≤ t := by
    unfold t
    rw [le_sub_comm, div_le_iff₀ hp]
    nlinarith
  have hlog : (1-t) * Real.log q ≤ 1/8 := by
    rw [show 1-t = 4 * classCount hd / Real.sqrt q by unfold t; ring, div_mul_eq_mul_div,
      div_le_iff₀ hp]
    linarith
  apply zero_of_negative hd (by omega) t
  change realValue hd t < 0
  by_contra! h
  have he := class_lower_of_sign hd hq ht ht1 hlog h
  rw [show 1-t = 4 * classCount hd / Real.sqrt q by unfold t; ring, div_mul_cancel₀ _ hp.ne'] at he
  linarith

end
end MathPapers.EulerIdonealNumbers.Central
