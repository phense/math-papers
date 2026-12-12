module

public import EulerIdonealNumbers.Factors
public import EulerIdonealNumbers.Descent
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.RealTheta
public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Ramified ideal contributions at the central point

The argument uses the theta comparison for the whole ideal sum as an explicit
hypothesis. The proof of this comparison is in the manuscript. The arithmetic
reduction is proved by reflection in Descent. No range verification is imported.
-/

@[expose] public section

namespace MathPapers.EulerIdonealNumbers.Central

open Real Set MeasureTheory TauCeti.Multiquadratic
open scoped ComplexOrder

noncomputable section

/-- Twice the truncated contribution of one squarefree ramified divisor, less one. -/
def term (z : ℝ) : ℝ :=
  2 * (∫ u in (1:ℝ)..exp (max z 0), (jacobiTheta₃ ((u / exp z)^2) - 1)) - 1

theorem kernel_le_term (z : ℝ) : kernel z ≤ term z := by
  rcases le_total z 0 with hz | hz
  · simp [kernel, poly, term, max_eq_right hz]
  rw [term, max_eq_left hz]
  have hb : 1 ≤ exp z := one_le_exp_iff.mpr hz
  have hp (u : ℝ) (hu : u ∈ Icc 1 (exp z)) : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
  have hc : ContinuousOn (fun u : ℝ ↦ exp z * (1/u)) (Icc 1 (exp z)) :=
    continuousOn_const.mul (continuousOn_const.div continuousOn_id (fun u hu ↦ (hp u hu).ne'))
  have ht : ContinuousOn (fun u : ℝ ↦ jacobiTheta₃ ((u / exp z)^2)) (Icc 1 (exp z)) :=
    contDiffOn_jacobiTheta₃.continuousOn.comp
      ((continuous_id.div_const (exp z)).pow 2).continuousOn
      (fun u hu ↦ show 0 < (u / exp z)^2 from pow_pos (div_pos (hp u hu) (exp_pos z)) _)
  have he : (∫ u in (1:ℝ)..exp z, exp z * (1/u) - 1) ≤
      ∫ u in (1:ℝ)..exp z, jacobiTheta₃ ((u / exp z)^2) - 1 := by
    apply intervalIntegral.integral_mono_on hb
      (ContinuousOn.intervalIntegrable_of_Icc hb (hc.sub continuousOn_const))
      (ContinuousOn.intervalIntegrable_of_Icc hb (ht.sub continuousOn_const))
    intro u hu
    have hu' := hp u hu
    have hpos : 0 < exp z / u := by positivity
    simp only [Pi.sub_apply]
    rw [show (u/exp z)^2 = 1/(exp z/u)^2 by field_simp, jacobiTheta₃_inv (by positivity),
      Real.sqrt_sq hpos.le, ← mul_div_assoc, mul_one]
    exact sub_le_sub (le_mul_of_one_le_right hpos.le
      (one_lt_jacobiTheta₃ (by positivity)).le) le_rfl
  have hn : (0:ℝ) ∉ uIcc 1 (exp z) := by
    rw [uIcc_of_le hb]
    exact fun h ↦ (hp 0 h).false
  rw [intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable_of_Icc hb hc)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_one_div hn,
    div_one, Real.log_exp, intervalIntegral.integral_const, smul_eq_mul] at he
  linarith [kernel_le_exp hz]

/-- The arithmetic inequality follows from the truncated theta sum. -/
theorem score_le_theta (ps : List ℕ) (t : ℝ) :
    score ps t ≤ signs term (coord 2 :: ps.map coord) t := by
  suffices ∀ xs : List ℝ, ∀ u, signs kernel xs u ≤ signs term xs u from this _ _
  intro xs
  induction xs with
  | nil => exact kernel_le_term
  | cons a xs ih => exact fun u ↦ add_le_add (ih (u+a)) (ih (u-a))

/-- Real part of the central value at the fundamental discriminant -4m. -/
def centralValue {m : ℕ} (hD : Int.IsFundamentalDiscr (-4 * (m : ℤ))) : ℝ :=
  letI := hD.neZero_natAbs
  ((fundamentalDiscriminantCharCast ℂ _ hD).LFunction (1/2)).re

def CentralSign : Prop :=
  ∀ m : ℕ, 462 < m → ∀ hD : Int.IsFundamentalDiscr (-4 * (m : ℤ)), 0 ≤ centralValue hD

theorem centralSign_of_grh (h : GeneralizedRiemannHypothesis) : CentralSign := by
  intro m _ hD
  have := hD.neZero_natAbs
  have hne : fundamentalDiscriminantCharCast ℂ _ hD ≠ 1 :=
    mt (fundamentalDiscriminantCharCast_eq_one_iff hD).mp (by omega)
  exact ((h.dirichlet _).LFunction_nonneg_half_of_isQuadratic
    (fundamentalDiscriminantCharCast_isQuadratic hD) hne).1

/-- The factor list omits the ramified prime 2. -/
def Ordered (ps : List ℕ) : Prop :=
  ps.Pairwise (· < ·) ∧ ∀ p ∈ ps, 3 ≤ p ∧ p.Prime

private theorem ordered_factors {m : ℕ} (hm : Squarefree m) (ho : ¬2 ∣ m) :
    Ordered m.primeFactorsList := by
  refine ⟨((Nat.primeFactorsList_sorted m).sortedLT_of_nodup
    hm.nodup_primeFactorsList).pairwise, ?_⟩
  intro p hp
  have hh := Nat.prime_of_mem_primeFactorsList hp
  have hn : p ≠ 2 := by rintro rfl; exact ho (Nat.dvd_of_mem_primeFactorsList hp)
  exact ⟨by have := hh.two_le; omega, hh⟩

/-- Sum over the ramified divisors, using a sign for each prime of the radical. -/
def truncated (m : ℕ) : ℝ :=
  let r := if m % 2 = 0 then m / 2 else m
  let t := if m % 2 = 0 then 0 else -coord 2
  signs term (coord 2 :: r.primeFactorsList.map coord) t

def Bounds (n : ℕ) : Prop :=
  n ≤ 1848 ∧ (n % 2 = 1 → n ≤ 1365) ∧ (n % 4 = 2 → n ≤ 462)

/-- Every violation forces a strictly positive truncated theta sum. This
implication uses neither the comparison theorem nor any hypothesis on zeros. -/
theorem positive_of_counterexample {n : ℕ} (hi : Idoneal n) (hn : ¬ Bounds n) :
    ∃ m : ℕ, 462 < m ∧ Idoneal m ∧ Int.IsFundamentalDiscr (-4 * (m : ℤ)) ∧
      0 < truncated m := by
  unfold Bounds at hn
  obtain ⟨m, hm, hi', hs, hmod⟩ := hi.reduce (by omega) (by omega)
  refine ⟨m, hm, hi', ?_, ?_⟩
  · rw [show -4 * (m:ℤ) = 4 * (-(m:ℤ)) by ring, Int.isFundamentalDiscr_four_mul]
    exact ⟨Int.squarefree_natAbs.mp (by simpa using hs), by omega⟩
  by_contra! h
  rcases hmod with ho | he
  · have hp := ordered_factors hs (by omega)
    simp only [truncated, ite_eq_right (show ¬m % 2 = 0 by omega)] at h
    have := odd_bound _ hp.1 hp.2 ((score_le_theta _ _).trans h)
    rw [Nat.prod_primeFactorsList hs.ne_zero] at this
    omega
  · have hs' : Squarefree (m / 2) := hs.squarefree_of_dvd ⟨2, by omega⟩
    have hp := ordered_factors hs' (by omega)
    have heq := Nat.prod_primeFactorsList hs'.ne_zero
    have hm' : m = 2 * (m / 2).primeFactorsList.prod := by rw [heq]; omega
    simp only [truncated, ite_eq_left (show m % 2 = 0 by omega)] at h
    have := even_bound _ hp.1 hp.2 (hm' ▸ hi') ((score_le_theta _ _).trans h)
    omega

/-- The comparison proved in the manuscript by genus theory and the ideal theta
identity. It is an explicit hypothesis, independent of any sign condition. -/
def Comparison : Prop :=
  ∀ m : ℕ, 462 < m → Idoneal m → ∀ hD : Int.IsFundamentalDiscr (-4 * (m : ℤ)),
    truncated m ≤ -|(m : ℝ) ^ (1 / 4 : ℝ) * (riemannZeta (1/2)).re| * centralValue hD

theorem sharp_bounds (h : CentralSign) (hc : Comparison) {n : ℕ} (hi : Idoneal n) :
    Bounds n := by
  by_contra hn
  obtain ⟨m,hm,hmi,hD,hpos⟩ := positive_of_counterexample hi hn
  exact hpos.not_ge ((hc m hm hmi hD).trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (h m hm hD)))

theorem exclusion (h : GeneralizedRiemannHypothesis) (hc : Comparison)
    {n : ℕ} (hn : 1848 < n) : ¬ Idoneal n :=
  fun hi ↦ hn.not_ge (sharp_bounds (centralSign_of_grh h) hc hi).1

end
end MathPapers.EulerIdonealNumbers.Central
