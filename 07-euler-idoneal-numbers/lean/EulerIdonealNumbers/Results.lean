module

public import EulerIdonealNumbers.Hecke
import PaperLib.NumberTheory.LSeries.DirichletEta.LandauPositivity

/-!
# Principal genera, one class per genus, and Euler's upper bounds

The sign condition is local to the discriminant. A violation forces a
real zero strictly to the right of 53/100. No finite list is imported.
-/

@[expose] public section

namespace MathPapers.EulerIdonealNumbers.Central

open Real TauCeti.Multiquadratic
noncomputable section

theorem comparison : Comparison := comparison_of_identity ideal_identity

/-- The polar term and the central value together bound the second moment.
No assumption on the zeros or on the ideal classes enters this inequality. -/
theorem principal_genus_with_value {q : ℕ} [NeZero q] (hq : 4 < q)
    (hd : Int.IsFundamentalDiscr (-(q : ℤ))) :
    gain (max (√(variance ((radical q).primeFactorsList.map coord)) -
      (coord (radical q) - base q)) 0) ≤
      (2 * classCount hd + exp (base q) * (riemannZeta (1/2)).re * value hd) /
        2^q.primeFactors.card :=
  principal_genus_of_identity ideal_identity hq hd

theorem principal_genus {q : ℕ} [NeZero q] (hq : 4 < q)
    (hd : Int.IsFundamentalDiscr (-(q : ℤ))) (hz : 0 ≤ value hd) :
    gain (max (√(variance ((radical q).primeFactorsList.map coord)) -
      (coord (radical q) - base q)) 0) ≤ 2 * classCount hd / 2^q.primeFactors.card :=
  (principal_genus_with_value hq hd).trans
    (div_le_div_of_nonneg_right (add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
        PaperLib.DirichletEta.riemannZeta_half_re_neg.le) hz)) (by positivity))

def FieldBounds (q : ℕ) : Prop :=
  (q % 2 = 1 → q ≤ 3315) ∧ (q % 4 = 0 → q ≤ 5460) ∧ (q % 8 = 0 → q ≤ 1848)

theorem field_bound {q : ℕ} [NeZero q] (hd : Int.IsFundamentalDiscr (-(q : ℤ)))
    (hi : ambiguous q) (hs : 0 ≤ value hd ∨ 0 ≤ realValue hd (53/100)) : FieldBounds q := by
  by_cases hq : 4 < q
  · apply field_bound_of_margin ideal_identity hd hi
    rcases hs with hs | hs
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
        PaperLib.DirichletEta.riemannZeta_half_re_neg.le) hs).trans (by unfold margin; positivity)
    exact center_of_sign hq hd hs
  unfold FieldBounds
  omega

theorem field_zero {q : ℕ} [NeZero q] (hd : Int.IsFundamentalDiscr (-(q : ℤ)))
    (hi : ambiguous q) (hn : ¬ FieldBounds q) :
    letI := hd.neZero_natAbs
    ∃ β ∈ Set.Ioo (53/100 : ℝ) 1, (fundamentalDiscriminantCharCast ℂ _ hd).LFunction β = 0 := by
  apply zero_of_negative hd (by omega)
  exact lt_of_not_ge fun h ↦ hn (field_bound hd hi (Or.inr h))

theorem sharp_bounds (h : CentralSign) {n : ℕ} (hi : Idoneal n) : Bounds n :=
  sharp_bounds_of_comparison h comparison hi

theorem exclusion (h : GeneralizedRiemannHypothesis) {n : ℕ} (hn : 1848 < n) : ¬Idoneal n :=
  fun hi ↦ hn.not_ge (sharp_bounds (centralSign_of_grh h) hi).1

private theorem violating_field {n : ℕ} (hi : Idoneal n) (hn : ¬ Bounds n) :
    ∃ m : ℕ, 462 < m ∧ Idoneal m ∧ (n = m ∨ n = 4*m) ∧
      Int.IsFundamentalDiscr (-((4*m : ℕ) : ℤ)) ∧
        ¬FieldBounds (4*m) := by
  unfold Bounds at hn
  obtain ⟨m,hm,hmi,hs,hmod⟩ := hi.reduce (by omega) (by omega)
  have : NeZero (4*m) := ⟨by omega⟩
  have hd : Int.IsFundamentalDiscr (-((4*m : ℕ) : ℤ)) := by
    rw [show -((4*m : ℕ) : ℤ) = 4 * (-(m:ℤ)) by push_cast; ring, Int.isFundamentalDiscr_four_mul]
    exact ⟨Int.squarefree_natAbs.mp (by simpa using hs), by omega⟩
  refine ⟨m, hm, hmi, by omega, hd, ?_⟩
  unfold FieldBounds
  omega

/-- The choice of evaluation point may depend on the discriminant. -/
theorem sharp_bounds_of_sign (h : ∀ m : ℕ, 462 < m →
    ∀ hd : Int.IsFundamentalDiscr (-((4*m : ℕ) : ℤ)),
      0 ≤ value hd ∨ 0 ≤ realValue hd (53/100)) {n : ℕ} (hi : Idoneal n) : Bounds n := by
  by_contra hn
  obtain ⟨m,hm,hmi,_,hd,hbad⟩ := violating_field hi hn
  have : NeZero (4*m) := ⟨by omega⟩
  exact hbad (field_bound hd ((idoneal_iff_ambiguous hmi.1).mp hmi) (h m hm hd))

theorem zero_of_counterexample {n : ℕ} (hi : Idoneal n) (hn : ¬ Bounds n) :
    ∃ m : ℕ, 462 < m ∧ Idoneal m ∧ (n = m ∨ n = 4*m) ∧
      ∃ hd : Int.IsFundamentalDiscr (-((4*m : ℕ) : ℤ)),
        letI := hd.neZero_natAbs
        ∃ β ∈ Set.Ioo (53/100 : ℝ) 1, (fundamentalDiscriminantCharCast ℂ _ hd).LFunction β = 0 := by
  obtain ⟨m,hm,hmi,he,hd,hbad⟩ := violating_field hi hn
  have : NeZero (4*m) := ⟨by omega⟩
  exact ⟨m,hm,hmi,he,hd,field_zero hd ((idoneal_iff_ambiguous hmi.1).mp hmi) hbad⟩

end
end MathPapers.EulerIdonealNumbers.Central
