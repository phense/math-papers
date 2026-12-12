module

public import EulerIdonealNumbers.Theta
public import EulerIdonealNumbers.Forms
public import TauCeti.NumberTheory.LSeries.Quadratic.Character

/-!
# Odd fundamental discriminants and real zeros

The two forms below account for the only exceptions to the convexity estimate.
The implication from a negative central value to a real zero is independent of GRH.
-/

@[expose] public section

namespace MathPapers.EulerIdonealNumbers.Central

open TauCeti TauCeti.BinaryQuadraticForm TauCeti.GlobalNumberFields TauCeti.Multiquadratic
open scoped ComplexOrder

noncomputable section

def ambiguous (q : ℕ) : Prop :=
  ∀ f ∈ primitiveReducedForms q, f.b = 0 ∨ f.a = f.b ∨ f.a = f.c

private theorem obstruction {q : ℕ} (a c : ℤ) (ha : 1 < a) (hc : a < c)
    (hq : (q : ℤ) = 4*a*c-1) (hne : q ≠ 0) : ¬ambiguous q := by
  intro h
  have hf : (⟨a,1,c⟩ : TauCeti.BinaryQuadraticForm ℤ) ∈ primitiveReducedForms q := by
    rw [mem_primitiveReducedForms hne]
    refine ⟨?_, ?_, ?_⟩
    · simp [discrim_def, discrim, hq]
    · simp only [isReducedForm_iff, abs_one]
      omega
    · simp [isPrimitive_iff, content_def, Int.gcd_eq_natAbs_gcd_natAbs]
  have := h _ hf
  dsimp at this
  omega

/-- The extra factor 4 in the Gaussian scale contributes a shift of -log(4)/4. -/
def oddTruncated (q : ℕ) := signs term (q.primeFactorsList.map coord) (-(2 * coord 2))

theorem odd_positive {q : ℕ} (hD : Int.IsFundamentalDiscr (-(q : ℤ)))
    (ho : q % 2 = 1) (hi : ambiguous q) (h : 3315 < q) :
    margin * 2^q.primeFactorsList.length < oddTruncated q := by
  obtain ⟨hm,hs⟩ := (Int.isFundamentalDiscr_iff_squarefree.mp hD).resolve_right (by omega)
  have hsq : Squarefree q := by simpa using Int.squarefree_natAbs.mpr hs
  have hp := ordered_factors hsq (by omega)
  have he := Nat.prod_primeFactorsList hsq.ne_zero
  have hx : q ≠ 3795 := by
    rintro rfl
    exact obstruction 13 73 (by decide) (by decide) (by decide) (by decide) hi
  have hy : q ≠ 3927 := by
    rintro rfl
    exact obstruction 2 491 (by decide) (by decide) (by decide) (by decide) hi
  have hpos := odd_field_positive _ hp.1 hp.2 (by omega) (by omega) (by omega) (by omega)
  have hl := margin_le_theta (q.primeFactorsList.map coord) (-(2 * coord 2))
  rw [List.length_map] at hl
  exact (lt_add_of_pos_left _ hpos).trans_le hl

/-- A negative value anywhere on the real interval forces a zero to its right. -/
theorem zero_of_negative {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hne : D ≠ 1)
    (s : ℝ) (h : letI := hD.neZero_natAbs
                 ((fundamentalDiscriminantCharCast ℂ _ hD).LFunction s).re < 0) :
    letI := hD.neZero_natAbs
    ∃ β ∈ Set.Ioo s 1, (fundamentalDiscriminantCharCast ℂ _ hD).LFunction β = 0 := by
  let := hD.neZero_natAbs
  have hχ : fundamentalDiscriminantCharCast ℂ _ hD ≠ 1 :=
    mt (fundamentalDiscriminantCharCast_eq_one_iff hD).mp hne
  by_contra! hn
  exact h.not_ge (DirichletCharacter.LFunction_nonneg_of_forall_ne_zero
    (fundamentalDiscriminantCharCast_isQuadratic hD) hχ hn).1

theorem zero_of_comparison (hc : Comparison) {n : ℕ} (hi : Idoneal n) (hn : ¬ Bounds n) :
    ∃ m : ℕ, 462 < m ∧ Idoneal m ∧ ∃ hD : Int.IsFundamentalDiscr (-4 * (m : ℤ)),
      letI := hD.neZero_natAbs
      ∃ β ∈ Set.Ioo (1/2 : ℝ) 1, (fundamentalDiscriminantCharCast ℂ _ hD).LFunction β = 0 := by
  obtain ⟨m,hm,hmi,hD,hpos⟩ := positive_of_counterexample hi hn
  refine ⟨m,hm,hmi,hD,zero_of_negative hD (by omega) _ ?_⟩
  have hneg : centralValue hD < 0 := by
    by_contra! h
    exact hpos.not_ge ((hc m hm hmi hD).trans
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) h))
  simpa [centralValue] using hneg

end
end MathPapers.EulerIdonealNumbers.Central
