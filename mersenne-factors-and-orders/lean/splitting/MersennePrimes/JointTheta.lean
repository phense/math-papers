import ArtinPrimitiveRoots.Splitting.Analytic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
namespace MersennePrimes
open scoped Classical NumberField
open NumberField IsDedekindDomain ArtinPrimitiveRoots.Splitting ArtinPrimitiveRoots.Ext.SplittingInputs

/-!
A uniform two-sided smoothed estimate before sieving the prime exponent.
The constants can depend on the fixed test function and strip width.
-/

set_option maxHeartbeats 800000 in
theorem jointTheta (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (f : ℝ → ℝ) (hf : IsSmoothPositiveTestFunction f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type*) [Field K] [NumberField K]
      (_ : ∀ s : ℂ, 1 - δ < s.re → s ≠ 1 →
        meromorphicOrderAt (dedekindZetaSharp K) s ≤ 0)
      (x : ℝ), 2 ≤ x →
      |primeIdealTheta K f x - x * (mellinTransform f 1).re| ≤
        C * Real.rpow x (1 - δ) *
          (Real.log (absoluteDiscriminant K) + Module.finrank ℚ K) := by
  obtain ⟨Ce, hCe, he⟩ := spl_explicit_formula f hf
  obtain ⟨Cz, hCz, hz⟩ := spl_zero_sum f hf δ hδ hδ'
  refine ⟨2 * Cz + Ce, by positivity, ?_⟩
  intro K _ _ hzero x hx
  obtain ⟨R, _, hformula, hR⟩ := he K x hx
  obtain ⟨hs, hb, hr⟩ := hz K hzero x hx
  let W := Real.log (absoluteDiscriminant K) + (Module.finrank ℚ K : ℝ)
  let Z : ℂ → ℂ := fun ρ => if ρ ∈ nontrivialZeros K then
      (zeroMultiplicity K ρ : ℂ) * Complex.cpow (x : ℂ) ρ * mellinTransform f ρ else 0
  let T : ℂ := ((InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K - 1 : ℕ) : ℂ) *
    mellinTransform f 0
  have hn : (fun ρ => ‖Z ρ‖) = fun ρ : ℂ => if ρ ∈ nontrivialZeros K then
      (zeroMultiplicity K ρ : ℝ) * ‖Complex.cpow (x : ℂ) ρ * mellinTransform f ρ‖ else 0 := by
    funext ρ
    by_cases h : ρ ∈ nontrivialZeros K
    · simp [Z, h]
      ring
    · simp [Z, h]
  rw [← hn] at hs hb
  have hZ : ‖∑' ρ : ℂ, Z ρ‖ ≤ Cz * Real.rpow x (1 - δ) * W :=
    (norm_tsum_le_tsum_norm hs).trans hb
  have hx1 : 1 ≤ x := by linarith
  have hw : 1 ≤ absoluteDiscriminant K := by
    have h : 1 ≤ (NumberField.discr K).natAbs :=
      Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
    have hc : ((NumberField.discr K).natAbs : ℝ) = absoluteDiscriminant K := by
      simp [absoluteDiscriminant, Nat.cast_natAbs]
    rw [← hc]
    exact_mod_cast h
  have hd : (Module.finrank ℚ K : ℝ) ≤ W := le_add_of_nonneg_left (Real.log_nonneg hw)
  have hW : 0 ≤ W := (Nat.cast_nonneg _).trans hd
  have ht : ‖T‖ ≤ Cz * Real.rpow x (1 - δ) * W := by
    have ht₀ : ‖T‖ ≤ Cz * (Module.finrank ℚ K : ℝ) := by
      simpa only [T, norm_mul, Complex.norm_natCast] using hr
    refine ht₀.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hd.trans (le_mul_of_one_le_left hW
        (Real.one_le_rpow hx1 (by linarith : 0 ≤ 1 - δ)))) hCz.le
  have htail : ‖R‖ ≤ Ce * Real.rpow x (1 - δ) * W :=
    hR.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) hCe.le) hW)
  have heq : (primeIdealTheta K f x : ℂ) - (x : ℂ) * mellinTransform f 1 =
      R - T - ∑' ρ : ℂ, Z ρ := by
    rw [hformula]
    dsimp only [T, Z]
    abel
  have hc := Complex.abs_re_le_norm ((primeIdealTheta K f x : ℂ) -
    (x : ℂ) * mellinTransform f 1)
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hc
  refine hc.trans ?_
  rw [heq]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add htail ht) hZ).trans ?_
  change _ ≤ (2 * Cz + Ce) * Real.rpow x (1 - δ) * W
  exact le_of_eq (by ring)

end MersennePrimes
