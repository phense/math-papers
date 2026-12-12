module

public import EulerIdonealNumbers.Fields
public import EulerIdonealNumbers.Moment
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.AmbiguousClassNumber

/-!
# Genus theory for the maximal order of discriminant -q

We transfer the square-one hypothesis from the Picard group of the order to
the field class group. Tau Ceti counts the two-torsion using ramified primes.
-/

@[expose] public section

namespace MathPapers.EulerIdonealNumbers.Central

open TauCeti TauCeti.Multiquadratic TauCeti.GlobalNumberFields NumberField

noncomputable section

def classCount {q : ℕ} [NeZero q] (hD : Int.IsFundamentalDiscr (-(q : ℤ))) : ℕ :=
  Nat.card (Pic (QuadraticOrder.numberFieldOrder (-(q : ℤ)) hD.emod_four_eq_zero_or_one))

theorem genus_count {q : ℕ} [NeZero q] (hD : Int.IsFundamentalDiscr (-(q : ℤ)))
    (hi : ambiguous q) : classCount hD = 2 ^ (q.primeFactors.card - 1) := by
  have hm := (QuadraticOrder.numberFieldOrder_eq_maximal_iff _ hD.emod_four_eq_zero_or_one).mpr hD
  have hd := QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hD
  have he := (BinaryQuadraticForm.forall_pic_sq_eq_one_iff_forall_mem_primitiveReducedForms
    q hD.emod_four_eq_zero_or_one).mpr hi
  unfold classCount
  rw [hm] at he ⊢
  let e := maximalOrderPicEquiv (QuadraticAlgebra ℚ (Int.cast (-(q : ℤ)) : ℚ) 0)
  have hall (x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (Int.cast (-(q : ℤ)) : ℚ) 0))) : x ^ 2 = 1 := by
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [← map_pow, he, map_one]
  obtain ⟨θ,d,hmin,hgen,hsf⟩ := NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top
    (show Module.finrank ℚ (QuadraticAlgebra ℚ (Int.cast (-(q : ℤ)) : ℚ) 0) = 2 from QuadraticAlgebra.finrank_eq_two _ _)
  have hneg : d < 0 := by
    have hh := (discr_eq_fundamentalDiscriminant hmin hgen hsf).symm.trans hd
    rw [fundamentalDiscriminant_def] at hh
    split at hh <;> have := NeZero.pos q <;> omega
  have hp : ramifiedPrimes (QuadraticAlgebra ℚ (Int.cast (-(q : ℤ)) : ℚ) 0) = (q.primeFactors : Set ℕ) := by
    ext p
    rw [Finset.mem_coe, Nat.mem_primeFactors]
    by_cases h : p.Prime
    · rw [mem_ramifiedPrimes_iff_dvd_discr h, hd, dvd_neg, Int.natCast_dvd_natCast]
      simp [h, NeZero.ne q]
    · exact iff_of_false (fun hx ↦ h (prime_of_mem_ramifiedPrimes hx)) (fun hx ↦ h hx.1)
  rw [Nat.card_congr e.toEquiv, ← Nat.card_congr (Equiv.subtypeUnivEquiv hall),
    natCard_classGroup_sq_eq_one_eq_two_pow hmin hgen hsf hneg, hp, Set.ncard_coe_finset]

/-- Number of coordinates in the even-discriminant sum, including the prime 2. -/
theorem even_genus_count {m : ℕ} [NeZero (4*m)]
    (hD : Int.IsFundamentalDiscr (-((4*m : ℕ) : ℤ))) (hi : Idoneal m) :
    classCount hD = 2 ^ (if m % 2 = 0 then m / 2 else m).primeFactorsList.length := by
  rw [genus_count hD ((idoneal_iff_ambiguous hi.1).mp hi)]
  have hs : Squarefree m := by
    rw [show -((4*m : ℕ) : ℤ) = 4 * (-(m : ℤ)) by push_cast; ring,
      Int.isFundamentalDiscr_four_mul] at hD
    simpa using Int.squarefree_natAbs.mpr hD.1
  let r := if m % 2 = 0 then m / 2 else m
  have hr : r ∣ m := by unfold r; split <;> [exact Nat.div_dvd_of_dvd (by omega); exact dvd_refl _]
  have hs' := hs.squarefree_of_dvd hr
  have ho : ¬2 ∣ r := by
    unfold r
    split
    · intro he
      have h := hs 2 (show 2*2 ∣ m by omega)
      norm_num at h
    · omega
  have hmem : 2 ∉ r.primeFactors := fun h ↦ ho (Nat.dvd_of_mem_primeFactors h)
  have hfac : (4*m).primeFactors = insert 2 r.primeFactors := by
    have h2 : (4 : ℕ).primeFactors = {2} := by
      rw [show (4:ℕ) = 2^2 by decide, Nat.primeFactors_pow _ (by decide), Nat.prime_two.primeFactors]
    rw [Nat.primeFactors_mul (by decide) hs.ne_zero, h2]
    by_cases he : m % 2 = 0
    · have hmr : m = 2*r := by simp only [r, ite_eq_left he]; omega
      rw [hmr, Nat.primeFactors_mul (by decide) hs'.ne_zero, Nat.prime_two.primeFactors]
      ext; simp
    · simp [r, he]
  rw [hfac, Finset.card_insert_of_notMem hmem, Nat.add_sub_cancel]
  exact congrArg (fun n : ℕ ↦ 2^n) (List.toFinset_card_of_nodup hs'.nodup_primeFactorsList)

end
end MathPapers.EulerIdonealNumbers.Central
