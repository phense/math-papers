module

public import EulerIdonealNumbers.Criterion
public import PaperLib.NumberTheory.BinaryQuadraticForm.Ambiguous

/-!
# Idoneal numbers and quadratic orders

The order has discriminant `-4n`, including when the discriminant is not fundamental.
-/

public section

open TauCeti TauCeti.BinaryQuadraticForm TauCeti.GlobalNumberFields

namespace MathPapers.EulerIdonealNumbers

theorem idoneal_iff_ambiguous {n : ℕ} (hn : 0 < n) :
    Idoneal n ↔ ∀ f ∈ primitiveReducedForms (4 * n), f.b = 0 ∨ f.a = f.b ∨ f.a = f.c := by
  have hn' : 4 * n ≠ 0 := by omega
  constructor
  · intro hi f hf
    obtain ⟨hd, ⟨hba, hac, hs⟩, hg⟩ := (mem_primitiveReducedForms hn').mp hf
    rw [discrim_def, discrim] at hd
    by_contra! h
    have hl : |f.b| < f.a := by
      refine lt_of_le_of_ne hba fun he ↦ h.2.1 ?_
      exact he.symm.trans (abs_of_nonneg (hs (.inl he)))
    have he : Even f.b := by
      apply (Int.even_pow.mp (show Even (f.b ^ 2) from ?_)).1
      rw [even_iff_two_dvd]
      push_cast at hd
      exact ⟨2 * f.a * f.c - 2 * n, by linarith⟩
    obtain ⟨d, hd'⟩ := he
    have hb : f.b.natAbs = 2 * d.natAbs := by
      rw [hd', ← two_mul, Int.natAbs_mul]; rfl
    rw [← Int.natCast_natAbs] at hl
    refine hi.2 f.a.toNat d.natAbs f.c.toNat ⟨by omega, by omega, by omega, ?_, ?_⟩
    · have ha : 0 ≤ f.a := by omega
      have hc : 0 ≤ f.c := by omega
      rw [hd'] at hd
      push_cast at hd
      apply (Nat.cast_injective (R := ℤ))
      rw [Int.natCast_mul, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hc,
        Int.natCast_add, Int.natAbs_mul_self]
      linarith
    · simp only [isPrimitive_iff, content_def, Int.gcd_eq_natAbs_gcd_natAbs,
        Int.natAbs_natCast, hb, show f.a.natAbs = f.a.toNat by omega,
        show f.c.natAbs = f.c.toNat by omega] at hg
      exact hg
  · refine fun hall ↦ ⟨hn, ?_⟩
    rintro a b c ⟨hb, ha, hc, he, hg⟩
    have hf : (⟨a, ↑(2 * b : ℕ), c⟩ : TauCeti.BinaryQuadraticForm ℤ) ∈
        primitiveReducedForms (4 * n) := by
      rw [mem_primitiveReducedForms hn']
      refine ⟨?_, ?_, ?_⟩
      · simp only [discrim_def, discrim]
        have he' := congrArg (Nat.cast : ℕ → ℤ) he
        push_cast at he' ⊢
        linarith
      · simp only [isReducedForm_iff, abs_of_nonneg (Int.natCast_nonneg _)]
        omega
      · simpa only [isPrimitive_iff, content_def, Int.gcd_eq_natAbs_gcd_natAbs,
          Int.natAbs_natCast] using hg
    have hx := hall _ hf
    dsimp at hx
    omega

local instance (n : ℕ) [NeZero n] : Fact (¬ IsSquare (-(n : ℚ))) :=
  ⟨not_isSquare_of_neg (neg_lt_zero.mpr (Nat.cast_pos.mpr (NeZero.pos n)))⟩

theorem idoneal_iff_pic (n : ℕ) [NeZero n] :
    Idoneal n ↔ ∀ x : Pic (QuadraticOrder.numberFieldOrder (-(↑(4 * n : ℕ) : ℤ))
      (Or.inl (by omega))), x ^ 2 = 1 := by
  rw [idoneal_iff_ambiguous (NeZero.pos n),
    forall_pic_sq_eq_one_iff_forall_mem_primitiveReducedForms]

end MathPapers.EulerIdonealNumbers
