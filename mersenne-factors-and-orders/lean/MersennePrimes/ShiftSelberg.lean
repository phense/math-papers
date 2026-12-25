module

public import MersennePrimes.TranslateForms
public import PaperLib.NumberTheory.Sieve.TwoStepPrime
import Mathlib.Tactic

/-! A translated Selberg estimate with the denominator and remainder of the original forms. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

theorem translatedForms_upper {g : ℕ} (a b : Fin g → ℤ) (A : ℤ)
    (ha : ∀ i, a i ≠ 0) {y : ℝ} (hy : 0 ≤ y) {P z : ℕ}
    (hP : Squarefree P) (hpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < Int.linearFormSolutionCount g a b p)
    (hlt : ∀ p : ℕ, p.Prime → p ∣ P → Int.linearFormSolutionCount g a b p < p)
    (hz : 1 ≤ z) (hp : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ z) :
    (Int.linearFormsPrimeCount g a (translatedForms a b A) y:ℝ) ≤
      g*(z:ℝ) + (y/(Int.linearFormsBoundingSieve g a b y P hP hpos hlt).selbergSum z +
        ∑ d ∈ P.divisors.filter (fun d ↦ d ≤ z), ∑ e ∈ P.divisors.filter (fun e ↦ e ≤ z),
          (Int.linearFormSolutionCount g a b (d.lcm e):ℝ)) := by
  let c := translatedForms a b A
  have hh (p) : Int.linearFormSolutionCount g a c p = Int.linearFormSolutionCount g a b p :=
    translatedForms_solutions a b A p
  have h₁ : ∀ p : ℕ, p.Prime → p ∣ P → 0 < Int.linearFormSolutionCount g a c p := by
    intro p hq hh'
    rw [hh]
    exact hpos _ hq hh'
  have h₂ : ∀ p : ℕ, p.Prime → p ∣ P → Int.linearFormSolutionCount g a c p < p := by
    intro p hq hh'
    rw [hh]
    exact hlt _ hq hh'
  have he := same_selbergSum (s := Int.linearFormsBoundingSieve g a c y P hP h₁ h₂)
    (t := Int.linearFormsBoundingSieve g a b y P hP hpos hlt) rfl (translatedForms_nu a b A) z
  have h := Int.linearFormsSiftedCount_le_div_selbergSum_add g a c y P hP h₁ h₂ hz
  simp only [max_eq_left hy,he,hh] at h
  have hu := Nat.cast_le (α := ℝ) |>.mpr
    (Int.linearFormsPrimeCount_le_mul_add_siftedCount_of_dvd_le g (b := c) ha y hp)
  rw [Nat.cast_add,Nat.cast_mul] at hu
  exact hu.trans (add_le_add le_rfl h)

theorem translatedPair_upper {k : ℕ} (hk : 1 ≤ k) (r A : ℤ) {y : ℝ} (hy : 0 ≤ y)
    {z : ℕ} (hz : 1 ≤ z) :
    let a : Fin 2 → ℤ := Fin.cons 1 (fun _ ↦ (k:ℤ))
    let b : Fin 2 → ℤ := Fin.cons 0 (fun _ ↦ r)
    (Int.linearFormsPrimeCount 2 a (translatedForms a b A) y:ℝ) ≤
      2*z + (y/(BoundingSieve.twoStep k r y z).selbergSum z +
        (z:ℝ)^2*(1+log (2*(z:ℝ)))^3) := by
  intro a b
  have ha : ∀ i, a i ≠ 0 := by
    rw [Fin.forall_fin_two]
    exact ⟨one_ne_zero,Int.ofNat_ne_zero.mpr (by omega)⟩
  have hlim : ∀ p : ℕ, p.Prime → p ∣ Nat.twoStepSiftingProd k r z → p ≤ z := by
    intro p hp h
    rw [Nat.twoStepSiftingProd_def] at h
    obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
    have he := (Nat.prime_dvd_prime_iff_eq hp (mem_filter.mp hq).2.1).mp hpq
    exact he.le.trans (mem_Icc.mp (mem_filter.mp hq).1).2
  have hh := translatedForms_upper a b A ha hy (Nat.squarefree_twoStepSiftingProd k r z)
    (fun _ hp h ↦ Int.linearFormSolutionCount_two_pos_of_dvd hp h)
    (fun _ hp h ↦ Int.linearFormSolutionCount_two_lt_of_dvd hp h) hz hlim
  rw [Nat.cast_ofNat] at hh
  exact hh.trans (add_le_add le_rfl (add_le_add le_rfl (Int.sum_divisors_twoStepSiftingProd_lcm_le
    k r hz)))

end MersennePrimes
