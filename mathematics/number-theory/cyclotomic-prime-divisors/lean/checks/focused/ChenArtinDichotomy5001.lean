module

public import checks.focused.ChenAurifeuilleanP2
import PaperLib.NumberTheory.Sieve.CompositeConductorBV
import PaperLib.NumberTheory.Sieve.FullBombieriVinogradov
import PaperLib.NumberTheory.Sieve.ProgressionAsymptotic
import Mathlib.Tactic

/-!
# Breaking Strictly Past `X ^ (1 / 2)` for `ω(m) ≤ 2` and Aurifeuillean `ω(m) ≤ 3`
# & Pointwise Quantitative Artin-vs-Cyclotomic Dichotomies

Removes the narrow balanced-semiprime band `B₂(5001 / 10000)` via a 2-prime bilinear
Bombieri–Vinogradov switching bound (reusing the verified `u = 8` `LinearSieveBarrier`
unchanged, with rational net margin `> 1 / 500`, and zero imprimitive character corrections
since `Q = ⌊X^(4995/10000)⌋₊ < L = ⌊X^(4999/10000) / (8 (log X)^3)⌋₊`), proving strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `chen_index2_artin_or_mersenne_composite_5001`: for every large `X`, **either** at least
   `c * X / (log X)^2` primes `q ≤ X` (`q ≡ 7 (mod 8)`) satisfy `factorOrder q = (q - 1) / 2`
   (Index-2 Artin for base 2), **or** at least `c * X^(5001/10000) / (log X)^2` distinct prime
   exponents `X^(5001/10000) < p ≤ X` satisfy `2 ≤ ω(2^p - 1)`.
2. `chen_cyclotomic_p2_gt_sqrt`: unconditionally, at least `c * X^(5001/10000) / (log X)^2`
   distinct normalized cyclotomic values `primitiveValue m` with `0 < m < X`, `Odd m`,
   `Squarefree m`, `ω(m) ≤ 2`, `X^(5001/10000) < m` satisfy `2 ≤ ω(primitiveValue m)`.
3. `chen_full_artin_or_auri_composite_5001`: for every large `X`, **either** at least
   `c * X / (log X)^2` primes `q ≤ X` (`q ≡ 5 (mod 32)`) satisfy `factorOrder q = q - 1`
   and `3 ≤ ω(Φ_{q-1}(2))`, **or** at least `c * X^(5001/10000) / (log X)^2`
   distinct prime exponents `X^(5001/10000) / 4 < p ≤ X` satisfy `3 ≤ ω(Φ_{4p}(2))`.
4. `chen_aurifeuillean_p2_gt_sqrt`: unconditionally, at least `c * X^(5001/10000) / (log X)^2`
   distinct normalized cyclotomic values `primitiveValue m` with `0 < m < X`, `m % 8 = 4`,
   `ω(m) ≤ 3`, `X^(5001/10000) < m` satisfy `3 ≤ ω(primitiveValue m)`.
-/

public section
noncomputable section

namespace MersennePrimes.ChenArtinDichotomy5001

open Real Finset Filter MersennePrimes MersennePrimes.LinearSieve MersennePrimes.ChenSwitching
open MersennePrimes.ChenCyclotomicP2 MersennePrimes.ChenAurifeuilleanP2 MersennePrimes.Goldfeld
open scoped Classical Topology DirichletCharacter

/-! ### 1. Generic Coprime-Set Discrepancy & Zero-Imprimitive Conductor Reduction -/

/-- Count of elements in `S` congruent to `a` modulo `q`. -/
@[expose] def setModCount (S : Finset ℕ) (q a : ℕ) : ℕ :=
  (S.filter fun n ↦ n % q = a % q).card

/-- Maximum reduced-residue discrepancy of `S` modulo `q`. -/
@[expose] def setDiscrepancy (S : Finset ℕ) (q : ℕ) : ℝ :=
  ((((Finset.range q).filter (·.Coprime q)).sup fun a : ℕ ↦
    Real.toNNReal |(setModCount S q a : ℝ) - (S.card : ℝ) / (q.totient : ℝ)| : NNReal) : ℝ)

lemma setDiscrepancy_nonneg (S : Finset ℕ) (q : ℕ) : 0 ≤ setDiscrepancy S q :=
  NNReal.coe_nonneg _

lemma abs_setModCount_sub_le_discrepancy {S : Finset ℕ} {q a : ℕ} (hq : 1 ≤ q)
    (hcop : a.Coprime q) :
    |(setModCount S q a : ℝ) - (S.card : ℝ) / (q.totient : ℝ)| ≤ setDiscrepancy S q := by
  have hmod_lt : a % q < q := Nat.mod_lt a (by omega)
  have hmod_cop : (a % q).Coprime q := by
    rw [Nat.Coprime]
    exact (Nat.gcd_rec q a).symm.trans (Nat.gcd_comm q a ▸ hcop)
  have hmem : a % q ∈ (Finset.range q).filter (·.Coprime q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmod_lt, hmod_cop⟩
  have hcnt : setModCount S q a = setModCount S q (a % q) := by simp [setModCount]
  rw [hcnt, setDiscrepancy]
  have hle := Finset.le_sup (f := fun b : ℕ ↦ Real.toNNReal |(setModCount S q b : ℝ) -
    (S.card : ℝ) / (q.totient : ℝ)|) hmem
  exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr hle)

private lemma setModCount_orthogonality_of_coprime {S : Finset ℕ} {q a : ℕ} (hq : 1 ≤ q)
    (hcop : a.Coprime q) (hS_cop : ∀ n ∈ S, n.Coprime q) :
    Complex.ofReal ((setModCount S q a : ℝ) - (S.card : ℝ) / (q.totient : ℝ)) =
      ((q.totient : ℂ)⁻¹) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          star (χ (a : ZMod q)) * ∑ n ∈ S, χ (n : ZMod q) := by
  have : NeZero q := ⟨by omega⟩
  have htot_ne : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  have ha_unit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
  have h1 : ∀ n ∈ S,
      (∑ χ : DirichletCharacter ℂ q, star (χ (a : ZMod q)) * χ (n : ZMod q)) =
        if n % q = a % q then (q.totient : ℂ) else 0 := fun n _ ↦ by
    have hstar : ∀ χ : DirichletCharacter ℂ q, star (χ (a : ZMod q)) = χ (a : ZMod q)⁻¹ := fun χ ↦ by
      have h1' : χ (a : ZMod q) * χ (a : ZMod q)⁻¹ = 1 := by
        rw [← map_mul, ZMod.mul_inv_of_unit _ ha_unit, map_one]
      have hnorm1 : ‖χ (a : ZMod q)‖ = 1 := by
        have hn : 1 = ‖χ (a : ZMod q)‖ * ‖χ (a : ZMod q)⁻¹‖ := by
          rw [← norm_mul, h1', norm_one]
        have hle1 := DirichletCharacter.norm_le_one χ (a : ZMod q)
        have hle2 := DirichletCharacter.norm_le_one χ (a : ZMod q)⁻¹
        nlinarith [norm_nonneg (χ (a : ZMod q)), norm_nonneg (χ (a : ZMod q)⁻¹)]
      have h2' : χ (a : ZMod q) * star (χ (a : ZMod q)) = 1 := by
        rw [Complex.star_def, Complex.mul_conj', hnorm1]; simp
      exact mul_left_cancel₀ (by intro h0; rw [h0, zero_mul] at h1'; exact zero_ne_one h1')
        (h2'.trans h1'.symm)
    simp_rw [hstar]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha_unit (n : ZMod q)]
    have hmod_iff : n % q = a % q ↔ (a : ZMod q) = (n : ZMod q) := by
      rw [ZMod.natCast_eq_natCast_iff', eq_comm]
    by_cases hm : n % q = a % q
    · simp only [hm, ↓reduceIte, hmod_iff.mp hm]
    · simp only [hm, ↓reduceIte, mt hmod_iff.mpr hm]
  have hsum_all : (∑ χ : DirichletCharacter ℂ q,
        star (χ (a : ZMod q)) * ∑ n ∈ S, χ (n : ZMod q)) =
      (q.totient : ℂ) * (setModCount S q a : ℂ) := by
    calc _ = ∑ χ : DirichletCharacter ℂ q, ∑ n ∈ S, star (χ (a : ZMod q)) * χ (n : ZMod q) :=
            Finset.sum_congr rfl fun χ _ ↦ Finset.mul_sum _ _ _
      _ = ∑ n ∈ S, ∑ χ : DirichletCharacter ℂ q, star (χ (a : ZMod q)) * χ (n : ZMod q) :=
            Finset.sum_comm
      _ = ∑ n ∈ S, (if n % q = a % q then (q.totient : ℂ) else 0) := Finset.sum_congr rfl h1
      _ = (q.totient : ℂ) * (setModCount S q a : ℂ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
  have htriv : star ((1 : DirichletCharacter ℂ q) (a : ZMod q)) *
        ∑ n ∈ S, (1 : DirichletCharacter ℂ q) (n : ZMod q) = (S.card : ℂ) := by
    have h1a : (1 : DirichletCharacter ℂ q) (a : ZMod q) = 1 := MulChar.one_apply ha_unit
    have h1n : ∀ n ∈ S, (1 : DirichletCharacter ℂ q) (n : ZMod q) = 1 := fun n hn ↦
      MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr (hS_cop n hn))
    rw [h1a, star_one, one_mul, Finset.sum_congr rfl h1n, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsplit : (∑ χ : DirichletCharacter ℂ q,
        star (χ (a : ZMod q)) * ∑ n ∈ S, χ (n : ZMod q)) =
      (S.card : ℂ) +
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        star (χ (a : ZMod q)) * ∑ n ∈ S, χ (n : ZMod q) := by
    rw [← htriv, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q))]
    congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext χ; simp
  rw [hsplit] at hsum_all
  have hdiff : (q.totient : ℂ) * (setModCount S q a : ℂ) - (S.card : ℂ) =
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        star (χ (a : ZMod q)) * ∑ n ∈ S, χ (n : ZMod q) := by
    linear_combination -hsum_all
  simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast]
  rw [← hdiff]
  field_simp [htot_ne]

/-- Zero-imprimitive conductor reduction: when every `n ∈ S` is coprime to `q`, every induced
character agrees pointwise on `S` with its primitive conductor character, leaving ZERO
imprimitive correction term. -/
private lemma setDiscrepancy_le_conductor_of_coprime {S : Finset ℕ} {q : ℕ} (hq : 1 ≤ q)
    (hS_cop : ∀ n ∈ S, n.Coprime q) :
    setDiscrepancy S q ≤
      (q.totient : ℝ)⁻¹ * (∑ d ∈ q.divisors.erase 1,
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
          ‖∑ n ∈ S, χ (n : ZMod d)‖) := by
  have : NeZero q := ⟨by omega⟩
  let prim (d : ℕ) :=
    (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive
  have hRHS_nn : 0 ≤ (q.totient : ℝ)⁻¹ *
      (∑ d ∈ q.divisors.erase 1, ∑ χ ∈ prim d, ‖∑ n ∈ S, χ (n : ZMod d)‖) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  rw [setDiscrepancy, ← Real.coe_toNNReal _ hRHS_nn, NNReal.coe_le_coe]
  refine Finset.sup_le fun a ha ↦ Real.toNNReal_le_toNNReal ?_
  have hcop : a.Coprime q := (Finset.mem_filter.mp ha).2
  have horth := congr_arg norm (setModCount_orthogonality_of_coprime hq hcop hS_cop)
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, Complex.norm_natCast] at horth
  let Φ : DirichletCharacter ℂ q → Σ d : ℕ, DirichletCharacter ℂ d :=
    fun χ ↦ ⟨χ.conductor, χ.primitiveCharacter⟩
  let lift : (Σ d : ℕ, DirichletCharacter ℂ d) → DirichletCharacter ℂ q :=
    fun p ↦ if hd : p.1 ∣ q then DirichletCharacter.changeLevel hd p.2 else 1
  have hlift : Function.LeftInverse lift Φ := fun χ ↦ by
    simp only [lift, Φ, χ.conductor_dvd_level, ↓reduceDIte,
      DirichletCharacter.changeLevel_primitiveCharacter]
  let E₁ := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)
  let T := (q.divisors.erase 1).sigma prim
  have hmap_sub : E₁.image Φ ⊆ T := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨χ, hχ, rfl⟩
    have hne1 : χ.conductor ≠ 1 :=
      mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr (Finset.mem_filter.mp hχ).2
    exact Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨hne1,
      Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, by omega⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, χ.primitiveCharacter_isPrimitive⟩⟩
  have hchar_eq : ∀ χ : DirichletCharacter ℂ q,
      (∑ n ∈ S, χ (n : ZMod q)) = ∑ n ∈ S, χ.primitiveCharacter (n : ZMod χ.conductor) := fun χ ↦ by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    simpa using (χ.primitiveCharacter_apply_of_isCoprime
      (Nat.isCoprime_iff_coprime.mpr (hS_cop n hn))).symm
  have hsum_le : ‖∑ χ ∈ E₁, star (χ (a : ZMod q)) * ∑ n ∈ S, χ (n : ZMod q)‖ ≤
      ∑ d ∈ q.divisors.erase 1, ∑ χ ∈ prim d, ‖∑ n ∈ S, χ (n : ZMod d)‖ := by
    calc ‖∑ χ ∈ E₁, star (χ (a : ZMod q)) * ∑ n ∈ S, χ (n : ZMod q)‖
        ≤ ∑ χ ∈ E₁, ‖star (χ (a : ZMod q)) * ∑ n ∈ S, χ (n : ZMod q)‖ := norm_sum_le _ _
      _ ≤ ∑ χ ∈ E₁, ‖∑ n ∈ S, χ.primitiveCharacter (n : ZMod χ.conductor)‖ :=
          Finset.sum_le_sum fun χ _ ↦ by
            rw [norm_mul, norm_star, hchar_eq χ]
            exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
      _ = ∑ p ∈ E₁.image Φ, ‖∑ n ∈ S, p.2 (n : ZMod p.1)‖ := by
          rw [Finset.sum_image (fun x _ y _ h ↦ hlift.injective h)]
      _ ≤ ∑ p ∈ T, ‖∑ n ∈ S, p.2 (n : ZMod p.1)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun _ _ _ ↦ norm_nonneg _
      _ = ∑ d ∈ q.divisors.erase 1, ∑ χ ∈ prim d, ‖∑ n ∈ S, χ (n : ZMod d)‖ := Finset.sum_sigma _ _ _
  rw [horth]
  exact mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-- Generalized zero-imprimitive conductor reduction with an additive per-character error `B`:
since `|E₁| ≤ φ(q)`, adding `B` per non-trivial character adds at most `B` to `setDiscrepancy`. -/
private lemma setDiscrepancy_le_conductor_add_of_coprime {S : Finset ℕ} {q : ℕ} (hq : 1 ≤ q)
    (hS_cop : ∀ n ∈ S, n.Coprime q) (F : ∀ d : ℕ, DirichletCharacter ℂ d → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hF_nn : ∀ d χ, 0 ≤ F d χ)
    (hpt : ∀ (d : ℕ) (χ : DirichletCharacter ℂ d), d ∣ q → d ≠ 1 → χ.IsPrimitive →
      ‖∑ n ∈ S, χ (n : ZMod d)‖ ≤ F d χ + B) :
    setDiscrepancy S q ≤
      (q.totient : ℝ)⁻¹ * (∑ d ∈ q.divisors.erase 1,
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
          F d χ) + B := by
  have : NeZero q := ⟨by omega⟩
  let prim (d : ℕ) :=
    (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive
  have hRHS_nn : 0 ≤ (q.totient : ℝ)⁻¹ *
      (∑ d ∈ q.divisors.erase 1, ∑ χ ∈ prim d, F d χ) + B :=
    add_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hF_nn _ _)) hB
  rw [setDiscrepancy, ← Real.coe_toNNReal _ hRHS_nn, NNReal.coe_le_coe]
  refine Finset.sup_le fun a ha ↦ Real.toNNReal_le_toNNReal ?_
  have hcop : a.Coprime q := (Finset.mem_filter.mp ha).2
  have horth := congr_arg norm (setModCount_orthogonality_of_coprime hq hcop hS_cop)
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, Complex.norm_natCast] at horth
  let Φ : DirichletCharacter ℂ q → Σ d : ℕ, DirichletCharacter ℂ d :=
    fun χ ↦ ⟨χ.conductor, χ.primitiveCharacter⟩
  let lift : (Σ d : ℕ, DirichletCharacter ℂ d) → DirichletCharacter ℂ q :=
    fun p ↦ if hd : p.1 ∣ q then DirichletCharacter.changeLevel hd p.2 else 1
  have hlift : Function.LeftInverse lift Φ := fun χ ↦ by
    simp only [lift, Φ, χ.conductor_dvd_level, ↓reduceDIte,
      DirichletCharacter.changeLevel_primitiveCharacter]
  let E₁ := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)
  let T := (q.divisors.erase 1).sigma prim
  have hmap_sub : E₁.image Φ ⊆ T := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨χ, hχ, rfl⟩
    have hne1 : χ.conductor ≠ 1 :=
      mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr (Finset.mem_filter.mp hχ).2
    exact Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨hne1,
      Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, by omega⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, χ.primitiveCharacter_isPrimitive⟩⟩
  have hchar_eq : ∀ χ : DirichletCharacter ℂ q,
      (∑ n ∈ S, χ (n : ZMod q)) = ∑ n ∈ S, χ.primitiveCharacter (n : ZMod χ.conductor) := fun χ ↦ by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    simpa using (χ.primitiveCharacter_apply_of_isCoprime
      (Nat.isCoprime_iff_coprime.mpr (hS_cop n hn))).symm
  have hcard_E1 : (E₁.card : ℝ) ≤ (q.totient : ℝ) := by
    have hcard_dc : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
      have h1 := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_one (M := ZMod q)) (1 : ZMod q)
      have h1' : ∀ χ : DirichletCharacter ℂ q, χ ((1 : ZMod q)⁻¹) * χ 1 = 1 := fun χ ↦ by
        rw [mul_comm, ← map_mul, ZMod.mul_inv_of_unit _ isUnit_one, map_one]
      simp only [h1', ↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      exact_mod_cast h1
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq hcard_dc
  have hsum_le : ‖∑ χ ∈ E₁, star (χ (a : ZMod q)) * ∑ n ∈ S, χ (n : ZMod q)‖ ≤
      (∑ d ∈ q.divisors.erase 1, ∑ χ ∈ prim d, F d χ) + (q.totient : ℝ) * B := by
    calc ‖∑ χ ∈ E₁, star (χ (a : ZMod q)) * ∑ n ∈ S, χ (n : ZMod q)‖
        ≤ ∑ χ ∈ E₁, ‖star (χ (a : ZMod q)) * ∑ n ∈ S, χ (n : ZMod q)‖ := norm_sum_le _ _
      _ ≤ ∑ χ ∈ E₁, (F χ.conductor χ.primitiveCharacter + B) :=
          Finset.sum_le_sum fun χ hχ ↦ by
            rw [norm_mul, norm_star, hchar_eq χ]
            have hne1 : χ.conductor ≠ 1 :=
              mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr (Finset.mem_filter.mp hχ).2
            exact (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)).trans
              (hpt χ.conductor χ.primitiveCharacter χ.conductor_dvd_level hne1
                χ.primitiveCharacter_isPrimitive)
      _ = (∑ χ ∈ E₁, F χ.conductor χ.primitiveCharacter) + (E₁.card : ℝ) * B := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = (∑ p ∈ E₁.image Φ, F p.1 p.2) + (E₁.card : ℝ) * B := by
          rw [Finset.sum_image (fun x _ y _ h ↦ hlift.injective h)]
      _ ≤ (∑ p ∈ T, F p.1 p.2) + (q.totient : ℝ) * B :=
          add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun _ _ _ ↦ hF_nn _ _)
            (mul_le_mul_of_nonneg_right hcard_E1 hB)
      _ = (∑ d ∈ q.divisors.erase 1, ∑ χ ∈ prim d, F d χ) + (q.totient : ℝ) * B := by
          rw [Finset.sum_sigma]
  rw [horth]
  have ht_ne : (q.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ht_ne, one_mul]

/-! ### 2. Balanced-Semiprime Band `B₂ = B₂ᴴ ∪ B₂ᴸ`, Bilinear Identities & Cardinality Bounds -/

/-- Lower cutoff `L(X) = ⌊X^(4999/10000) / (8 * (log X)^3)⌋₊` for the balanced-semiprime band. -/
@[expose] def b2L (X : ℝ) : ℕ :=
  ⌊X ^ (4999 / 10000 : ℝ) / (8 * (Real.log X) ^ 3)⌋₊

/-- Square-root split `M(X) = ⌊√((X - 1) / 2)⌋₊`. -/
@[expose] def b2M (X : ℝ) : ℕ :=
  ⌊Real.sqrt ((X - 1) / 2)⌋₊

/-- Upper bound `N(X) = ⌊(X - 1) / 2⌋₊`. -/
@[expose] def b2N (X : ℝ) : ℕ :=
  ⌊(X - 1) / 2⌋₊

/-- Upper half of `B₂`: `n = p₁ * p₂ ≤ N` with `L ≤ p₁ ≤ M < p₂`. -/
@[expose] def b2HiSet (L M N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n ↦
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ L ≤ p₁ ∧ p₁ ≤ M ∧ M < p₂ ∧ n = p₁ * p₂

/-- Lower half of `B₂`: `n = p₁ * p₂ ≤ N` with `L ≤ p₁ < p₂ ≤ M`. -/
@[expose] def b2LoSet (L M N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n ↦
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ L ≤ p₁ ∧ p₁ < p₂ ∧ p₂ ≤ M ∧ n = p₁ * p₂

private def b2Alpha (L M : ℕ) (m : ℕ) : ℂ :=
  if m.Prime ∧ L ≤ m ∧ m ≤ M then 1 else 0

private def b2BetaHi (M M_star : ℕ) (r : ℕ) : ℂ :=
  if r.Prime ∧ M < r ∧ r ≤ M_star then 1 else 0

private def b2BilinearSum (N : ℕ) (α β : ℕ → ℂ) {d : ℕ} (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ m ∈ Finset.Icc 1 N, ∑ r ∈ (Finset.Icc 1 N).filter (fun r ↦ m * r ≤ N),
    α m * β r * χ ((m * r : ℕ) : ZMod d)

private lemma b2_semiprime_mem_union {L M N p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hL : L ≤ p₁) (h12 : p₁ < p₂)
    (hleN : p₁ * p₂ ≤ N) (hM_sq : N < (M + 1) ^ 2) :
    p₁ * p₂ ∈ b2HiSet L M N ∨ p₁ * p₂ ∈ b2LoSet L M N := by
  have hp₁_le_M : p₁ ≤ M := by
    by_contra hgt
    have h1 : M + 1 ≤ p₁ := by omega
    have h2 : (M + 1) ^ 2 ≤ p₁ * p₂ := by
      rw [sq]; exact Nat.mul_le_mul h1 (by omega)
    omega
  have hpos : 1 ≤ p₁ * p₂ := Nat.mul_pos hp₁.pos hp₂.pos
  by_cases hp₂M : M < p₂
  · left; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hleN⟩,
      ⟨p₁, p₂, hp₁, hp₂, hL, hp₁_le_M, hp₂M, rfl⟩⟩
  · right; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hleN⟩,
      ⟨p₁, p₂, hp₁, hp₂, hL, h12, by omega, rfl⟩⟩

private lemma b2_coprime_of_lt_L {L M N q : ℕ} (hQ_lt : q < L) (hq : 1 ≤ q) :
    (∀ n ∈ b2HiSet L M N, n.Coprime q) ∧ (∀ n ∈ b2LoSet L M N, n.Coprime q) := by
  constructor
  · intro n hn
    rcases (Finset.mem_filter.mp hn).2 with ⟨p₁, p₂, hp₁, hp₂, hL, _, hp₂M, rfl⟩
    have hc1 : p₁.Coprime q := hp₁.coprime_iff_not_dvd.mpr fun h ↦ by
      have := Nat.le_of_dvd hq h; omega
    have hc2 : p₂.Coprime q := hp₂.coprime_iff_not_dvd.mpr fun h ↦ by
      have := Nat.le_of_dvd hq h; omega
    exact hc1.mul_left hc2
  · intro n hn
    rcases (Finset.mem_filter.mp hn).2 with ⟨p₁, p₂, hp₁, hp₂, hL, h12, _, rfl⟩
    have hc1 : p₁.Coprime q := hp₁.coprime_iff_not_dvd.mpr fun h ↦ by
      have := Nat.le_of_dvd hq h; omega
    have hc2 : p₂.Coprime q := hp₂.coprime_iff_not_dvd.mpr fun h ↦ by
      have := Nat.le_of_dvd hq h; omega
    exact hc1.mul_left hc2

private lemma sum_b2HiSet_eq_bilinear {L M N M_star d : ℕ}
    (hL : 1 ≤ L) (hMstar : N / L ≤ M_star) (χ : DirichletCharacter ℂ d) :
    ∑ n ∈ b2HiSet L M N, χ (n : ZMod d) =
      b2BilinearSum N (b2Alpha L M) (b2BetaHi M M_star) χ := by
  let P := ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun p : ℕ × ℕ ↦
    p.1 * p.2 ≤ N ∧ (p.1.Prime ∧ L ≤ p.1 ∧ p.1 ≤ M) ∧ (p.2.Prime ∧ M < p.2 ∧ p.2 ≤ M_star)
  have hbil : b2BilinearSum N (b2Alpha L M) (b2BetaHi M M_star) χ =
      ∑ p ∈ P, χ ((p.1 * p.2 : ℕ) : ZMod d) := by
    dsimp only [b2BilinearSum]
    simp_rw [Finset.sum_filter]
    rw [← Finset.sum_product', ← Finset.sum_filter]
    refine (Finset.sum_subset ?_ ?_).symm.trans (Finset.sum_congr rfl fun p hp ↦ ?_)
    · intro p hp; simp only [P, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
    · intro p hp hnot
      simp only [Finset.mem_filter] at hp
      simp only [P, Finset.mem_filter, hp.1, hp.2, true_and] at hnot
      have hz : b2Alpha L M p.1 * b2BetaHi M M_star p.2 = 0 := by
        dsimp only [b2Alpha, b2BetaHi]
        by_cases h1 : p.1.Prime ∧ L ≤ p.1 ∧ p.1 ≤ M
        · have h2 : ¬ (p.2.Prime ∧ M < p.2 ∧ p.2 ≤ M_star) := fun h2 ↦ hnot ⟨h1, h2⟩
          simp only [h1, h2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
      simp [hz]
    · simp only [P, Finset.mem_filter] at hp
      have h1 : b2Alpha L M p.1 = 1 := by dsimp [b2Alpha]; exact ite_eq_left hp.2.2.1
      have h2 : b2BetaHi M M_star p.2 = 1 := by dsimp [b2BetaHi]; exact ite_eq_left hp.2.2.2
      rw [h1, h2, one_mul, one_mul]
  rw [hbil]; symm
  refine Finset.sum_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2.1⟩,
      ⟨p.1, p.2, hp.2.2.1.1, hp.2.2.2.1, hp.2.2.1.2.1, hp.2.2.1.2.2, hp.2.2.2.2.1, rfl⟩⟩
  · intro p hp q hq heq
    simp only [P, Finset.mem_filter] at hp hq
    have hp₁ := hp.2.2.1.1; have hp₂ := hp.2.2.2.1
    have hq₁ := hq.2.2.1.1; have hq₂ := hq.2.2.2.1
    have h1 : p.1 = q.1 := by
      rcases hp₁.dvd_mul.mp (heq ▸ dvd_mul_right p.1 p.2) with h | h
      · exact ((Nat.dvd_prime hq₁).mp h).resolve_left hp₁.ne_one
      · have := ((Nat.dvd_prime hq₂).mp h).resolve_left hp₁.ne_one
        have := hp.2.2.1.2.2; have := hq.2.2.2.2.1; omega
    have h2 : p.2 = q.2 := Nat.mul_left_cancel hp₁.pos (h1 ▸ heq)
    exact Prod.ext h1 h2
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, p₁, p₂, hp₁, hp₂, hL₁, hM₁, hM₂, rfl⟩
    have hleN := (Finset.mem_Icc.mp hnI).2
    have hp₂_Mstar : p₂ ≤ M_star :=
      ((Nat.le_div_iff_mul_le hL).mpr (by
        have := Nat.mul_le_mul_right p₂ hL₁; linarith)).trans hMstar
    exact ⟨(p₁, p₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp₁.pos, (Nat.le_mul_of_pos_right p₁ hp₂.pos).trans hleN⟩,
       Finset.mem_Icc.mpr ⟨hp₂.pos, (Nat.le_mul_of_pos_left p₂ hp₁.pos).trans hleN⟩⟩,
      hleN, ⟨hp₁, hL₁, hM₁⟩, ⟨hp₂, hM₂, hp₂_Mstar⟩⟩, rfl⟩

private lemma two_mul_sum_b2LoSet_eq_bilinear {L M N d : ℕ}
    (hM_sq : M * M ≤ N) (χ : DirichletCharacter ℂ d) :
    2 * ∑ n ∈ b2LoSet L M N, χ (n : ZMod d) =
      b2BilinearSum N (b2Alpha L M) (b2Alpha L M) χ -
        ∑ p ∈ (Finset.Icc L M).filter Nat.Prime, χ ((p * p : ℕ) : ZMod d) := by
  let A := (Finset.Icc L M).filter Nat.Prime
  have hbil : b2BilinearSum N (b2Alpha L M) (b2Alpha L M) χ =
      ∑ p ∈ A ×ˢ A, χ ((p.1 * p.2 : ℕ) : ZMod d) := by
    dsimp only [b2BilinearSum]
    simp_rw [Finset.sum_filter]
    rw [← Finset.sum_product', ← Finset.sum_filter]
    have hsub : A ×ˢ A ⊆ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p ↦ p.1 * p.2 ≤ N) := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      have hp1P := (Finset.mem_filter.mp h1).2
      have hp2P := (Finset.mem_filter.mp h2).2
      have hp1M := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have hp2M := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).2
      have hmul : p.1 * p.2 ≤ N := (Nat.mul_le_mul hp1M hp2M).trans hM_sq
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp1P.pos, (Nat.le_mul_of_pos_right p.1 hp2P.pos).trans hmul⟩,
         Finset.mem_Icc.mpr ⟨hp2P.pos, (Nat.le_mul_of_pos_left p.2 hp1P.pos).trans hmul⟩⟩, hmul⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      have ha1 : b2Alpha L M p.1 = 1 := by
        dsimp [b2Alpha]; exact ite_eq_left ⟨(Finset.mem_filter.mp h1).2, Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1⟩
      have ha2 : b2Alpha L M p.2 = 1 := by
        dsimp [b2Alpha]; exact ite_eq_left ⟨(Finset.mem_filter.mp h2).2, Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1⟩
      rw [ha1, ha2, one_mul, one_mul]
    · intro p _ hnot
      have hz : b2Alpha L M p.1 * b2Alpha L M p.2 = 0 := by
        dsimp [b2Alpha]
        by_cases h1 : p.1.Prime ∧ L ≤ p.1 ∧ p.1 ≤ M
        · have h2 : ¬ (p.2.Prime ∧ L ≤ p.2 ∧ p.2 ≤ M) := fun h2 ↦ hnot
            (Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr h1.2, h1.1⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr h2.2, h2.1⟩⟩)
          simp only [h1, h2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
      simp [hz]
  let P_lt := (A ×ˢ A).filter fun p : ℕ × ℕ ↦ p.1 < p.2
  let P_gt := (A ×ˢ A).filter fun p : ℕ × ℕ ↦ p.2 < p.1
  let P_eq := (A ×ˢ A).filter fun p : ℕ × ℕ ↦ p.1 = p.2
  have hpart : ∑ p ∈ A ×ˢ A, χ ((p.1 * p.2 : ℕ) : ZMod d) =
      (∑ p ∈ P_lt, χ ((p.1 * p.2 : ℕ) : ZMod d)) +
      (∑ p ∈ P_gt, χ ((p.1 * p.2 : ℕ) : ZMod d)) +
      (∑ p ∈ P_eq, χ ((p.1 * p.2 : ℕ) : ZMod d)) := by
    have hunion : A ×ˢ A = P_lt ∪ P_gt ∪ P_eq := by
      ext p; simp only [P_lt, P_gt, P_eq, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp; rcases lt_trichotomy p.1 p.2 with h | h | h
        · exact Or.inl (Or.inl ⟨hp, h⟩)
        · exact Or.inr ⟨hp, h⟩
        · exact Or.inl (Or.inr ⟨hp, h⟩)
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    have hd1 : Disjoint P_lt P_gt := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hd2 : Disjoint (P_lt ∪ P_gt) P_eq := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      have h2' := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h <;> (have := (Finset.mem_filter.mp h).2; omega)
    rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
  have hgt_eq : ∑ p ∈ P_gt, χ ((p.1 * p.2 : ℕ) : ZMod d) =
      ∑ p ∈ P_lt, χ ((p.1 * p.2 : ℕ) : ZMod d) := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpA, hlt⟩
      rcases Finset.mem_product.mp hpA with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
    · intro p _ q _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpA, hlt⟩
      rcases Finset.mem_product.mp hpA with ⟨h1, h2⟩
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩
    · intro p _; simp only [mul_comm]
  have heq_diag : ∑ p ∈ P_eq, χ ((p.1 * p.2 : ℕ) : ZMod d) =
      ∑ p ∈ A, χ ((p * p : ℕ) : ZMod d) := by
    refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
    · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp q hq h
      have hp' := (Finset.mem_filter.mp hp).2; have hq' := (Finset.mem_filter.mp hq).2
      exact Prod.ext h (by omega)
    · intro a ha
      exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
    · intro p hp; rw [(Finset.mem_filter.mp hp).2]
  have hlt_eq : ∑ p ∈ P_lt, χ ((p.1 * p.2 : ℕ) : ZMod d) =
      ∑ n ∈ b2LoSet L M N, χ (n : ZMod d) := by
    refine Finset.sum_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpA, hlt⟩
      rcases Finset.mem_product.mp hpA with ⟨h1, h2⟩
      have hp1 := (Finset.mem_filter.mp h1).2; have hp2 := (Finset.mem_filter.mp h2).2
      have hI1 := Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1
      have hI2 := Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp1.pos hp2.pos,
        (Nat.mul_le_mul hI1.2 hI2.2).trans hM_sq⟩, ⟨p.1, p.2, hp1, hp2, hI1.1, hlt, hI2.2, rfl⟩⟩
    · intro p hp q hq heq
      rcases Finset.mem_filter.mp hp with ⟨hpA, hp_lt⟩
      rcases Finset.mem_filter.mp hq with ⟨hqA, hq_lt⟩
      have hp1 := (Finset.mem_filter.mp (Finset.mem_product.mp hpA).1).2
      have hp2 := (Finset.mem_filter.mp (Finset.mem_product.mp hpA).2).2
      have hq1 := (Finset.mem_filter.mp (Finset.mem_product.mp hqA).1).2
      have hq2 := (Finset.mem_filter.mp (Finset.mem_product.mp hqA).2).2
      rcases hp1.dvd_mul.mp (heq ▸ dvd_mul_right p.1 p.2) with h | h
      · have e1 : p.1 = q.1 := ((Nat.dvd_prime hq1).mp h).resolve_left hp1.ne_one
        exact Prod.ext e1 (Nat.mul_left_cancel hp1.pos (e1 ▸ heq))
      · have e12 : p.1 = q.2 := ((Nat.dvd_prime hq2).mp h).resolve_left hp1.ne_one
        have hq_mul : p.1 * p.2 = p.1 * q.1 := by rw [heq, ← e12, mul_comm]
        have e21 : p.2 = q.1 := Nat.mul_left_cancel hp1.pos hq_mul
        omega
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨_, p₁, p₂, hp₁, hp₂, hL, h12, hM, rfl⟩
      exact ⟨(p₁, p₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hL, by omega⟩, hp₁⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hM⟩, hp₂⟩⟩, h12⟩, rfl⟩
  rw [hbil, hpart, hgt_eq, heq_diag, hlt_eq]; ring

/-- Elementary cardinality upper bound for `b2HiSet`:
`((b2HiSet (b2L X) (b2M X) (b2N X)).card : ℝ) ≤ (2 / 4999 + ε) * (X / (2 * Real.log X))`. -/
lemma b2HiSet_card_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop,
      ((b2HiSet (b2L X) (b2M X) (b2N X)).card : ℝ) ≤
        (2 / 4999 + ε) * (X / (2 * Real.log X)) := by
  obtain ⟨C_mert, hCm, hMert⟩ := exists_sum_Ioc_inv_pred_prime_mertens
  set δ : ℝ := min (1 / 100 : ℝ) (ε / 100)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_100 : δ ≤ 1 / 100 := min_le_left _ _
  have hδ_eps : δ ≤ ε / 100 := min_le_right _ _
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp (primeCounting_eventually_le_mul_div_log hδ)
  filter_upwards [
    eventually_ge_atTop (Real.exp (max 64 (10 ^ 6 * (C_mert + 1) / δ))),
    eventually_ge_atTop (Real.exp (1024 / δ ^ 2)),
    eventually_ge_atTop ((max Y₀ 4) ^ (3 : ℝ)),
    log_rpow_eventually_le_rpow (A := 4) (δ := 1 / 10000) (by norm_num)] with X hXexp hXexp2 hXY₀ hlog4
  have hlogX_max : max 64 (10 ^ 6 * (C_mert + 1) / δ) ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hXexp
  have hlogX : 64 ≤ Real.log X := (le_max_left _ _).trans hlogX_max
  have hlogX_pos : 0 < Real.log X := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXexp
  have hX1 : 1 ≤ X := le_trans (Real.one_le_exp (by positivity)) hXexp
  have hX2 : 2 ≤ X := by
    have h1 := (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 64)).trans
      ((Real.exp_le_exp.mpr (le_max_left _ _)).trans hXexp)
    linarith [Real.exp_one_gt_two]
  have hX_half_all : X / 4 ≤ (X - 1) / 2 := by linarith
  set L := b2L X
  set M := b2M X
  set N := b2N X
  have hL_ge4 : 4 ≤ L := Nat.le_floor <| by
    have hden : 8 * (Real.log X) ^ 3 ≤ (Real.log X) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h8 : 8 ≤ Real.log X := by linarith
      nlinarith [pow_nonneg hlogX_pos.le 3]
    have h1 : 4 * (8 * (Real.log X) ^ 3) ≤ X ^ (4999 / 10000 : ℝ) := by
      have h4 : (4 : ℝ) ≤ X ^ (4998 / 10000 : ℝ) := by
        rw [Real.rpow_def_of_pos hX_pos]
        have h22 : (4 : ℝ) ≤ Real.exp 2 := by
          have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
        linarith [Real.exp_le_exp.mpr (by linarith : (2 : ℝ) ≤ Real.log X * (4999 / 10000 - 1 / 10000))]
      calc 4 * (8 * (Real.log X) ^ 3)
          ≤ X ^ (4998 / 10000 : ℝ) * X ^ (1 / 10000 : ℝ) := mul_le_mul h4 (hden.trans hlog4) (by positivity) (by positivity)
        _ = X ^ (4999 / 10000 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
    rw [le_div_iff₀ (by positivity)]; push_cast; linarith
  have hL_le_M : L ≤ M := by
    have h1 : (L : ℝ) ≤ X ^ (4999 / 10000 : ℝ) / (8 * (Real.log X) ^ 3) := Nat.floor_le (by positivity)
    have h2 : X ^ (4999 / 10000 : ℝ) / (8 * (Real.log X) ^ 3) ≤ Real.sqrt ((X - 1) / 2) := by
      have hX_half : X / 4 ≤ (X - 1) / 2 := hX_half_all
      have hsq : X ^ (1 / 2 : ℝ) / 2 ≤ Real.sqrt ((X - 1) / 2) := by
        rw [← Real.sqrt_eq_rpow, show Real.sqrt X / 2 = Real.sqrt (X / 4) by
          rw [Real.sqrt_div hX_pos.le, show Real.sqrt 4 = 2 by norm_num]]
        exact Real.sqrt_le_sqrt hX_half
      have hden_ge : 2 ≤ 8 * (Real.log X) ^ 3 := by nlinarith [pow_nonneg hlogX_pos.le 2]
      have hpow : X ^ (4999 / 10000 : ℝ) ≤ X ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      exact (div_le_div₀ (by positivity) hpow (by norm_num) hden_ge).trans hsq
    exact Nat.le_floor (h1.trans h2)
  -- Inject `b2HiSet` into `biUnion` over `p₁ ∈ (Icc L M).filter Prime` of `p₂ ∈ (Icc 1 (N / p₁)).filter Prime`:
  have hcard_le : (b2HiSet L M N).card ≤
      ∑ p₁ ∈ (Finset.Icc L M).filter Nat.Prime,
        ((Finset.Icc 1 (N / p₁)).filter Nat.Prime).card := by
    let Pairs := ((Finset.Icc L M).filter Nat.Prime).sigma fun p₁ ↦
      (Finset.Icc 1 (N / p₁)).filter Nat.Prime
    have hsub : b2HiSet L M N ⊆ Pairs.image fun x ↦ x.1 * x.2 := fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnI, p₁, p₂, hp₁, hp₂, hL₁, hM₁, _, rfl⟩
      have hleN := (Finset.mem_Icc.mp hnI).2
      refine Finset.mem_image.mpr ⟨⟨p₁, p₂⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hL₁, hM₁⟩, hp₁⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp₂.pos, (Nat.le_div_iff_mul_le hp₁.pos).mpr (by linarith)⟩, hp₂⟩⟩, rfl⟩
    calc (b2HiSet L M N).card ≤ (Pairs.image fun x ↦ x.1 * x.2).card := Finset.card_le_card hsub
      _ ≤ Pairs.card := Finset.card_image_le
      _ = ∑ p₁ ∈ (Finset.Icc L M).filter Nat.Prime, ((Finset.Icc 1 (N / p₁)).filter Nat.Prime).card :=
          Finset.card_sigma _ _
  -- Per-`p₁` PNT bound: since `p₁ ≤ M ≤ √((X-1)/2)`, `N / p₁ ≥ √((X-1)/2) - 1 ≥ X^(1/3) ≥ Y₀` and `log(N/p₁) ≥ (1/2 - δ/2) log X`:
  have hper : ∀ p₁ ∈ (Finset.Icc L M).filter Nat.Prime,
      (((Finset.Icc 1 (N / p₁)).filter Nat.Prime).card : ℝ) ≤
        ((1 + 4 * δ) * (X / Real.log X)) * (1 / ((p₁ : ℝ) - 1)) := fun p₁ hp₁ ↦ by
    have hp₁P := (Finset.mem_filter.mp hp₁).2
    have hp₁M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).2
    have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp₁P.pos
    have hp₁1_pos : (0 : ℝ) < (p₁ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p₁ := Nat.ofNat_le_cast.mpr hp₁P.two_le; linarith
    have hM_le : (M : ℝ) ≤ Real.sqrt ((X - 1) / 2) := Nat.floor_le (by positivity)
    have hN_ge : (X - 1) / 2 - 1 ≤ (N : ℝ) := by dsimp [N, b2N]; linarith [Nat.lt_floor_add_one ((X - 1) / 2)]
    have hN_le : (N : ℝ) ≤ X / 2 := (Nat.floor_le (by linarith)).trans (by linarith)
    set w : ℝ := ((N / p₁ : ℕ) : ℝ)
    have hw_le : w ≤ X / (2 * (p₁ : ℝ)) := by
      have h1 : w ≤ (N : ℝ) / (p₁ : ℝ) := Nat.cast_div_le
      have h2 : (N : ℝ) / (p₁ : ℝ) ≤ (X / 2) / (p₁ : ℝ) := div_le_div_of_nonneg_right hN_le hp₁_pos.le
      linarith [show (X / 2) / (p₁ : ℝ) = X / (2 * (p₁ : ℝ)) by ring]
    have hw_ge_sq : Real.sqrt ((X - 1) / 2) / 2 ≤ w := by
      have hdiv_ge : (N : ℝ) / (p₁ : ℝ) - 1 ≤ w := by
        have h1 : (N : ℝ) < (((N / p₁ : ℕ) : ℝ) + 1) * (p₁ : ℝ) := by
          have : N < (N / p₁ + 1) * p₁ := by
            have := Nat.div_add_mod N p₁
            have := Nat.mod_lt N hp₁P.pos; nlinarith
          exact_mod_cast this
        have h2 := (div_lt_iff₀ hp₁_pos).mpr h1
        linarith
      have hX_half : X / 4 ≤ (X - 1) / 2 := hX_half_all
      have hN_ge_34 : (3 / 4 : ℝ) * ((X - 1) / 2) ≤ (N : ℝ) := by
        have hX4 : 10 ≤ X := by
          have : Real.exp 3 ≤ X := (Real.exp_le_exp.mpr (by norm_num : (3 : ℝ) ≤ 64)).trans
            ((Real.exp_le_exp.mpr (le_max_left _ _)).trans hXexp)
          have h23 : (8 : ℝ) ≤ Real.exp 3 := by
            have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 3
            rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
          have : (2.5 : ℝ) ^ 3 ≤ Real.exp 3 := by
            have := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9] : (2.5 : ℝ) ≤ Real.exp 1) 3
            rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
          linarith
        linarith
      have hrat : (3 / 4 : ℝ) * Real.sqrt ((X - 1) / 2) ≤ (N : ℝ) / (p₁ : ℝ) := by
        rw [le_div_iff₀ hp₁_pos]
        calc (3 / 4 : ℝ) * Real.sqrt ((X - 1) / 2) * (p₁ : ℝ)
            ≤ (3 / 4 : ℝ) * Real.sqrt ((X - 1) / 2) * Real.sqrt ((X - 1) / 2) :=
              mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hp₁M).trans hM_le) (by positivity)
          _ = (3 / 4 : ℝ) * ((X - 1) / 2) := by rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
          _ ≤ (N : ℝ) := hN_ge_34
      have hsq_ge4 : 4 ≤ Real.sqrt ((X - 1) / 2) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have : Real.exp 6 ≤ X := (Real.exp_le_exp.mpr (by norm_num : (6 : ℝ) ≤ 64)).trans
          ((Real.exp_le_exp.mpr (le_max_left _ _)).trans hXexp)
        have h26 : (64 : ℝ) ≤ Real.exp 6 := by
          have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 6
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
        linarith
      linarith
    have hw_ge_Y0 : Y₀ ≤ w := by
      have hX13 : X ^ (1 / 3 : ℝ) ≤ w := by
        have h1 : X ^ (1 / 2 : ℝ) / 4 ≤ w := by
          have h2 : X / 4 ≤ (X - 1) / 2 := hX_half_all
          have h3 : X ^ (1 / 2 : ℝ) / 2 ≤ Real.sqrt ((X - 1) / 2) := by
            rw [← Real.sqrt_eq_rpow, show Real.sqrt X / 2 = Real.sqrt (X / 4) by
              rw [Real.sqrt_div hX_pos.le, show Real.sqrt 4 = 2 by norm_num]]
            exact Real.sqrt_le_sqrt h2
          linarith
        have h4 : (4 : ℝ) ≤ X ^ (1 / 6 : ℝ) := by
          rw [Real.rpow_def_of_pos hX_pos]
          have h22 : (4 : ℝ) ≤ Real.exp 2 := by
            have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
            rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
          linarith [Real.exp_le_exp.mpr (by linarith : (2 : ℝ) ≤ Real.log X * (1 / 6))]
        have hmul := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hX_pos.le (1 / 3 : ℝ))
        rw [← Real.rpow_add hX_pos, show (1 / 3 : ℝ) + 1 / 6 = 1 / 2 by norm_num] at hmul
        linarith
      have hY0_le : Y₀ ≤ X ^ (1 / 3 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hXY₀ (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h1
        exact (le_max_left Y₀ 4).trans h1
      exact hY0_le.trans hX13
    have hpnt := hY₀ w hw_ge_Y0
    have hlogw_ge : (1 / 2 : ℝ) * Real.log X - 2 ≤ Real.log w := by
      have hX_half : X / 4 ≤ (X - 1) / 2 := hX_half_all
      have hw_ge4 : X ^ (1 / 2 : ℝ) / 4 ≤ w := by
        have h3 : X ^ (1 / 2 : ℝ) / 2 ≤ Real.sqrt ((X - 1) / 2) := by
          rw [← Real.sqrt_eq_rpow, show Real.sqrt X / 2 = Real.sqrt (X / 4) by
            rw [Real.sqrt_div hX_pos.le, show Real.sqrt 4 = 2 by norm_num]]
          exact Real.sqrt_le_sqrt hX_half
        linarith
      have h1 := Real.log_le_log (by positivity) hw_ge4
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hX_pos] at h1
      have hlog4 : Real.log 4 ≤ 2 := by
        have : (4 : ℝ) ≤ Real.exp 2 := by
          have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
        simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
      linarith
    have hlogw_ge_d : (1 / 2 : ℝ) * (1 - δ) * Real.log X ≤ Real.log w := by
      have hbig : 10 ^ 6 * (C_mert + 1) / δ ≤ Real.log X := (le_max_right _ _).trans hlogX_max
      have h1 : 4 / δ ≤ Real.log X :=
        (div_le_div_of_nonneg_right (by linarith : (4 : ℝ) ≤ 10 ^ 6 * (C_mert + 1)) hδ.le).trans hbig
      have h2 : 4 ≤ δ * Real.log X := by linarith [(div_le_iff₀ hδ).mp h1]
      linarith
    have hlogw_pos : 0 < Real.log w := by linarith
    have h1d : 0 < 1 - δ := by linarith
    have hcnt_le : (((Finset.Icc 1 (N / p₁)).filter Nat.Prime).card : ℝ) ≤ (1 + δ) * w / Real.log w := by
      rwa [show ⌊w⌋₊ = N / p₁ from Nat.floor_natCast _] at hpnt
    have hinv_le : (1 : ℝ) / (p₁ : ℝ) ≤ 1 / ((p₁ : ℝ) - 1) :=
      one_div_le_one_div_of_le hp₁1_pos (by linarith)
    have hrat_c : (1 + δ) / (1 - δ) ≤ 1 + 4 * δ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith only [hδ, hδ_100]
    calc (((Finset.Icc 1 (N / p₁)).filter Nat.Prime).card : ℝ)
        ≤ (1 + δ) * (X / (2 * (p₁ : ℝ))) / ((1 / 2 : ℝ) * (1 - δ) * Real.log X) := by
          refine hcnt_le.trans (div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hw_le (by positivity)) (by positivity) hlogw_ge_d)
      _ = ((1 + δ) / (1 - δ)) * (X / Real.log X) * (1 / (p₁ : ℝ)) := by
          field_simp [hp₁_pos.ne', hlogX_pos.ne', show (1 : ℝ) - δ ≠ 0 by linarith]
      _ ≤ (1 + 4 * δ) * (X / Real.log X) * (1 / ((p₁ : ℝ) - 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hrat_c (by positivity)) hinv_le (by positivity) (by positivity)
  -- Mertens bound on `∑_{L ≤ p₁ ≤ M} 1/(p₁ - 1) = ∑_{L-1 < p₁ ≤ M} 1/(p₁ - 1)`:
  have hsum_mert : ∑ p₁ ∈ (Finset.Icc L M).filter Nat.Prime, (1 : ℝ) / ((p₁ : ℝ) - 1) ≤
      1 / 4999 + 4 * δ := by
    have hIcc_eq : Finset.Icc L M = Finset.Ioc (L - 1) M := by
      ext p; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hIcc_eq]
    have hL1_ge3 : 3 ≤ L - 1 := by omega
    have hL1_le_M : L - 1 ≤ M := by omega
    have hm := hMert (L - 1) M hL1_ge3 hL1_le_M
    have hlogM_le : Real.log (M : ℝ) ≤ (1 / 2 : ℝ) * Real.log X := by
      have h1 : (M : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
        have hM1 : (M : ℝ) ≤ Real.sqrt ((X - 1) / 2) := Nat.floor_le (by positivity)
        have hsq : Real.sqrt ((X - 1) / 2) ≤ Real.sqrt X := Real.sqrt_le_sqrt (by linarith)
        rw [Real.sqrt_eq_rpow X] at hsq
        exact hM1.trans hsq
      have h2 := Real.log_le_log (Nat.cast_pos.mpr (by omega)) h1
      rwa [Real.log_rpow hX_pos] at h2
    have hlogL1_ge : (4999 / 10000 : ℝ) * Real.log X - 4 * Real.log (Real.log X) - 4 ≤
        Real.log ((L - 1 : ℕ) : ℝ) := by
      have hL_ge : X ^ (4999 / 10000 : ℝ) / (16 * (Real.log X) ^ 3) ≤ ((L - 1 : ℕ) : ℝ) := by
        have hL_lt : X ^ (4999 / 10000 : ℝ) / (8 * (Real.log X) ^ 3) < (L : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        have hL_ge4' : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge4
        have hL_ub : (L : ℝ) ≤ X ^ (4999 / 10000 : ℝ) / (8 * (Real.log X) ^ 3) := Nat.floor_le (by positivity)
        have hhalf : X ^ (4999 / 10000 : ℝ) / (8 * (Real.log X) ^ 3) =
            2 * (X ^ (4999 / 10000 : ℝ) / (16 * (Real.log X) ^ 3)) := by ring
        have h2_le : 2 ≤ X ^ (4999 / 10000 : ℝ) / (16 * (Real.log X) ^ 3) := by linarith
        linarith
      have h1 := Real.log_le_log (by positivity) hL_ge
      rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hX_pos,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
      have hlog16 : Real.log 16 ≤ 4 := by
        have : (16 : ℝ) ≤ Real.exp 4 := by
          have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 4
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
        simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
      have hloglog_nn : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by linarith)
      push_cast at h1; linarith
    have hlogL1_ge_d : (4999 / 10000 : ℝ) * (1 - δ) * Real.log X ≤ Real.log ((L - 1 : ℕ) : ℝ) := by
      have hbig : 10 ^ 6 * (C_mert + 1) / δ ≤ Real.log X := (le_max_right _ _).trans hlogX_max
      have hloglog : Real.log (Real.log X) ≤ 2 * Real.sqrt (Real.log X) := by
        have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogX_pos)
        rw [Real.log_sqrt hlogX_pos.le] at h; linarith
      have hsq_le : 8 * Real.sqrt (Real.log X) + 4 ≤ (4999 / 10000 : ℝ) * δ * Real.log X := by
        have h1 : 10 ^ 4 / δ ≤ Real.log X :=
          (div_le_div_of_nonneg_right (by linarith : (10 ^ 4 : ℝ) ≤ 10 ^ 6 * (C_mert + 1)) hδ.le).trans hbig
        have h2 : 10 ^ 4 ≤ δ * Real.log X := by linarith [(div_le_iff₀ hδ).mp h1]
        have h3 : 8 * Real.sqrt (Real.log X) ≤ (1 / 4 : ℝ) * δ * Real.log X := by
          have hs : Real.sqrt (Real.log X) ≤ (1 / 32 : ℝ) * δ * Real.log X := by
            rw [Real.sqrt_le_left (by positivity)]
            have hlog2 : 1024 / δ ^ 2 ≤ Real.log X := by
              simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hXexp2
            have h1024 : 1024 ≤ δ ^ 2 * Real.log X := by
              have h := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hlog2
              linarith [mul_comm (Real.log X) (δ ^ 2)]
            nlinarith only [h1024, hlogX_pos]
          linarith
        linarith
      linarith
    have hlogL1_pos : 0 < Real.log ((L - 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < (4999 / 10000 : ℝ) * (1 - δ) * Real.log X := by
        have : 0 < 1 - δ := by linarith
        positivity
      linarith
    have hrat_le : Real.log (M : ℝ) / Real.log ((L - 1 : ℕ) : ℝ) ≤ (5000 / 4999 : ℝ) / (1 - δ) := by
      rw [div_le_div_iff₀ hlogL1_pos (by linarith)]
      calc Real.log (M : ℝ) * (1 - δ) ≤ (1 / 2 : ℝ) * Real.log X * (1 - δ) :=
            mul_le_mul_of_nonneg_right hlogM_le (by linarith)
        _ = (5000 / 4999 : ℝ) * ((4999 / 10000 : ℝ) * (1 - δ) * Real.log X) := by ring
        _ ≤ (5000 / 4999 : ℝ) * Real.log ((L - 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hlogL1_ge_d (by norm_num)
    have hlog_rat : Real.log (Real.log (M : ℝ) / Real.log ((L - 1 : ℕ) : ℝ)) ≤ 1 / 4999 + 3 * δ := by
      have h1 := Real.log_le_sub_one_of_pos
        (div_pos (Real.log_pos (show (1 : ℝ) < (M : ℝ) by exact_mod_cast (by omega : 1 < M))) hlogL1_pos)
      have h2 : (5000 / 4999 : ℝ) / (1 - δ) - 1 ≤ 1 / 4999 + 3 * δ := by
        rw [div_sub' (show (1 : ℝ) - δ ≠ 0 by linarith), div_le_iff₀ (by linarith)]
        nlinarith only [hδ, hδ_100]
      linarith
    have herr_le : C_mert / Real.log ((L - 1 : ℕ) : ℝ) ≤ δ := by
      have hbig : 10 ^ 6 * (C_mert + 1) / δ ≤ Real.log X := (le_max_right _ _).trans hlogX_max
      have h1 : (1 / 4 : ℝ) * Real.log X ≤ Real.log ((L - 1 : ℕ) : ℝ) := by
        nlinarith only [hlogL1_ge_d, hδ_100, hlogX_pos]
      rw [div_le_iff₀ hlogL1_pos]
      have h2 : 10 ^ 6 * (C_mert + 1) ≤ δ * Real.log X := by linarith [(div_le_iff₀ hδ).mp hbig]
      nlinarith only [h1, h2, hCm, hδ]
    linarith
  have hsum_comb : ((b2HiSet L M N).card : ℝ) ≤
      (1 + 4 * δ) * (X / Real.log X) * (1 / 4999 + 4 * δ) := by
    calc ((b2HiSet L M N).card : ℝ)
        ≤ ∑ p₁ ∈ (Finset.Icc L M).filter Nat.Prime,
            (((Finset.Icc 1 (N / p₁)).filter Nat.Prime).card : ℝ) := by exact_mod_cast hcard_le
      _ ≤ ∑ p₁ ∈ (Finset.Icc L M).filter Nat.Prime,
            ((1 + 4 * δ) * (X / Real.log X)) * (1 / ((p₁ : ℝ) - 1)) := Finset.sum_le_sum hper
      _ = ((1 + 4 * δ) * (X / Real.log X)) *
            ∑ p₁ ∈ (Finset.Icc L M).filter Nat.Prime, (1 : ℝ) / ((p₁ : ℝ) - 1) := by rw [← Finset.mul_sum]
      _ ≤ ((1 + 4 * δ) * (X / Real.log X)) * (1 / 4999 + 4 * δ) :=
            mul_le_mul_of_nonneg_left hsum_mert (by positivity)
  have hrew : (1 + 4 * δ) * (X / Real.log X) * (1 / 4999 + 4 * δ) =
      (2 * (1 + 4 * δ) * (1 / 4999 + 4 * δ)) * (X / (2 * Real.log X)) := by ring
  have hcoef : 2 * (1 + 4 * δ) * (1 / 4999 + 4 * δ) ≤ 2 / 4999 + ε := by
    nlinarith only [hδ, hδ_100, hδ_eps]
  rw [hrew] at hsum_comb
  exact hsum_comb.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))

/-- Elementary cardinality upper bound for `b2LoSet`: `|b2LoSet| = O(X / (log X)^2) = o(X / log X)`. -/
lemma b2LoSet_card_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop,
      ((b2LoSet (b2L X) (b2M X) (b2N X)).card : ℝ) ≤ ε * (X / (2 * Real.log X)) := by
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp (primeCounting_eventually_le_mul_div_log (ε := 1) zero_lt_one)
  filter_upwards [
    eventually_ge_atTop (Real.exp (max 64 (1000 / ε))),
    eventually_ge_atTop ((max Y₀ 4) ^ (3 : ℝ))] with X hXexp hXY₀
  have hlogX_max : max 64 (1000 / ε) ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hXexp
  have hlogX : 64 ≤ Real.log X := (le_max_left _ _).trans hlogX_max
  have hlogX_pos : 0 < Real.log X := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXexp
  have hX2 : 2 ≤ X := by
    have h1 := (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 64)).trans
      ((Real.exp_le_exp.mpr (le_max_left _ _)).trans hXexp)
    linarith [Real.exp_one_gt_two]
  set M := b2M X
  have hM_le : (M : ℝ) ≤ Real.sqrt X :=
    (Nat.floor_le (by positivity)).trans (Real.sqrt_le_sqrt (by linarith))
  have hM_ge : Real.sqrt X / 4 ≤ (M : ℝ) := by
    have h1 : X / 4 ≤ (X - 1) / 2 := by linarith
    have h2 : Real.sqrt X / 2 ≤ Real.sqrt ((X - 1) / 2) := by
      rw [show Real.sqrt X / 2 = Real.sqrt (X / 4) by
        rw [Real.sqrt_div hX_pos.le, show Real.sqrt 4 = 2 by norm_num]]
      exact Real.sqrt_le_sqrt h1
    have hsq : 4 ≤ Real.sqrt X := by
      rw [Real.le_sqrt (by norm_num) hX_pos.le]
      have : Real.exp 5 ≤ X := (Real.exp_le_exp.mpr (by norm_num : (5 : ℝ) ≤ 64)).trans
        ((Real.exp_le_exp.mpr (le_max_left _ _)).trans hXexp)
      have h25 : (32 : ℝ) ≤ Real.exp 5 := by
        have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 5
        rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
      linarith
    dsimp [M, b2M]; linarith [Nat.lt_floor_add_one (Real.sqrt ((X - 1) / 2))]
  have hM_ge_Y0 : Y₀ ≤ (M : ℝ) := by
    have h1 : X ^ (1 / 3 : ℝ) ≤ (M : ℝ) := by
      have h4 : (4 : ℝ) ≤ X ^ (1 / 6 : ℝ) := by
        rw [Real.rpow_def_of_pos hX_pos]
        have h22 : (4 : ℝ) ≤ Real.exp 2 := by
          have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
        linarith [Real.exp_le_exp.mpr (by linarith : (2 : ℝ) ≤ Real.log X * (1 / 6))]
      have hmul := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hX_pos.le (1 / 3 : ℝ))
      rw [← Real.rpow_add hX_pos, show (1 / 3 : ℝ) + 1 / 6 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hmul
      linarith
    have hY0_le : Y₀ ≤ X ^ (1 / 3 : ℝ) := by
      have h2 := Real.rpow_le_rpow (by positivity) hXY₀ (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h2
      exact (le_max_left Y₀ 4).trans h2
    exact hY0_le.trans h1
  have hcard_sq : (b2LoSet (b2L X) M (b2N X)).card ≤ (Nat.primeCounting M) ^ 2 := by
    let P := (Finset.range (M + 1)).filter Nat.Prime
    have hsub : b2LoSet (b2L X) M (b2N X) ⊆ (P ×ˢ P).image fun x ↦ x.1 * x.2 := fun n hn ↦ by
      rcases (Finset.mem_filter.mp hn).2 with ⟨p₁, p₂, hp₁, hp₂, _, h12, hM, rfl⟩
      exact Finset.mem_image.mpr ⟨(p₁, p₂), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp₁⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp₂⟩⟩, rfl⟩
    have hP_card : P.card = Nat.primeCounting M := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    calc (b2LoSet (b2L X) M (b2N X)).card
        ≤ ((P ×ˢ P).image fun x ↦ x.1 * x.2).card := Finset.card_le_card hsub
      _ ≤ (P ×ˢ P).card := Finset.card_image_le
      _ = P.card ^ 2 := by rw [Finset.card_product, sq]
      _ = (Nat.primeCounting M) ^ 2 := by rw [hP_card]
  have hpnt : (Nat.primeCounting M : ℝ) ≤ 2 * (M : ℝ) / Real.log (M : ℝ) := by
    have h := hY₀ (M : ℝ) hM_ge_Y0
    have hM_cnt : ((Finset.Icc 1 M).filter Nat.Prime).card = Nat.primeCounting M := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨by omega, hp⟩, fun ⟨h2, hp⟩ ↦ ⟨⟨hp.one_le, by omega⟩, hp⟩⟩
    rw [Nat.floor_natCast, hM_cnt] at h; linarith
  have hlogM_ge : (1 / 4 : ℝ) * Real.log X ≤ Real.log (M : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hM_ge
    rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hX_pos.le] at h1
    have hlog4 : Real.log 4 ≤ 2 := by
      have : (4 : ℝ) ≤ Real.exp 2 := by
        have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
        rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
    linarith
  have hpnt2 : (Nat.primeCounting M : ℝ) ≤ 8 * Real.sqrt X / Real.log X := by
    calc (Nat.primeCounting M : ℝ) ≤ 2 * (M : ℝ) / Real.log (M : ℝ) := hpnt
      _ ≤ 2 * Real.sqrt X / ((1 / 4 : ℝ) * Real.log X) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hM_le zero_le_two) (by positivity) hlogM_ge
      _ = 8 * Real.sqrt X / Real.log X := by ring
  have hsq : ((b2LoSet (b2L X) M (b2N X)).card : ℝ) ≤ 64 * X / (Real.log X) ^ 2 := by
    calc ((b2LoSet (b2L X) M (b2N X)).card : ℝ)
        ≤ (Nat.primeCounting M : ℝ) ^ 2 := by exact_mod_cast hcard_sq
      _ ≤ (8 * Real.sqrt X / Real.log X) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hpnt2 2
      _ = 64 * X / (Real.log X) ^ 2 := by rw [div_pow, mul_pow, Real.sq_sqrt hX_pos.le]; norm_num
  have hbig : 1000 / ε ≤ Real.log X := (le_max_right _ _).trans hlogX_max
  have h128 : 128 ≤ ε * Real.log X := by linarith [(div_le_iff₀ hε).mp hbig]
  refine hsq.trans ?_
  rw [show ε * (X / (2 * Real.log X)) = (ε * X) / (2 * Real.log X) by ring,
    div_le_div_iff₀ (sq_pos_of_pos hlogX_pos) (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left h128 (show 0 ≤ X * Real.log X by positivity)
  linarith [show X * Real.log X * 128 = 64 * X * (2 * Real.log X) by ring,
    show X * Real.log X * (ε * Real.log X) = ε * X * (Real.log X) ^ 2 by ring]

/-! ### 3. Unconditional Bombieri–Vinogradov for `b2HiSet` and `b2LoSet` (`Q = ⌊X^(4995/10000)⌋₊`) -/

private lemma norm_b2Hi_le_sw {L M N M_star d : ℕ}
    (hL : 3 ≤ L) (hL_le_M : L ≤ M) (hN : 1 ≤ N) (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) {B_sw C_sw c₃ : ℝ}
    (hB_sw : 0 < B_sw) (hC_sw : 0 < C_sw) (hc₃ : 0 < c₃)
    (hSW : ∀ (x : ℝ), 2 ≤ x → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ B_sw →
      ∀ (b : ℤ), IsCoprime b (q : ℤ) →
        |(Nat.primeCountingMod x q b : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ)| ≤
          C_sw * x * Real.exp (-c₃ * Real.sqrt (Real.log x)))
    (hdM : (d : ℝ) ≤ (Real.log (M : ℝ)) ^ B_sw) :
    ‖b2BilinearSum N (b2Alpha L M) (b2BetaHi M M_star) χ‖ ≤
      2 * (d : ℝ) * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
        Real.exp (-c₃ * Real.sqrt (Real.log (M : ℝ))) := by
  have hM2 : 2 ≤ M := by omega
  have hrew : b2BilinearSum N (b2Alpha L M) (b2BetaHi M M_star) χ =
      ∑ m ∈ Finset.Icc 1 N, b2Alpha L M m * χ (m : ZMod d) *
        ∑ p₂ ∈ (Finset.Ioc M (min M_star (N / m))).filter Nat.Prime, χ (p₂ : ZMod d) := by
    dsimp only [b2BilinearSum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [Finset.mul_sum]
    simp_rw [Finset.sum_filter]
    have hsub : Finset.Ioc M (min M_star (N / m)) ⊆ Finset.Icc 1 N := fun r hr ↦ by
      rcases Finset.mem_Ioc.mp hr with ⟨hr1, hr2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, (hr2.trans (min_le_right _ _)).trans (Nat.div_le_self N m)⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rcases Finset.mem_Ioc.mp hr with ⟨hr1, hr2⟩
      have hrm : m * r ≤ N := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm1).mp (hr2.trans (min_le_right _ _))
      have hrM : r ≤ M_star := hr2.trans (min_le_left _ _)
      dsimp only [b2BetaHi]
      by_cases hp : r.Prime
      · simp only [hrm, ↓reduceIte, hp, hr1, hrM, and_self, mul_one, Nat.cast_mul, map_mul]; ring
      · simp [hp]
    · intro r _ hnot
      rw [Finset.mem_Ioc] at hnot
      by_cases hmr : m * r ≤ N
      · simp only [hmr, ↓reduceIte]
        have hβ0 : b2BetaHi M M_star r = 0 := by
          dsimp only [b2BetaHi]; rw [ite_eq_right]
          rintro ⟨_, h1, h2⟩
          exact hnot ⟨h1, le_min h2 ((Nat.le_div_iff_mul_le hm1).mpr (by rwa [mul_comm]))⟩
        simp [hβ0]
      · simp only [hmr, ↓reduceIte]
  rw [hrew]
  have hterm : ∀ m ∈ Finset.Icc 1 N,
      ‖b2Alpha L M m * χ (m : ZMod d) *
        ∑ p₂ ∈ (Finset.Ioc M (min M_star (N / m))).filter Nat.Prime, χ (p₂ : ZMod d)‖ ≤
      2 * (d : ℝ) * C_sw * ((N : ℝ) * (m : ℝ)⁻¹) * Real.exp (-c₃ * Real.sqrt (Real.log (M : ℝ))) :=
    fun m _ ↦ by
      rw [norm_mul, norm_mul]
      have hα1 : ‖b2Alpha L M m‖ ≤ 1 := by dsimp [b2Alpha]; split_ifs <;> simp
      have h1 : ‖b2Alpha L M m‖ * ‖χ (m : ZMod d)‖ ≤ 1 :=
        (mul_le_of_le_one_left (norm_nonneg _) hα1).trans (DirichletCharacter.norm_le_one χ _)
      refine (mul_le_of_le_one_left (norm_nonneg _) h1).trans ?_
      by_cases hle : M ≤ min M_star (N / m)
      · have hsw := norm_sum_Ioc_prime_char_le_sw hd hχ hB_sw hC_sw hc₃ hSW hM2 hle hdM
        have hU : ((min M_star (N / m) : ℕ) : ℝ) ≤ (N : ℝ) * (m : ℝ)⁻¹ := by
          rw [← div_eq_mul_inv]
          exact (Nat.cast_le.mpr (min_le_right _ _)).trans Nat.cast_div_le
        exact hsw.trans (by gcongr)
      · rw [Finset.Ioc_eq_empty_of_le (le_of_not_ge hle), Finset.filter_empty, Finset.sum_empty, norm_zero]
        positivity
  calc ‖∑ m ∈ Finset.Icc 1 N, _‖ ≤ ∑ m ∈ Finset.Icc 1 N, _ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 N,
          (2 * (d : ℝ) * C_sw * (N : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (M : ℝ)))) * (m : ℝ)⁻¹ :=
        Finset.sum_le_sum fun m hm ↦ (hterm m hm).trans_eq (by ring)
    _ = (2 * (d : ℝ) * C_sw * (N : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (M : ℝ)))) *
          ∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ := by rw [← Finset.mul_sum]
    _ ≤ (2 * (d : ℝ) * C_sw * (N : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (M : ℝ)))) *
          (Real.log (N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_le_log_add_one hN) (by positivity)
    _ = 2 * (d : ℝ) * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
          Real.exp (-c₃ * Real.sqrt (Real.log (M : ℝ))) := by ring

private lemma norm_b2Lo_le_sw {L M N d : ℕ}
    (hL : 3 ≤ L) (hL_le_M : L ≤ M) (hN : 1 ≤ N) (hM_sq : M * M ≤ N) (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) {B_sw C_sw c₃ : ℝ}
    (hB_sw : 0 < B_sw) (hC_sw : 0 < C_sw) (hc₃ : 0 < c₃)
    (hSW : ∀ (x : ℝ), 2 ≤ x → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ B_sw →
      ∀ (b : ℤ), IsCoprime b (q : ℤ) →
        |(Nat.primeCountingMod x q b : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ)| ≤
          C_sw * x * Real.exp (-c₃ * Real.sqrt (Real.log x)))
    (hdL : (d : ℝ) ≤ (Real.log ((L - 1 : ℕ) : ℝ)) ^ B_sw) :
    ‖b2BilinearSum N (b2Alpha L M) (b2Alpha L M) χ‖ ≤
      2 * (d : ℝ) * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
        Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ))) := by
  have hL1_ge2 : 2 ≤ L - 1 := by omega
  have hL1_le_M : L - 1 ≤ M := by omega
  have hrew : b2BilinearSum N (b2Alpha L M) (b2Alpha L M) χ =
      ∑ m ∈ Finset.Icc 1 N, b2Alpha L M m * χ (m : ZMod d) *
        ∑ p₂ ∈ (Finset.Ioc (L - 1) M).filter Nat.Prime, χ (p₂ : ZMod d) := by
    dsimp only [b2BilinearSum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mul_sum]
    simp_rw [Finset.sum_filter]
    by_cases hmA : m.Prime ∧ L ≤ m ∧ m ≤ M
    · have hsub : Finset.Ioc (L - 1) M ⊆ Finset.Icc 1 N := fun r hr ↦ by
        rcases Finset.mem_Ioc.mp hr with ⟨hr1, hr2⟩
        have hmul : m * r ≤ N := (Nat.mul_le_mul hmA.2.2 hr2).trans hM_sq
        exact Finset.mem_Icc.mpr ⟨by omega, (Nat.le_mul_of_pos_left r hmA.1.pos).trans hmul⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        rcases Finset.mem_Ioc.mp hr with ⟨hr1, hr2⟩
        have hmr : m * r ≤ N := (Nat.mul_le_mul hmA.2.2 hr2).trans hM_sq
        dsimp only [b2Alpha]
        by_cases hp : r.Prime
        · simp only [hmr, ↓reduceIte, hmA, hp, show L ≤ r by omega, hr2, and_self,
            one_mul, mul_one, Nat.cast_mul, map_mul]
        · simp [hp]
      · intro r _ hnot
        rw [Finset.mem_Ioc] at hnot
        by_cases hmr : m * r ≤ N
        · simp only [hmr, ↓reduceIte]
          have hβ0 : b2Alpha L M r = 0 := by
            dsimp only [b2Alpha]; rw [ite_eq_right]
            rintro ⟨_, h1, h2⟩; exact hnot ⟨by omega, h2⟩
          simp [hβ0]
        · simp only [hmr, ↓reduceIte]
    · have hα0 : b2Alpha L M m = 0 := by dsimp [b2Alpha]; exact ite_eq_right hmA
      simp [hα0]
  rw [hrew]
  have hsw := norm_sum_Ioc_prime_char_le_sw hd hχ hB_sw hC_sw hc₃ hSW hL1_ge2 hL1_le_M hdL
  have hterm : ∀ m ∈ Finset.Icc 1 N,
      ‖b2Alpha L M m * χ (m : ZMod d) *
        ∑ p₂ ∈ (Finset.Ioc (L - 1) M).filter Nat.Prime, χ (p₂ : ZMod d)‖ ≤
      2 * (d : ℝ) * C_sw * ((N : ℝ) * (m : ℝ)⁻¹) *
        Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ))) := fun m hm ↦ by
    by_cases hmA : m.Prime ∧ L ≤ m ∧ m ≤ M
    · rw [norm_mul, norm_mul]
      have hα1 : ‖b2Alpha L M m‖ ≤ 1 := by dsimp [b2Alpha]; split_ifs; simp
      have h1 : ‖b2Alpha L M m‖ * ‖χ (m : ZMod d)‖ ≤ 1 :=
        (mul_le_of_le_one_left (norm_nonneg _) hα1).trans (DirichletCharacter.norm_le_one χ _)
      refine (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hsw.trans ?_)
      have hM_le : (M : ℝ) ≤ (N : ℝ) * (m : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (Nat.cast_pos.mpr hmA.1.pos)]
        exact_mod_cast (Nat.mul_le_mul_left M hmA.2.2).trans hM_sq
      gcongr
    · have hα0 : b2Alpha L M m = 0 := by dsimp [b2Alpha]; exact ite_eq_right hmA
      simp only [hα0, zero_mul, norm_zero]; positivity
  calc ‖∑ m ∈ Finset.Icc 1 N, _‖ ≤ ∑ m ∈ Finset.Icc 1 N, _ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 N,
          (2 * (d : ℝ) * C_sw * (N : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ)))) *
            (m : ℝ)⁻¹ := Finset.sum_le_sum fun m hm ↦ (hterm m hm).trans_eq (by ring)
    _ = (2 * (d : ℝ) * C_sw * (N : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ)))) *
          ∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ := by rw [← Finset.mul_sum]
    _ ≤ (2 * (d : ℝ) * C_sw * (N : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ)))) *
          (Real.log (N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_le_log_add_one hN) (by positivity)
    _ = 2 * (d : ℝ) * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
          Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ))) := by ring

/-- Large-conductor primitive bilinear bound via `LargeSieve.compositeModulus_globalBilinear_le`. -/
private lemma b2_bv_large_conductors {X B_sw : ℝ}
    {L N Q P₀ M_star : ℕ} {α β : ℕ → ℂ}
    (hX_ge : 1000 ≤ X) (hlogX : 64 ≤ Real.log X)
    (hB_sw : B_sw = 11)
    (hL_2 : 2 ≤ L) (hMstar_r : (M_star : ℝ) ≤ X ^ (3 / 4 : ℝ))
    (hMstar_le_N : M_star ≤ N)
    (hN_le : (N : ℝ) ≤ X / 2) (hN_16 : 16 ≤ N)
    (hQ_le : (Q : ℝ) ≤ X ^ (4995 / 10000 : ℝ)) (hQ_le_N : Q ≤ N)
    (hP₀_ge1 : 1 ≤ P₀) (hP₀_ge : (1 / (2 * (9 : ℝ) ^ B_sw)) * (Real.log X) ^ B_sw ≤ (P₀ : ℝ))
    (hlog_pow : (Real.log X) ^ (15 : ℝ) ≤ X ^ (1 / 4000 : ℝ))
    (hlog_const : 10 ^ 8 * (9 : ℝ) ^ B_sw ≤ (Real.log X) ^ (3 : ℝ))
    (hα_supp : ∀ m : ℕ, m < L ∨ M_star < m → α m = 0)
    (hβ_supp : ∀ r : ℕ, M_star < r → β r = 0)
    (hα_norm : ∀ m : ℕ, ‖α m‖ ≤ 1) (hβ_norm : ∀ r : ℕ, ‖β r‖ ≤ 1) :
    (8 * Real.log X) *
      (∑ d ∈ Finset.Ioc P₀ Q, (d.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
          ‖b2BilinearSum N α β χ‖) ≤
      X / (4 * (Real.log X) ^ (3 : ℝ)) := by
  have hX_pos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  have hls := LargeSieve.compositeModulus_globalBilinear_le (N := N) (P₀ := P₀) (Q₀ := Q)
    (M_min := L - 1) (M_star := M_star) hP₀_ge1 (by omega) α β
    (B_α := 1) (B_β := 1) zero_le_one zero_le_one (fun m hm ↦ hα_supp m (by omega)) hβ_supp
    (fun M _ ↦ by
      calc ∑ m ∈ Finset.Icc 1 M, ‖α m‖ ^ 2
          ≤ ∑ _m ∈ Finset.Icc 1 M, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ by
            have := hα_norm m; nlinarith [norm_nonneg (α m)]
        _ = 1 * (M : ℝ) := by simp)
    (fun K _ ↦ by
      calc ∑ k ∈ Finset.Icc 1 K, ‖β k‖ ^ 2
          ≤ ∑ _k ∈ Finset.Icc 1 K, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
            have := hβ_norm k; nlinarith [norm_nonneg (β k)]
        _ = 1 * (K : ℝ) := by simp)
  rw [mul_one, Real.sqrt_one, mul_one] at hls
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log X :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (hN_le.trans (by linarith))
  have hlM : ((Nat.log 2 M_star + 2 : ℕ) : ℝ) ≤ 5 * Real.log X :=
    (nat_log_two_add_two_le_five_log hN_16 hMstar_le_N).trans (by linarith)
  have hlN : ((Nat.log 2 N + 2 : ℕ) : ℝ) ≤ 5 * Real.log X :=
    (nat_log_two_add_two_le_five_log hN_16 le_rfl).trans (by linarith)
  have hlQ : ((Nat.log 2 Q + 1 : ℕ) : ℝ) ≤ 5 * Real.log X :=
    (Nat.cast_le.mpr (by omega : Nat.log 2 Q + 1 ≤ Nat.log 2 Q + 2)).trans
      ((nat_log_two_add_two_le_five_log hN_16 hQ_le_N).trans (by linarith))
  have hpref : 64 * ((Nat.log 2 M_star + 2 : ℕ) : ℝ) *
      (((Nat.log 2 N + 2 : ℕ) : ℝ) ^ 2 * ((Nat.log 2 Q + 1 : ℕ) : ℝ)) ≤
      40000 * (Real.log X) ^ 4 := by
    calc _ ≤ 64 * (5 * Real.log X) * ((5 * Real.log X) ^ 2 * (5 * Real.log X)) := by gcongr
      _ = 40000 * (Real.log X) ^ 4 := by ring
  have ht1 : (N : ℝ) / (P₀ : ℝ) ≤ X * (9 : ℝ) ^ B_sw / (Real.log X) ^ B_sw := by
    have h1 : (N : ℝ) / (P₀ : ℝ) ≤ (X / 2) / ((1 / (2 * (9 : ℝ) ^ B_sw)) * (Real.log X) ^ B_sw) :=
      div_le_div₀ (by positivity) hN_le (by positivity) hP₀_ge
    linarith [show (X / 2) / ((1 / (2 * (9 : ℝ) ^ B_sw)) * (Real.log X) ^ B_sw) =
      X * (9 : ℝ) ^ B_sw / (Real.log X) ^ B_sw by field_simp [show (Real.log X) ^ B_sw ≠ 0 by positivity]]
  have ht2 : 2 * Real.sqrt ((N : ℝ) * (M_star : ℝ)) ≤ 2 * X ^ (1 - (1 / 2000 : ℝ)) := by
    have hprod : (N : ℝ) * (M_star : ℝ) ≤ X ^ (7 / 4 : ℝ) := by
      calc (N : ℝ) * (M_star : ℝ) ≤ X * X ^ (3 / 4 : ℝ) := by gcongr; linarith
        _ = X ^ (1 : ℝ) * X ^ (3 / 4 : ℝ) := by rw [Real.rpow_one]
        _ = X ^ (7 / 4 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
    have hsq : Real.sqrt ((N : ℝ) * (M_star : ℝ)) ≤ X ^ (7 / 8 : ℝ) := by
      calc _ ≤ Real.sqrt (X ^ (7 / 4 : ℝ)) := Real.sqrt_le_sqrt hprod
        _ = X ^ (7 / 8 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]; norm_num
    exact mul_le_mul_of_nonneg_left
      (hsq.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))) zero_le_two
  have ht3 : (Q : ℝ) * Real.sqrt (N : ℝ) ≤ X ^ (1 - (1 / 2000 : ℝ)) := by
    have hsqN : Real.sqrt (N : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith)
    calc (Q : ℝ) * Real.sqrt (N : ℝ) ≤ X ^ (4995 / 10000 : ℝ) * X ^ (1 / 2 : ℝ) := by gcongr
      _ = X ^ (1 - (1 / 2000 : ℝ)) := by rw [← Real.rpow_add hX_pos]; norm_num
  have hpart1 : 320000 * (Real.log X) ^ 5 * (X * (9 : ℝ) ^ B_sw / (Real.log X) ^ B_sw) ≤
      X / (8 * (Real.log X) ^ (3 : ℝ)) := by
    have h1 : 320000 * (9 : ℝ) ^ B_sw * (Real.log X) ^ 5 * (8 * (Real.log X) ^ (3 : ℝ)) ≤
        (Real.log X) ^ B_sw := by
      have hc : 2560000 * (9 : ℝ) ^ B_sw ≤ (Real.log X) ^ (3 : ℝ) := by
        have h9pos : (0 : ℝ) ≤ (9 : ℝ) ^ B_sw := by positivity
        linarith
      calc 320000 * (9 : ℝ) ^ B_sw * (Real.log X) ^ 5 * (8 * (Real.log X) ^ (3 : ℝ))
          = (2560000 * (9 : ℝ) ^ B_sw) * (Real.log X) ^ (5 : ℝ) * (Real.log X) ^ (3 : ℝ) := by
            rw [show (Real.log X) ^ (5 : ℝ) = (Real.log X) ^ (5 : ℕ) by
              exact_mod_cast (Real.rpow_natCast (Real.log X) 5)]; ring
        _ ≤ (Real.log X) ^ (3 : ℝ) * (Real.log X) ^ (5 : ℝ) * (Real.log X) ^ (3 : ℝ) := by gcongr
        _ = (Real.log X) ^ B_sw := by
            rw [← Real.rpow_add hlogX_pos, ← Real.rpow_add hlogX_pos, hB_sw]; norm_num
    have hdiv : 320000 * (9 : ℝ) ^ B_sw * (Real.log X) ^ 5 / (Real.log X) ^ B_sw ≤
        1 / (8 * (Real.log X) ^ (3 : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    calc _ = (320000 * (9 : ℝ) ^ B_sw * (Real.log X) ^ 5 / (Real.log X) ^ B_sw) * X := by ring
      _ ≤ (1 / (8 * (Real.log X) ^ (3 : ℝ))) * X := mul_le_mul_of_nonneg_right hdiv hX_pos.le
      _ = X / (8 * (Real.log X) ^ (3 : ℝ)) := by ring
  have hpart2 : 320000 * (Real.log X) ^ 5 * (3 * X ^ (1 - (1 / 2000 : ℝ))) ≤
      X / (8 * (Real.log X) ^ (3 : ℝ)) := by
    have hc : (7680000 : ℝ) ≤ (Real.log X) ^ (7 : ℝ) := by
      have h64_4 : (64 : ℝ) ^ (4 : ℕ) ≤ (Real.log X) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hlogX 4
      have h64' : (7680000 : ℝ) ≤ (Real.log X) ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        linarith [h64_4, show (7680000 : ℝ) ≤ (64 : ℝ) ^ (4 : ℕ) by norm_num]
      exact h64'.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have hnum : 7680000 * (Real.log X) ^ 5 * (Real.log X) ^ (3 : ℝ) ≤ X ^ (1 / 2000 : ℝ) := by
      calc 7680000 * (Real.log X) ^ 5 * (Real.log X) ^ (3 : ℝ)
          ≤ (Real.log X) ^ (7 : ℝ) * (Real.log X) ^ (5 : ℝ) * (Real.log X) ^ (3 : ℝ) := by
            rw [show (Real.log X) ^ (5 : ℝ) = (Real.log X) ^ (5 : ℕ) by
              exact_mod_cast (Real.rpow_natCast (Real.log X) 5)]; gcongr
        _ = (Real.log X) ^ (15 : ℝ) := by
            rw [← Real.rpow_add hlogX_pos, ← Real.rpow_add hlogX_pos]; norm_num
        _ ≤ X ^ (1 / 4000 : ℝ) := hlog_pow
        _ ≤ X ^ (1 / 2000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have hX_split : X ^ (1 - (1 / 2000 : ℝ)) * X ^ (1 / 2000 : ℝ) = X := by
      rw [← Real.rpow_add hX_pos]; norm_num
    rw [le_div_iff₀ (by positivity)]
    calc 320000 * (Real.log X) ^ 5 * (3 * X ^ (1 - (1 / 2000 : ℝ))) * (8 * (Real.log X) ^ (3 : ℝ))
        = X ^ (1 - (1 / 2000 : ℝ)) * (7680000 * (Real.log X) ^ 5 * (Real.log X) ^ (3 : ℝ)) := by ring
      _ ≤ X ^ (1 - (1 / 2000 : ℝ)) * X ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = X := hX_split
  have hsum_ls : (∑ d ∈ Finset.Ioc P₀ Q, (d.totient : ℝ)⁻¹ *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
        ‖b2BilinearSum N α β χ‖) ≤
      40000 * (Real.log X) ^ 4 * (X * (9 : ℝ) ^ B_sw / (Real.log X) ^ B_sw + 3 * X ^ (1 - (1 / 2000 : ℝ))) := by
    refine hls.trans ?_
    have hbr : (N : ℝ) / (P₀ : ℝ) + 2 * Real.sqrt ((N : ℝ) * (M_star : ℝ)) + (Q : ℝ) * Real.sqrt (N : ℝ) ≤
        X * (9 : ℝ) ^ B_sw / (Real.log X) ^ B_sw + 3 * X ^ (1 - (1 / 2000 : ℝ)) := by linarith
    exact mul_le_mul hpref hbr (by positivity) (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hsum_ls (by positivity : 0 ≤ 8 * Real.log X)
  linarith [hmul, hpart1, hpart2,
    show 8 * Real.log X * (40000 * (Real.log X) ^ 4 *
        (X * (9 : ℝ) ^ B_sw / (Real.log X) ^ B_sw + 3 * X ^ (1 - (1 / 2000 : ℝ)))) =
      320000 * (Real.log X) ^ 5 * (X * (9 : ℝ) ^ B_sw / (Real.log X) ^ B_sw) +
      320000 * (Real.log X) ^ 5 * (3 * X ^ (1 - (1 / 2000 : ℝ))) by ring,
    show X / (8 * (Real.log X) ^ (3 : ℝ)) + X / (8 * (Real.log X) ^ (3 : ℝ)) =
      X / (4 * (Real.log X) ^ (3 : ℝ)) by ring]

/-- **Unconditional Bombieri–Vinogradov for `b2HiSet` and `b2LoSet` simultaneously** at level
`Q = ⌊X ^ (4995 / 10000)⌋₊ < L(X)` (zero imprimitive corrections!). -/
theorem exists_b2_bombieri_vinogradov :
    ∀ᶠ X : ℝ in Filter.atTop,
      let L := b2L X
      let M := b2M X
      let N := b2N X
      let Q := ⌊X ^ (4995 / 10000 : ℝ)⌋₊
      (∑ q ∈ Finset.Icc 1 Q, setDiscrepancy (b2HiSet L M N) q ≤ X / (Real.log X) ^ (3 : ℝ)) ∧
      (∑ q ∈ Finset.Icc 1 Q, setDiscrepancy (b2LoSet L M N) q ≤ X / (Real.log X) ^ (3 : ℝ)) := by
  obtain ⟨c₃, hc₃, hSW_all⟩ := Nat.exists_abs_primeCountingMod_sub_logIntegral_le
  set B_sw : ℝ := 11
  have hB_sw : 0 < B_sw := by norm_num
  obtain ⟨C_sw, hC_sw, hSW⟩ := hSW_all B_sw hB_sw
  filter_upwards [
    eventually_ge_atTop (Real.exp (max 64 (10 ^ 8 * (9 : ℝ) ^ B_sw))),
    rpow_log_mul_exp_neg_sqrt_eventually_le (c := c₃ / 3) (A := 3 * B_sw + 6) (C := 256 * C_sw) (by positivity),
    log_rpow_eventually_le_rpow (A := 15) (δ := 1 / 4000) (by norm_num)] with X hXexp hsw_decay hlog_pow
  intro L M N Q
  have hlogX_max : max 64 (10 ^ 8 * (9 : ℝ) ^ B_sw) ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hXexp
  have hlogX : 64 ≤ Real.log X := (le_max_left _ _).trans hlogX_max
  have hlogX_pos : 0 < Real.log X := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXexp
  have hX1 : 1 ≤ X := le_trans (Real.one_le_exp (by positivity)) hXexp
  have hX2 : 2 ≤ X := by
    have h1 := (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 64)).trans
      ((Real.exp_le_exp.mpr (le_max_left _ _)).trans hXexp)
    linarith [Real.exp_one_gt_two]
  have hX_half_all : X / 4 ≤ (X - 1) / 2 := by linarith
  have hX_ge : 1000 ≤ X := by
    have : Real.exp 10 ≤ X := (Real.exp_le_exp.mpr (by norm_num : (10 : ℝ) ≤ 64)).trans
      ((Real.exp_le_exp.mpr (le_max_left _ _)).trans hXexp)
    have h210 : (1024 : ℝ) ≤ Real.exp 10 := by
      have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 10
      rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
    linarith
  have hlog_const : 10 ^ 8 * (9 : ℝ) ^ B_sw ≤ (Real.log X) ^ (3 : ℝ) := by
    have h1 : 10 ^ 8 * (9 : ℝ) ^ B_sw ≤ Real.log X := (le_max_right _ _).trans hlogX_max
    exact h1.trans (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 : ℝ) ≤ 3))
  have hN_le : (N : ℝ) ≤ X / 2 := (Nat.floor_le (by linarith)).trans (by linarith)
  have hN_ge : X / 4 ≤ (N : ℝ) := by dsimp [N, b2N]; linarith [Nat.lt_floor_add_one ((X - 1) / 2)]
  have hN_16 : 16 ≤ N := by exact_mod_cast (by linarith : (16 : ℝ) ≤ N)
  have hN_1 : 1 ≤ N := by omega
  have hQ_le : (Q : ℝ) ≤ X ^ (4995 / 10000 : ℝ) := Nat.floor_le (by positivity)
  have hQ1 : 1 ≤ Q := Nat.le_floor <| by
    have : (1 : ℝ) ≤ X ^ (4995 / 10000 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
    push_cast; exact this
  have hQ_le_N : Q ≤ N := by
    have h1 : X ^ (4995 / 10000 : ℝ) ≤ X / 4 := by
      have h4 : (4 : ℝ) ≤ X ^ (5005 / 10000 : ℝ) := by
        rw [Real.rpow_def_of_pos hX_pos]
        have h22 : (4 : ℝ) ≤ Real.exp 2 := by
          have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
        linarith [Real.exp_le_exp.mpr (by linarith : (2 : ℝ) ≤ Real.log X * (5005 / 10000))]
      have := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hX_pos.le (4995 / 10000 : ℝ))
      rw [← Real.rpow_add hX_pos, show (4995 / 10000 : ℝ) + 5005 / 10000 = 1 by norm_num, Real.rpow_one] at this
      linarith
    exact_mod_cast (hQ_le.trans (h1.trans hN_ge))
  -- Key separation: `Q < L` and `X^(4996/10000) ≤ L - 1`, so ZERO imprimitive terms!
  have hL_ge_pow : X ^ (4996 / 10000 : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by
    have h8log3 : 8 * (Real.log X) ^ 3 ≤ X ^ (1 / 4000 : ℝ) := by
      have h1 : 8 * (Real.log X) ^ 3 ≤ (Real.log X) ^ (15 : ℝ) := by
        have h8 : (8 : ℝ) ≤ Real.log X := by linarith
        calc 8 * (Real.log X) ^ 3 ≤ (Real.log X) ^ (4 : ℝ) := by
              rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith [pow_nonneg hlogX_pos.le 3]
          _ ≤ (Real.log X) ^ (15 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      exact h1.trans hlog_pow
    have h16log3 : 16 * (Real.log X) ^ 3 ≤ X ^ (1 / 4000 : ℝ) := by
      have h1 : 16 * (Real.log X) ^ 3 ≤ (Real.log X) ^ (15 : ℝ) := by
        have h16 : (16 : ℝ) ≤ Real.log X := by linarith
        calc 16 * (Real.log X) ^ 3 ≤ (Real.log X) ^ (4 : ℝ) := by
              rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith [pow_nonneg hlogX_pos.le 3]
          _ ≤ (Real.log X) ^ (15 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      exact h1.trans hlog_pow
    have hdiv_ge : 2 * X ^ (4996 / 10000 : ℝ) ≤ X ^ (4999 / 10000 : ℝ) / (8 * (Real.log X) ^ 3) := by
      rw [le_div_iff₀ (by positivity)]
      calc 2 * X ^ (4996 / 10000 : ℝ) * (8 * (Real.log X) ^ 3)
          = X ^ (4996 / 10000 : ℝ) * (16 * (Real.log X) ^ 3) := by ring
        _ ≤ X ^ (4996 / 10000 : ℝ) * X ^ (1 / 4000 : ℝ) :=
            mul_le_mul_of_nonneg_left h16log3 (by positivity)
        _ = X ^ (49985 / 100000 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
        _ ≤ X ^ (4999 / 10000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have hpow_ge2 : (2 : ℝ) ≤ X ^ (4996 / 10000 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]
      linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log X * (4996 / 10000))]
    have hL_gt : X ^ (4996 / 10000 : ℝ) + 1 ≤ (L : ℝ) := by
      dsimp [L, b2L]; linarith [Nat.lt_floor_add_one (X ^ (4999 / 10000 : ℝ) / (8 * (Real.log X) ^ 3))]
    have hL_ge2 : 2 ≤ L := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (L : ℝ))
    rw [Nat.cast_sub (by omega)]; simp; linarith
  have hQ_lt_L : Q < L := by
    have h1 : (Q : ℝ) < ((L - 1 : ℕ) : ℝ) + 1 := by
      have hpow : X ^ (4995 / 10000 : ℝ) ≤ X ^ (4996 / 10000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      linarith
    have hL1 : 1 ≤ L := by
      have : (2 : ℝ) ≤ X ^ (4996 / 10000 : ℝ) := by
        rw [Real.rpow_def_of_pos hX_pos]
        linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log X * (4996 / 10000))]
      have : 1 ≤ L - 1 := by exact_mod_cast (by linarith : (1 : ℝ) ≤ ((L - 1 : ℕ) : ℝ))
      omega
    have hcast : ((L - 1 : ℕ) : ℝ) + 1 = (L : ℝ) := by rw [Nat.cast_sub hL1]; simp
    rw [hcast] at h1; exact_mod_cast h1
  have hL_ge4 : 4 ≤ L := by
    have hpow4 : (4 : ℝ) ≤ X ^ (4996 / 10000 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]
      have h22 : (4 : ℝ) ≤ Real.exp 2 := by
        have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
        rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
      linarith [Real.exp_le_exp.mpr (by linarith : (2 : ℝ) ≤ Real.log X * (4996 / 10000))]
    have : 4 ≤ L - 1 := by exact_mod_cast hpow4.trans hL_ge_pow
    omega
  have hM_sq : M * M ≤ N := by
    have h1 : ((M * M : ℕ) : ℝ) ≤ (X - 1) / 2 := by
      push_cast
      have hM_le : (M : ℝ) ≤ Real.sqrt ((X - 1) / 2) := Nat.floor_le (by positivity)
      calc (M : ℝ) * (M : ℝ) ≤ Real.sqrt ((X - 1) / 2) * Real.sqrt ((X - 1) / 2) :=
            mul_le_mul hM_le hM_le (Nat.cast_nonneg M) (by positivity)
        _ = (X - 1) / 2 := Real.mul_self_sqrt (by positivity)
    exact Nat.le_floor h1
  have hL_le_M : L ≤ M := by
    have h1 : (L : ℝ) ≤ X ^ (4999 / 10000 : ℝ) / (8 * (Real.log X) ^ 3) := Nat.floor_le (by positivity)
    have h2 : X ^ (4999 / 10000 : ℝ) / (8 * (Real.log X) ^ 3) ≤ Real.sqrt ((X - 1) / 2) := by
      have hX_half : X / 4 ≤ (X - 1) / 2 := by linarith
      have hsq : X ^ (1 / 2 : ℝ) / 2 ≤ Real.sqrt ((X - 1) / 2) := by
        rw [← Real.sqrt_eq_rpow, show Real.sqrt X / 2 = Real.sqrt (X / 4) by
          rw [Real.sqrt_div hX_pos.le, show Real.sqrt 4 = 2 by norm_num]]
        exact Real.sqrt_le_sqrt hX_half
      have hden_ge : 2 ≤ 8 * (Real.log X) ^ 3 := by nlinarith [pow_nonneg hlogX_pos.le 2]
      exact (div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
        (by norm_num) hden_ge).trans hsq
    exact Nat.le_floor (h1.trans h2)
  set M_star : ℕ := N / L
  have hM_le_Mstar : M ≤ M_star :=
    (Nat.le_div_iff_mul_le (by omega)).mpr ((Nat.mul_le_mul_left M hL_le_M).trans hM_sq)
  have hMstar_r : (M_star : ℝ) ≤ X ^ (3 / 4 : ℝ) := by
    have h1 : (M_star : ℝ) ≤ (N : ℝ) / (L : ℝ) := Nat.cast_div_le
    have hL_ge : X ^ (4996 / 10000 : ℝ) ≤ (L : ℝ) := hL_ge_pow.trans (Nat.cast_le.mpr (by omega))
    have h2 : (N : ℝ) / (L : ℝ) ≤ X / X ^ (4996 / 10000 : ℝ) :=
      div_le_div₀ hX_pos.le (hN_le.trans (by linarith)) (by positivity) hL_ge
    have h3 : X / X ^ (4996 / 10000 : ℝ) = X ^ (5004 / 10000 : ℝ) := by
      rw [div_eq_iff (by positivity), ← Real.rpow_add hX_pos]; norm_num
    exact (h1.trans h2).trans (h3 ▸ Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  have hlogL1_ge : (1 / 9 : ℝ) * Real.log X ≤ Real.log ((L - 1 : ℕ) : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hL_ge_pow
    rw [Real.log_rpow hX_pos] at h1; linarith
  have hlogL1_le_M : Real.log ((L - 1 : ℕ) : ℝ) ≤ Real.log (M : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
  have hlogL1_le_X : Real.log ((L - 1 : ℕ) : ℝ) ≤ Real.log X := by
    have h1 : ((L - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by
      have := (Nat.le_mul_of_pos_right M (by omega : 0 < M)).trans hM_sq; omega)
    exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (h1.trans (hN_le.trans (by linarith)))
  have hlogQ_le : Real.log (Q : ℝ) ≤ Real.log X :=
    Real.log_le_log (Nat.cast_pos.mpr hQ1) ((Nat.cast_le.mpr hQ_le_N).trans (hN_le.trans (by linarith)))
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log X :=
    Real.log_le_log (Nat.cast_pos.mpr hN_1) (hN_le.trans (by linarith))
  set P₀ : ℕ := ⌊(Real.log ((L - 1 : ℕ) : ℝ)) ^ B_sw⌋₊
  have hlogL1_2 : 2 ≤ Real.log ((L - 1 : ℕ) : ℝ) := by linarith
  have hP₀_ge1 : 1 ≤ P₀ := Nat.le_floor <| by
    have := (Real.rpow_le_rpow_of_exponent_le one_le_two (by dsimp [B_sw]; norm_num : (1 : ℝ) ≤ B_sw)).trans
      (Real.rpow_le_rpow (by positivity) hlogL1_2 hB_sw.le)
    rw [Real.rpow_one] at this; push_cast; linarith
  have hP₀_le : (P₀ : ℝ) ≤ (Real.log ((L - 1 : ℕ) : ℝ)) ^ B_sw := Nat.floor_le (by positivity)
  have hP₀_ge : (1 / (2 * (9 : ℝ) ^ B_sw)) * (Real.log X) ^ B_sw ≤ (P₀ : ℝ) := by
    have h1 : (Real.log ((L - 1 : ℕ) : ℝ)) ^ B_sw / 2 ≤ (P₀ : ℝ) := by
      set y : ℝ := (Real.log ((L - 1 : ℕ) : ℝ)) ^ B_sw
      have h2 : (2 : ℝ) ≤ y := by
        have := (Real.rpow_le_rpow_of_exponent_le one_le_two (by dsimp [B_sw]; norm_num : (1 : ℝ) ≤ B_sw)).trans
          (Real.rpow_le_rpow (by positivity) hlogL1_2 hB_sw.le)
        simpa [y] using this
      have hfl : y < (P₀ : ℝ) + 1 := Nat.lt_floor_add_one y
      linarith only [h2, hfl]
    have h2 : ((1 / 9 : ℝ) * Real.log X) ^ B_sw ≤ (Real.log ((L - 1 : ℕ) : ℝ)) ^ B_sw :=
      Real.rpow_le_rpow (by positivity) hlogL1_ge hB_sw.le
    rw [Real.mul_rpow (by positivity) hlogX_pos.le, one_div, Real.inv_rpow (by norm_num)] at h2
    nlinarith only [h1, h2, show (1 / (2 * (9 : ℝ) ^ B_sw)) * (Real.log X) ^ B_sw =
      (((9 : ℝ) ^ B_sw)⁻¹ * (Real.log X) ^ B_sw) / 2 by ring]
  let prim (d : ℕ) :=
    (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive
  -- Shared small-conductor decay helper:
  have hsw_small : (8 * Real.log X) * (2 * (P₀ : ℝ) ^ 2 * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
      Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ)))) ≤ X / (4 * (Real.log X) ^ (3 : ℝ)) := by
    have hsq : (1 / 3 : ℝ) * Real.sqrt (Real.log X) ≤ Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ)) := by
      calc (1 / 3 : ℝ) * Real.sqrt (Real.log X) = Real.sqrt ((1 / 9 : ℝ) * Real.log X) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 9 : ℝ) = 1 / 3 by
              rw [Real.sqrt_div (by norm_num), Real.sqrt_one, show (9 : ℝ) = 3 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]]
        _ ≤ Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ)) := Real.sqrt_le_sqrt hlogL1_ge
    have hexp : Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ))) ≤
        Real.exp (-(c₃ / 3) * Real.sqrt (Real.log X)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hsq, hc₃])
    have hP₀_X : (P₀ : ℝ) ≤ (Real.log X) ^ B_sw :=
      hP₀_le.trans (Real.rpow_le_rpow (by positivity) hlogL1_le_X hB_sw.le)
    have hpow_le : (Real.log X) ^ (2 * B_sw + 5) ≤ (Real.log X) ^ (3 * B_sw + 6) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [le_div_iff₀ (by positivity)]
    calc (8 * Real.log X) * (2 * (P₀ : ℝ) ^ 2 * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
            Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ)))) * (4 * (Real.log X) ^ (3 : ℝ))
        ≤ (8 * Real.log X) * (2 * ((Real.log X) ^ B_sw) ^ 2 * C_sw * X * (2 * Real.log X) *
            Real.exp (-(c₃ / 3) * Real.sqrt (Real.log X))) * (4 * (Real.log X) ^ (3 : ℝ)) := by
          gcongr <;> linarith
      _ = X * (128 * C_sw * (Real.log X) ^ (2 * B_sw + 5) *
            Real.exp (-(c₃ / 3) * Real.sqrt (Real.log X))) := by
          have hsq' : ((Real.log X) ^ B_sw) ^ 2 = (Real.log X) ^ (2 * B_sw) := by
            rw [← Real.rpow_natCast ((Real.log X) ^ B_sw) 2, ← Real.rpow_mul hlogX_pos.le]; congr 1; ring
          have h5' : (Real.log X) ^ (2 * B_sw) * (Real.log X) * (Real.log X) * (Real.log X) ^ (3 : ℝ) =
              (Real.log X) ^ (2 * B_sw + 5) := by
            calc (Real.log X) ^ (2 * B_sw) * (Real.log X) * (Real.log X) * (Real.log X) ^ (3 : ℝ)
                = (Real.log X) ^ (2 * B_sw) * (Real.log X) ^ (1 : ℝ) * (Real.log X) ^ (1 : ℝ) *
                    (Real.log X) ^ (3 : ℝ) := by simp only [Real.rpow_one]
              _ = (Real.log X) ^ (2 * B_sw + 1 + 1 + 3) := by
                  rw [← Real.rpow_add hlogX_pos, ← Real.rpow_add hlogX_pos, ← Real.rpow_add hlogX_pos]
              _ = (Real.log X) ^ (2 * B_sw + 5) := by congr 1; ring
          rw [hsq']; linear_combination 128 * C_sw * X * Real.exp (-(c₃ / 3) * Real.sqrt (Real.log X)) * h5'
      _ ≤ X * (256 * C_sw * (Real.log X) ^ (3 * B_sw + 6) *
            Real.exp (-(c₃ / 3) * Real.sqrt (Real.log X))) := by gcongr; linarith
      _ ≤ X * 1 := mul_le_mul_of_nonneg_left hsw_decay hX_pos.le
      _ = X := mul_one X
  constructor
  · -- Part 1: `b2HiSet`
    let f (d : ℕ) : ℝ := ∑ χ ∈ prim d, ‖b2BilinearSum N (b2Alpha L M) (b2BetaHi M M_star) χ‖
    have hf_nn : ∀ d, 0 ≤ f d := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hq_le : ∑ q ∈ Finset.Icc 1 Q, setDiscrepancy (b2HiSet L M N) q ≤
        ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors.erase 1, f d :=
      Finset.sum_le_sum fun q hq ↦ by
        have hq1 := (Finset.mem_Icc.mp hq).1; have hqQ := (Finset.mem_Icc.mp hq).2
        have h := setDiscrepancy_le_conductor_of_coprime (S := b2HiSet L M N) hq1
          ((b2_coprime_of_lt_L (by omega : q < L) hq1).1)
        refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ ↦
          Finset.sum_le_sum fun χ _ ↦ ?_) (by positivity))
        rw [sum_b2HiSet_eq_bilinear (by omega) le_rfl χ]
    have hdiv := Chebyshev.sum_Icc_inv_totient_sum_divisors_erase_one_le hQ1 hf_nn
    have hsm : (8 * Real.log X) * ∑ d ∈ Finset.Icc 2 (min Q P₀), (d.totient : ℝ)⁻¹ * f d ≤
        X / (4 * (Real.log X) ^ (3 : ℝ)) := by
      have hper : ∀ d ∈ Finset.Icc 2 (min Q P₀), (d.totient : ℝ)⁻¹ * f d ≤
          2 * (P₀ : ℝ) * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
            Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ))) := fun d hd ↦ by
        have hd2 := (Finset.mem_Icc.mp hd).1
        have hdP₀ := (Finset.mem_Icc.mp hd).2.trans (min_le_right _ _)
        have hdM : (d : ℝ) ≤ (Real.log (M : ℝ)) ^ B_sw :=
          ((Nat.cast_le.mpr hdP₀).trans hP₀_le).trans (Real.rpow_le_rpow (by positivity) hlogL1_le_M hB_sw.le)
        have hchi : ∀ χ ∈ prim d, ‖b2BilinearSum N (b2Alpha L M) (b2BetaHi M M_star) χ‖ ≤
            2 * (P₀ : ℝ) * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
              Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ))) := fun χ hχ ↦ by
          have : NeZero d := ⟨by omega⟩
          have hχ_ne : χ ≠ 1 := fun h1 ↦ by
            have hc1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mp h1
            rw [(DirichletCharacter.isPrimitive_def χ).mp (Finset.mem_filter.mp hχ).2] at hc1; omega
          have h1 := norm_b2Hi_le_sw (L := L) (M := M) (N := N) (M_star := M_star)
            (by omega) hL_le_M hN_1 hd2 hχ_ne hB_sw hC_sw hc₃ hSW hdM
          have hexp : Real.exp (-c₃ * Real.sqrt (Real.log (M : ℝ))) ≤
              Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hlogL1_le_M) (by linarith))
          have hlogN1_nn : 0 ≤ Real.log (N : ℝ) + 1 :=
            by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN_1)]
          exact h1.trans (by gcongr)
        calc (d.totient : ℝ)⁻¹ * f d
            ≤ (d.totient : ℝ)⁻¹ * (((prim d).card : ℝ) *
                (2 * (P₀ : ℝ) * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
                  Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ))))) :=
              mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hchi).trans_eq (by simp)) (by positivity)
          _ = ((d.totient : ℝ)⁻¹ * ((prim d).card : ℝ)) * _ := by ring
          _ ≤ 1 * _ := mul_le_mul_of_nonneg_right
              (Chebyshev.inv_totient_mul_card_primitive_le_one (by omega : 1 ≤ d)) (by positivity)
          _ = _ := one_mul _
      calc (8 * Real.log X) * ∑ d ∈ Finset.Icc 2 (min Q P₀), (d.totient : ℝ)⁻¹ * f d
          ≤ (8 * Real.log X) * (((Finset.Icc 2 (min Q P₀)).card : ℝ) *
              (2 * (P₀ : ℝ) * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
                Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ))))) :=
            mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hper).trans_eq (by simp)) (by positivity)
        _ ≤ (8 * Real.log X) * (2 * (P₀ : ℝ) ^ 2 * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
              Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ)))) := by
            have hcard : ((Finset.Icc 2 (min Q P₀)).card : ℝ) ≤ (P₀ : ℝ) := by
              exact_mod_cast (show (Finset.Icc 2 (min Q P₀)).card ≤ P₀ by rw [Nat.card_Icc]; omega)
            have h1 : ((Finset.Icc 2 (min Q P₀)).card : ℝ) * (2 * (P₀ : ℝ) * C_sw * (N : ℝ) *
                (Real.log (N : ℝ) + 1) * Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ)))) ≤
                (P₀ : ℝ) * (2 * (P₀ : ℝ) * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
                  Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
            exact mul_le_mul_of_nonneg_left (h1.trans_eq (by ring)) (by positivity)
        _ ≤ X / (4 * (Real.log X) ^ (3 : ℝ)) := hsw_small
    have hlg : (8 * Real.log X) * ∑ d ∈ Finset.Ioc P₀ Q, (d.totient : ℝ)⁻¹ * f d ≤
        X / (4 * (Real.log X) ^ (3 : ℝ)) :=
      b2_bv_large_conductors hX_ge hlogX rfl (show 2 ≤ L by omega) hMstar_r (Nat.div_le_self N L) hN_le hN_16
        hQ_le hQ_le_N hP₀_ge1 hP₀_ge hlog_pow hlog_const
        (fun m hm ↦ by dsimp [b2Alpha]; rw [ite_eq_right]; rintro ⟨_, h1, h2⟩; rcases hm with h | h <;> omega)
        (fun r hr ↦ by dsimp [b2BetaHi]; rw [ite_eq_right]; rintro ⟨_, _, h2⟩; omega)
        (fun m ↦ by dsimp [b2Alpha]; split_ifs <;> simp)
        (fun r ↦ by dsimp [b2BetaHi]; split_ifs <;> simp)
    have hsplit : ∑ d ∈ Finset.Icc 2 Q, (d.totient : ℝ)⁻¹ * f d =
        (∑ d ∈ Finset.Icc 2 (min Q P₀), (d.totient : ℝ)⁻¹ * f d) +
        (∑ d ∈ Finset.Ioc P₀ Q, (d.totient : ℝ)⁻¹ * f d) := by
      have hu : Finset.Icc 2 Q = Finset.Icc 2 (min Q P₀) ∪ Finset.Ioc P₀ Q := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hd : Disjoint (Finset.Icc 2 (min Q P₀)) (Finset.Ioc P₀ Q) :=
        Finset.disjoint_left.mpr fun d h1 h2 ↦ by
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      rw [hu, Finset.sum_union hd]
    have hpref_le : 4 * (1 + Real.log (Q : ℝ)) ≤ 8 * Real.log X := by linarith
    have h1 := hq_le.trans (hdiv.trans (mul_le_mul_of_nonneg_right hpref_le
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (hf_nn _))))
    rw [hsplit, mul_add] at h1
    linarith [h1, hsm, hlg, show X / (4 * (Real.log X) ^ (3 : ℝ)) + X / (4 * (Real.log X) ^ (3 : ℝ)) =
      X / (2 * (Real.log X) ^ (3 : ℝ)) by ring,
      show X / (2 * (Real.log X) ^ (3 : ℝ)) ≤ X / (Real.log X) ^ (3 : ℝ) by
        exact div_le_div_of_nonneg_left hX_pos.le (by positivity) (by linarith [show (0 : ℝ) ≤ (Real.log X) ^ (3 : ℝ) by positivity])]
  · -- Part 2: `b2LoSet` via `2 * sum = bilinear - diag`
    let f (d : ℕ) : ℝ := ∑ χ ∈ prim d, ‖b2BilinearSum N (b2Alpha L M) (b2Alpha L M) χ‖
    have hf_nn : ∀ d, 0 ≤ f d := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hq_le : ∑ q ∈ Finset.Icc 1 Q, setDiscrepancy (b2LoSet L M N) q ≤
        (∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors.erase 1, f d) +
        (Q : ℝ) * (M : ℝ) := by
      have hper : ∀ q ∈ Finset.Icc 1 Q, setDiscrepancy (b2LoSet L M N) q ≤
          (q.totient : ℝ)⁻¹ * (∑ d ∈ q.divisors.erase 1, f d) + (M : ℝ) := fun q hq ↦ by
        have hq1 := (Finset.mem_Icc.mp hq).1; have hqQ := (Finset.mem_Icc.mp hq).2
        refine setDiscrepancy_le_conductor_add_of_coprime (S := b2LoSet L M N) hq1
          ((b2_coprime_of_lt_L (by omega : q < L) hq1).2)
          (fun d χ ↦ ‖b2BilinearSum N (b2Alpha L M) (b2Alpha L M) χ‖) (M : ℝ) (Nat.cast_nonneg M)
          (fun _ _ ↦ norm_nonneg _) fun d χ _ _ _ ↦ ?_
        have h2 := congr_arg norm (two_mul_sum_b2LoSet_eq_bilinear (L := L) hM_sq χ)
        rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at h2
        have hdiag : ‖∑ p ∈ (Finset.Icc L M).filter Nat.Prime, χ ((p * p : ℕ) : ZMod d)‖ ≤ (M : ℝ) := by
          calc _ ≤ ∑ p ∈ (Finset.Icc L M).filter Nat.Prime, ‖χ ((p * p : ℕ) : ZMod d)‖ := norm_sum_le _ _
            _ ≤ ∑ _p ∈ (Finset.Icc L M).filter Nat.Prime, (1 : ℝ) :=
                Finset.sum_le_sum fun p _ ↦ DirichletCharacter.norm_le_one χ _
            _ = (((Finset.Icc L M).filter Nat.Prime).card : ℝ) := by simp
            _ ≤ (M : ℝ) := Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega))
        have hsub_le := norm_sub_le (b2BilinearSum N (b2Alpha L M) (b2Alpha L M) χ)
          (∑ p ∈ (Finset.Icc L M).filter Nat.Prime, χ ((p * p : ℕ) : ZMod d))
        linarith [norm_nonneg (∑ n ∈ b2LoSet L M N, χ (n : ZMod d))]
      calc ∑ q ∈ Finset.Icc 1 Q, setDiscrepancy (b2LoSet L M N) q
          ≤ ∑ q ∈ Finset.Icc 1 Q, ((q.totient : ℝ)⁻¹ * (∑ d ∈ q.divisors.erase 1, f d) + (M : ℝ)) :=
            Finset.sum_le_sum hper
        _ = (∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors.erase 1, f d) + (Q : ℝ) * (M : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; simp
    have hQM_le : (Q : ℝ) * (M : ℝ) ≤ X / (2 * (Real.log X) ^ (3 : ℝ)) := by
      have hM_le : (M : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
        have h1 : (M : ℝ) ≤ Real.sqrt ((X - 1) / 2) := Nat.floor_le (by positivity)
        have h2 : Real.sqrt ((X - 1) / 2) ≤ Real.sqrt X := Real.sqrt_le_sqrt (by linarith)
        rw [Real.sqrt_eq_rpow X] at h2
        exact h1.trans h2
      have hQM : (Q : ℝ) * (M : ℝ) ≤ X ^ (9995 / 10000 : ℝ) := by
        calc (Q : ℝ) * (M : ℝ) ≤ X ^ (4995 / 10000 : ℝ) * X ^ (1 / 2 : ℝ) := by gcongr
          _ = X ^ (9995 / 10000 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
      have h2L : 2 * (Real.log X) ^ (3 : ℝ) ≤ X ^ (5 / 10000 : ℝ) := by
        have h1 : 2 * (Real.log X) ^ (3 : ℝ) ≤ (Real.log X) ^ (15 : ℝ) := by
          have h2 : (2 : ℝ) ≤ Real.log X := by linarith
          calc 2 * (Real.log X) ^ (3 : ℝ) ≤ (Real.log X) ^ (1 : ℝ) * (Real.log X) ^ (3 : ℝ) := by
                rw [Real.rpow_one]; gcongr
            _ = (Real.log X) ^ (4 : ℝ) := by rw [← Real.rpow_add hlogX_pos]; norm_num
            _ ≤ (Real.log X) ^ (15 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact (h1.trans hlog_pow).trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
      rw [le_div_iff₀ (by positivity)]
      calc (Q : ℝ) * (M : ℝ) * (2 * (Real.log X) ^ (3 : ℝ))
          ≤ X ^ (9995 / 10000 : ℝ) * X ^ (5 / 10000 : ℝ) := mul_le_mul hQM h2L (by positivity) (by positivity)
        _ = X := by rw [← Real.rpow_add hX_pos]; norm_num
    have hdiv := Chebyshev.sum_Icc_inv_totient_sum_divisors_erase_one_le hQ1 hf_nn
    have hsm : (8 * Real.log X) * ∑ d ∈ Finset.Icc 2 (min Q P₀), (d.totient : ℝ)⁻¹ * f d ≤
        X / (4 * (Real.log X) ^ (3 : ℝ)) := by
      have hper : ∀ d ∈ Finset.Icc 2 (min Q P₀), (d.totient : ℝ)⁻¹ * f d ≤
          2 * (P₀ : ℝ) * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
            Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ))) := fun d hd ↦ by
        have hd2 := (Finset.mem_Icc.mp hd).1
        have hdP₀ := (Finset.mem_Icc.mp hd).2.trans (min_le_right _ _)
        have hdL : (d : ℝ) ≤ (Real.log ((L - 1 : ℕ) : ℝ)) ^ B_sw := (Nat.cast_le.mpr hdP₀).trans hP₀_le
        have hchi : ∀ χ ∈ prim d, ‖b2BilinearSum N (b2Alpha L M) (b2Alpha L M) χ‖ ≤
            2 * (P₀ : ℝ) * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
              Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ))) := fun χ hχ ↦ by
          have : NeZero d := ⟨by omega⟩
          have hχ_ne : χ ≠ 1 := fun h1 ↦ by
            have hc1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mp h1
            rw [(DirichletCharacter.isPrimitive_def χ).mp (Finset.mem_filter.mp hχ).2] at hc1; omega
          exact (norm_b2Lo_le_sw (by omega) hL_le_M hN_1 hM_sq hd2 hχ_ne hB_sw hC_sw hc₃ hSW hdL).trans
            (by gcongr)
        calc (d.totient : ℝ)⁻¹ * f d
            ≤ (d.totient : ℝ)⁻¹ * (((prim d).card : ℝ) *
                (2 * (P₀ : ℝ) * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
                  Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ))))) :=
              mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hchi).trans_eq (by simp)) (by positivity)
          _ = ((d.totient : ℝ)⁻¹ * ((prim d).card : ℝ)) * _ := by ring
          _ ≤ 1 * _ := mul_le_mul_of_nonneg_right
              (Chebyshev.inv_totient_mul_card_primitive_le_one (by omega : 1 ≤ d)) (by positivity)
          _ = _ := one_mul _
      calc (8 * Real.log X) * ∑ d ∈ Finset.Icc 2 (min Q P₀), (d.totient : ℝ)⁻¹ * f d
          ≤ (8 * Real.log X) * (((Finset.Icc 2 (min Q P₀)).card : ℝ) *
              (2 * (P₀ : ℝ) * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
                Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ))))) :=
            mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hper).trans_eq (by simp)) (by positivity)
        _ ≤ (8 * Real.log X) * (2 * (P₀ : ℝ) ^ 2 * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
              Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ)))) := by
            have hcard : ((Finset.Icc 2 (min Q P₀)).card : ℝ) ≤ (P₀ : ℝ) := by
              exact_mod_cast (show (Finset.Icc 2 (min Q P₀)).card ≤ P₀ by rw [Nat.card_Icc]; omega)
            have h1 : ((Finset.Icc 2 (min Q P₀)).card : ℝ) * (2 * (P₀ : ℝ) * C_sw * (N : ℝ) *
                (Real.log (N : ℝ) + 1) * Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ)))) ≤
                (P₀ : ℝ) * (2 * (P₀ : ℝ) * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
                  Real.exp (-c₃ * Real.sqrt (Real.log ((L - 1 : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
            exact mul_le_mul_of_nonneg_left (h1.trans_eq (by ring)) (by positivity)
        _ ≤ X / (4 * (Real.log X) ^ (3 : ℝ)) := hsw_small
    have hlg : (8 * Real.log X) * ∑ d ∈ Finset.Ioc P₀ Q, (d.totient : ℝ)⁻¹ * f d ≤
        X / (4 * (Real.log X) ^ (3 : ℝ)) :=
      b2_bv_large_conductors hX_ge hlogX rfl (show 2 ≤ L by omega) hMstar_r (Nat.div_le_self N L) hN_le hN_16
        hQ_le hQ_le_N hP₀_ge1 hP₀_ge hlog_pow hlog_const
        (fun m hm ↦ by dsimp [b2Alpha]; rw [ite_eq_right]; rintro ⟨_, h1, h2⟩; rcases hm with h | h <;> omega)
        (fun r hr ↦ by dsimp [b2Alpha]; rw [ite_eq_right]; rintro ⟨_, _, h2⟩; omega)
        (fun m ↦ by dsimp [b2Alpha]; split_ifs <;> simp)
        (fun r ↦ by dsimp [b2Alpha]; split_ifs <;> simp)
    have hsplit : ∑ d ∈ Finset.Icc 2 Q, (d.totient : ℝ)⁻¹ * f d =
        (∑ d ∈ Finset.Icc 2 (min Q P₀), (d.totient : ℝ)⁻¹ * f d) +
        (∑ d ∈ Finset.Ioc P₀ Q, (d.totient : ℝ)⁻¹ * f d) := by
      have hu : Finset.Icc 2 Q = Finset.Icc 2 (min Q P₀) ∪ Finset.Ioc P₀ Q := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hd : Disjoint (Finset.Icc 2 (min Q P₀)) (Finset.Ioc P₀ Q) :=
        Finset.disjoint_left.mpr fun d h1 h2 ↦ by
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      rw [hu, Finset.sum_union hd]
    have hpref_le : 4 * (1 + Real.log (Q : ℝ)) ≤ 8 * Real.log X := by linarith
    have h1 := hdiv.trans (mul_le_mul_of_nonneg_right hpref_le
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (hf_nn _)))
    rw [hsplit, mul_add] at h1
    linarith [hq_le, h1, hsm, hlg, hQM_le,
      show X / (4 * (Real.log X) ^ (3 : ℝ)) + X / (4 * (Real.log X) ^ (3 : ℝ)) +
        X / (2 * (Real.log X) ^ (3 : ℝ)) = X / (Real.log X) ^ (3 : ℝ) by ring]

/-! ### 4. Switching Upper Bounds for `B₂` in Class 1 (`q ≡ 7 (mod 8)`) and Class 2 (`q ≡ 5 (mod 32)`) -/

private lemma b2_switch_decompose_mod4 {S : Finset ℕ} {R Q : ℕ} {D : ℝ} {w : ℕ → ℝ}
    (hS_pos : ∀ m ∈ S, 1 ≤ m)
    (hw_abs : ∀ d : ℕ, |w d| ≤ 1)
    (hw_le_D : ∀ d : ℕ, D ≤ (d : ℝ) → w d = 0)
    (hw_moeb : ∀ m : ℕ, (if Nat.Coprime m (oddProd R) then (1 : ℝ) else 0) ≤
      ∑ d ∈ (Nat.gcd m (oddProd R)).divisors, w d)
    (h4D_le_Q : 4 * D ≤ (Q : ℝ) + 1) :
    ((S.filter fun m ↦ m % 4 = 3 ∧ (2 * m + 1).Prime).card : ℝ) ≤
      ((S.card : ℝ) / 2) * (∑ d ∈ (oddProd R).divisors, w d * (1 / (d.totient : ℝ))) +
      (R : ℝ) + ∑ q ∈ Finset.Icc 1 Q, setDiscrepancy S q := by
  let Target := S.filter fun m ↦ m % 4 = 3 ∧ (2 * m + 1).Prime
  let Small := Target.filter fun m ↦ 2 * m + 1 ≤ R
  let Big := Target.filter fun m ↦ R < 2 * m + 1
  have hpart : (Target.card : ℝ) = (Small.card : ℝ) + (Big.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := Target) (p := fun m ↦ 2 * m + 1 ≤ R)
    have hB : Target.filter (fun m ↦ ¬ 2 * m + 1 ≤ R) = Big := by
      ext m; simp only [Big, Finset.mem_filter, not_le]
    rw [hB] at h; exact_mod_cast h.symm
  have hSmall_le : (Small.card : ℝ) ≤ (R : ℝ) := by
    have hsub : Small ⊆ Finset.Icc 1 R := fun m hm ↦ by
      have hmS := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
      have hmR := (Finset.mem_filter.mp hm).2
      exact Finset.mem_Icc.mpr ⟨hS_pos m hmS, by omega⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  have hBig_le : (Big.card : ℝ) ≤
      ∑ d ∈ (oddProd R).divisors, w d * ((S.filter fun m ↦ m % 4 = 3 ∧ d ∣ 2 * m + 1).card : ℝ) := by
    have hpt : ∀ m ∈ S.filter (fun m ↦ m % 4 = 3),
        (if R < 2 * m + 1 ∧ (2 * m + 1).Prime then (1 : ℝ) else 0) ≤
          ∑ d ∈ (Nat.gcd (2 * m + 1) (oddProd R)).divisors, w d := fun m _ ↦ by
      split_ifs with h
      · have hcop : Nat.Coprime (2 * m + 1) (oddProd R) := by
          refine h.2.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
          have hmem : 2 * m + 1 ∈ (oddProd R).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨h.2, hdvd, (oddProd_pos R).ne'⟩
          have := (mem_primeFactors_oddProd.mp hmem).2.2; omega
        have h1 := hw_moeb (2 * m + 1); rwa [ite_eq_left hcop] at h1
      · have h0 : (0 : ℝ) ≤ if Nat.Coprime (2 * m + 1) (oddProd R) then 1 else 0 := by split_ifs <;> norm_num
        exact h0.trans (hw_moeb (2 * m + 1))
    have hBig_sum : (Big.card : ℝ) =
        ∑ m ∈ S.filter (fun m ↦ m % 4 = 3), if R < 2 * m + 1 ∧ (2 * m + 1).Prime then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext m; simp only [Big, Target, Finset.mem_filter]; tauto
    have hswap : (∑ m ∈ S.filter (fun m ↦ m % 4 = 3),
          ∑ d ∈ (Nat.gcd (2 * m + 1) (oddProd R)).divisors, w d) =
        ∑ d ∈ (oddProd R).divisors, w d * ((S.filter fun m ↦ m % 4 = 3 ∧ d ∣ 2 * m + 1).card : ℝ) := by
      have h1 : ∀ m ∈ S.filter (fun m ↦ m % 4 = 3),
          (∑ d ∈ (Nat.gcd (2 * m + 1) (oddProd R)).divisors, w d) =
            ∑ d ∈ (oddProd R).divisors, if d ∣ 2 * m + 1 then w d else 0 := fun m _ ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨hd1, hd2⟩, _⟩; exact ⟨⟨hd2, (oddProd_pos R).ne'⟩, hd1⟩
        · rintro ⟨⟨hd2, _⟩, hd1⟩; exact ⟨⟨hd1, hd2⟩, (Nat.gcd_pos_of_pos_right _ (oddProd_pos R)).ne'⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      refine congrArg (fun s : Finset ℕ ↦ w d * (s.card : ℝ)) ?_
      ext m; simp only [Finset.mem_filter]; tauto
    rw [hBig_sum, ← hswap]; exact Finset.sum_le_sum hpt
  have hsieve_split :
      (∑ d ∈ (oddProd R).divisors, w d * ((S.filter fun m ↦ m % 4 = 3 ∧ d ∣ 2 * m + 1).card : ℝ)) ≤
      ((S.card : ℝ) / 2) * (∑ d ∈ (oddProd R).divisors, w d * (1 / (d.totient : ℝ))) +
      ∑ q ∈ Finset.Icc 1 Q, setDiscrepancy S q := by
    have hper : ∀ d ∈ (oddProd R).divisors,
        w d * ((S.filter fun m ↦ m % 4 = 3 ∧ d ∣ 2 * m + 1).card : ℝ) -
        w d * (((S.card : ℝ) / 2) * (1 / (d.totient : ℝ))) ≤
        if (d : ℝ) < D then setDiscrepancy S (4 * d) else 0 := fun d hd ↦ by
      by_cases hdD : (d : ℝ) < D
      · simp only [hdD, ↓reduceIte]
        have hd_dvd : d ∣ oddProd R := Nat.dvd_of_mem_divisors hd
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hd_odd := odd_of_dvd_oddProd hd_dvd
        obtain ⟨a, ha_cop, ha_iff⟩ := exists_crt_mod_four_mul_odd hd_odd
        have hcnt_eq : (S.filter fun m ↦ m % 4 = 3 ∧ d ∣ 2 * m + 1).card = setModCount S (4 * d) a := by
          dsimp only [setModCount]; congr 1; ext m; simp only [Finset.mem_filter, ha_iff]
        have h4d_tot : ((4 * d).totient : ℝ) = 2 * (d.totient : ℝ) := by
          have h4_cop : Nat.Coprime 4 d := by
            simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hd_odd.coprime_two_left.pow_left 2
          rw [Nat.totient_mul h4_cop, show (4 : ℕ).totient = 2 by decide]; push_cast; ring
        rw [hcnt_eq, ← mul_sub]
        have hrew : ((S.card : ℝ) / 2) * (1 / (d.totient : ℝ)) = (S.card : ℝ) / ((4 * d).totient : ℝ) := by
          rw [h4d_tot]; ring
        rw [hrew]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hw_abs d)).trans
          (abs_setModCount_sub_le_discrepancy (by omega) ha_cop)
      · simp only [hdD, ↓reduceIte, hw_le_D d (not_lt.mp hdD), zero_mul, sub_self, le_refl]
    have hdiff := Finset.sum_le_sum hper
    rw [Finset.sum_sub_distrib] at hdiff
    have hmain_eq : ∑ d ∈ (oddProd R).divisors, w d * (((S.card : ℝ) / 2) * (1 / (d.totient : ℝ))) =
        ((S.card : ℝ) / 2) * ∑ d ∈ (oddProd R).divisors, w d * (1 / (d.totient : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrem_le : ∑ d ∈ (oddProd R).divisors, (if (d : ℝ) < D then setDiscrepancy S (4 * d) else 0) ≤
        ∑ q ∈ Finset.Icc 1 Q, setDiscrepancy S q := by
      rw [← Finset.sum_filter]
      let T := (oddProd R).divisors.filter fun d : ℕ ↦ (d : ℝ) < D
      have hinj : Set.InjOn (fun d : ℕ ↦ 4 * d) (T : Set ℕ) := fun a _ b _ h ↦ by dsimp at h; omega
      have hsub : T.image (fun d ↦ 4 * d) ⊆ Finset.Icc 1 Q := fun q hq ↦ by
        rcases Finset.mem_image.mp hq with ⟨d, hd, rfl⟩
        have hd_pos := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
        have hd_lt := (Finset.mem_filter.mp hd).2
        have h4d_lt : (4 * d : ℕ) < Q + 1 := by
          have : ((4 * d : ℕ) : ℝ) < (Q : ℝ) + 1 := by push_cast; linarith
          exact_mod_cast this
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc ∑ d ∈ T, setDiscrepancy S (4 * d)
          = ∑ q ∈ T.image (fun d ↦ 4 * d), setDiscrepancy S q :=
            (Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)).symm
        _ ≤ ∑ q ∈ Finset.Icc 1 Q, setDiscrepancy S q :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ setDiscrepancy_nonneg _ _
    linarith
  linarith

private lemma b2_switch_decompose_mod8 {S : Finset ℕ} {R Q : ℕ} {D : ℝ} {w : ℕ → ℝ}
    (hS_pos : ∀ n ∈ S, 1 ≤ n)
    (hw_abs : ∀ d : ℕ, |w d| ≤ 1)
    (hw_le_D : ∀ d : ℕ, D ≤ (d : ℝ) → w d = 0)
    (hw_moeb : ∀ m : ℕ, (if Nat.Coprime m (oddProd R) then (1 : ℝ) else 0) ≤
      ∑ d ∈ (Nat.gcd m (oddProd R)).divisors, w d)
    (h8D_le_Q : 8 * D ≤ (Q : ℝ) + 1) :
    ((S.filter fun n ↦ n % 8 = 1 ∧ (4 * n + 1).Prime).card : ℝ) ≤
      ((S.card : ℝ) / 4) * (∑ d ∈ (oddProd R).divisors, w d * (1 / (d.totient : ℝ))) +
      (R : ℝ) + ∑ q ∈ Finset.Icc 1 Q, setDiscrepancy S q := by
  let Target := S.filter fun n ↦ n % 8 = 1 ∧ (4 * n + 1).Prime
  let Small := Target.filter fun n ↦ 4 * n + 1 ≤ R
  let Big := Target.filter fun n ↦ R < 4 * n + 1
  have hpart : (Target.card : ℝ) = (Small.card : ℝ) + (Big.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := Target) (p := fun n ↦ 4 * n + 1 ≤ R)
    have hB : Target.filter (fun n ↦ ¬ 4 * n + 1 ≤ R) = Big := by
      ext n; simp only [Big, Finset.mem_filter, not_le]
    rw [hB] at h; exact_mod_cast h.symm
  have hSmall_le : (Small.card : ℝ) ≤ (R : ℝ) := by
    have hsub : Small ⊆ Finset.Icc 1 R := fun n hn ↦ by
      have hnS := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      have hnR := (Finset.mem_filter.mp hn).2
      exact Finset.mem_Icc.mpr ⟨hS_pos n hnS, by omega⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  have hBig_le : (Big.card : ℝ) ≤
      ∑ d ∈ (oddProd R).divisors, w d * ((S.filter fun n ↦ n % 8 = 1 ∧ d ∣ 4 * n + 1).card : ℝ) := by
    have hpt : ∀ n ∈ S.filter (fun n ↦ n % 8 = 1),
        (if R < 4 * n + 1 ∧ (4 * n + 1).Prime then (1 : ℝ) else 0) ≤
          ∑ d ∈ (Nat.gcd (4 * n + 1) (oddProd R)).divisors, w d := fun n _ ↦ by
      split_ifs with h
      · have hcop : Nat.Coprime (4 * n + 1) (oddProd R) := by
          refine h.2.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
          have hmem : 4 * n + 1 ∈ (oddProd R).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨h.2, hdvd, (oddProd_pos R).ne'⟩
          have := (mem_primeFactors_oddProd.mp hmem).2.2; omega
        have h1 := hw_moeb (4 * n + 1); rwa [ite_eq_left hcop] at h1
      · have h0 : (0 : ℝ) ≤ if Nat.Coprime (4 * n + 1) (oddProd R) then 1 else 0 := by split_ifs <;> norm_num
        exact h0.trans (hw_moeb (4 * n + 1))
    have hBig_sum : (Big.card : ℝ) =
        ∑ n ∈ S.filter (fun n ↦ n % 8 = 1), if R < 4 * n + 1 ∧ (4 * n + 1).Prime then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext n; simp only [Big, Target, Finset.mem_filter]; tauto
    have hswap : (∑ n ∈ S.filter (fun n ↦ n % 8 = 1),
          ∑ d ∈ (Nat.gcd (4 * n + 1) (oddProd R)).divisors, w d) =
        ∑ d ∈ (oddProd R).divisors, w d * ((S.filter fun n ↦ n % 8 = 1 ∧ d ∣ 4 * n + 1).card : ℝ) := by
      have h1 : ∀ n ∈ S.filter (fun n ↦ n % 8 = 1),
          (∑ d ∈ (Nat.gcd (4 * n + 1) (oddProd R)).divisors, w d) =
            ∑ d ∈ (oddProd R).divisors, if d ∣ 4 * n + 1 then w d else 0 := fun n _ ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨hd1, hd2⟩, _⟩; exact ⟨⟨hd2, (oddProd_pos R).ne'⟩, hd1⟩
        · rintro ⟨⟨hd2, _⟩, hd1⟩; exact ⟨⟨hd1, hd2⟩, (Nat.gcd_pos_of_pos_right _ (oddProd_pos R)).ne'⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      refine congrArg (fun s : Finset ℕ ↦ w d * (s.card : ℝ)) ?_
      ext n; simp only [Finset.mem_filter]; tauto
    rw [hBig_sum, ← hswap]; exact Finset.sum_le_sum hpt
  have hsieve_split :
      (∑ d ∈ (oddProd R).divisors, w d * ((S.filter fun n ↦ n % 8 = 1 ∧ d ∣ 4 * n + 1).card : ℝ)) ≤
      ((S.card : ℝ) / 4) * (∑ d ∈ (oddProd R).divisors, w d * (1 / (d.totient : ℝ))) +
      ∑ q ∈ Finset.Icc 1 Q, setDiscrepancy S q := by
    have hper : ∀ d ∈ (oddProd R).divisors,
        w d * ((S.filter fun n ↦ n % 8 = 1 ∧ d ∣ 4 * n + 1).card : ℝ) -
        w d * (((S.card : ℝ) / 4) * (1 / (d.totient : ℝ))) ≤
        if (d : ℝ) < D then setDiscrepancy S (8 * d) else 0 := fun d hd ↦ by
      by_cases hdD : (d : ℝ) < D
      · simp only [hdD, ↓reduceIte]
        have hd_dvd : d ∣ oddProd R := Nat.dvd_of_mem_divisors hd
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        obtain ⟨a, ha_cop, h8d_tot, ha_iff⟩ := exists_crt_mod_8_mul_odd (odd_of_dvd_oddProd hd_dvd)
        have hcnt_eq : (S.filter fun n ↦ n % 8 = 1 ∧ d ∣ 4 * n + 1).card = setModCount S (8 * d) a := by
          dsimp only [setModCount]; congr 1; ext n; simp only [Finset.mem_filter, ha_iff]
        rw [hcnt_eq, ← mul_sub]
        have hrew : ((S.card : ℝ) / 4) * (1 / (d.totient : ℝ)) = (S.card : ℝ) / ((8 * d).totient : ℝ) := by
          rw [h8d_tot]; push_cast; ring
        rw [hrew]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hw_abs d)).trans
          (abs_setModCount_sub_le_discrepancy (by omega) ha_cop)
      · simp only [hdD, ↓reduceIte, hw_le_D d (not_lt.mp hdD), zero_mul, sub_self, le_refl]
    have hdiff := Finset.sum_le_sum hper
    rw [Finset.sum_sub_distrib] at hdiff
    have hmain_eq : ∑ d ∈ (oddProd R).divisors, w d * (((S.card : ℝ) / 4) * (1 / (d.totient : ℝ))) =
        ((S.card : ℝ) / 4) * ∑ d ∈ (oddProd R).divisors, w d * (1 / (d.totient : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrem_le : ∑ d ∈ (oddProd R).divisors, (if (d : ℝ) < D then setDiscrepancy S (8 * d) else 0) ≤
        ∑ q ∈ Finset.Icc 1 Q, setDiscrepancy S q := by
      rw [← Finset.sum_filter]
      let T := (oddProd R).divisors.filter fun d : ℕ ↦ (d : ℝ) < D
      have hinj : Set.InjOn (fun d : ℕ ↦ 8 * d) (T : Set ℕ) := fun a _ b _ h ↦ by dsimp at h; omega
      have hsub : T.image (fun d ↦ 8 * d) ⊆ Finset.Icc 1 Q := fun q hq ↦ by
        rcases Finset.mem_image.mp hq with ⟨d, hd, rfl⟩
        have hd_pos := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
        have hd_lt := (Finset.mem_filter.mp hd).2
        have h8d_lt : (8 * d : ℕ) < Q + 1 := by
          have : ((8 * d : ℕ) : ℝ) < (Q : ℝ) + 1 := by push_cast; linarith
          exact_mod_cast this
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc ∑ d ∈ T, setDiscrepancy S (8 * d)
          = ∑ q ∈ T.image (fun d ↦ 8 * d), setDiscrepancy S q :=
            (Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)).symm
        _ ≤ ∑ q ∈ Finset.Icc 1 Q, setDiscrepancy S q :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ setDiscrepancy_nonneg _ _
    linarith
  linarith

/-- Shared linear-sieve upper bound at `R = ⌊X^(1/4)⌋₊`, `D = X^(499/1000)` (`δ = 1/1000`):
gives `∑ w_d / φ(d) ≤ (2 * A_bar + 1/10) * cOdd / log X`. -/
private lemma b2_sieve_weights_upper :
    ∀ᶠ X : ℝ in Filter.atTop,
      let R := ⌊X ^ (1 / 4 : ℝ)⌋₊
      let D := X ^ (499 / 1000 : ℝ)
      let Q := ⌊X ^ (4995 / 10000 : ℝ)⌋₊
      ∃ w : ℕ → ℝ,
        (∀ d : ℕ, |w d| ≤ 1) ∧
        (∀ d : ℕ, D ≤ (d : ℝ) → w d = 0) ∧
        (∀ m : ℕ, (if Nat.Coprime m (oddProd R) then (1 : ℝ) else 0) ≤
          ∑ d ∈ (Nat.gcd m (oddProd R)).divisors, w d) ∧
        8 * D ≤ (Q : ℝ) + 1 ∧
        (R : ℝ) ≤ X / (Real.log X) ^ (3 : ℝ) ∧
        (∑ d ∈ (oddProd R).divisors, w d * (1 / (d.totient : ℝ))) ≤
          (2 * A_bar + 1 / 10 : ℝ) * (cOdd / Real.log X) := by
  obtain ⟨C_err, hCerr, hUpper⟩ := exists_linear_sieve_upper
  obtain ⟨C_M, hCM, hMert⟩ := exists_oddDensity_mertens
  have hc := cOdd_pos
  have hA_pos : 0 < A_bar := by unfold A_bar; norm_num
  set δ : ℝ := 1 / 1000
  have hδ : 0 < δ := by norm_num
  filter_upwards [
    eventually_ge_atTop (Real.exp (max 64 (max (10 ^ 6 * (C_M + 1) / (cOdd * δ))
      ((10 ^ 5 * C_err / δ) ^ (10 : ℝ))))),
    eventually_ge_atTop ((16 : ℝ) ^ (2000 : ℝ))] with X hXexp hX16
  intro R D Q
  have hlogX_max : max 64 (max (10 ^ 6 * (C_M + 1) / (cOdd * δ))
      ((10 ^ 5 * C_err / δ) ^ (10 : ℝ))) ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hXexp
  have hlogX : 64 ≤ Real.log X := (le_max_left _ _).trans hlogX_max
  have hlogX_pos : 0 < Real.log X := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXexp
  have hX1 : 1 ≤ X := le_trans (Real.one_le_exp (by positivity)) hXexp
  have hR_ge3 : 3 ≤ R := Nat.le_floor <| by
    have h1 : Real.exp 16 ≤ X ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 16 := by
      have h22 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
      rw [← Real.exp_nat_mul] at h22; norm_num at h22
      linarith [Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 16)]
    push_cast; exact h3.trans h1
  have hR_le : (R : ℝ) ≤ X ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hR_r : X ^ (1 / 4 : ℝ) / 2 ≤ (R : ℝ) := by
    have h2 : (2 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]
      linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log X * (1 / 4))]
    linarith [Nat.lt_floor_add_one (X ^ (1 / 4 : ℝ))]
  have hD_ge2 : 2 ≤ D := by
    dsimp only [D]; rw [Real.rpow_def_of_pos hX_pos]
    linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log X * (499 / 1000))]
  have hlogD : Real.log D = (499 / 1000 : ℝ) * Real.log X := by
    dsimp only [D]; rw [Real.log_rpow hX_pos]
  have hlogR_le : Real.log (R : ℝ) ≤ (1 / 4 : ℝ) * Real.log X := by
    have := Real.log_le_log (by positivity) hR_le; rwa [Real.log_rpow hX_pos] at this
  have hlogR_ge : (1 / 4 : ℝ) * Real.log X - 1 ≤ Real.log (R : ℝ) := by
    have h := Real.log_le_log (by positivity) hR_r
    rw [Real.log_div (by positivity) two_ne_zero, Real.log_rpow hX_pos] at h
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hlogR_pos : 0 < Real.log (R : ℝ) := by linarith
  set s₃ : ℝ := Real.log D / Real.log (R : ℝ)
  have hs₃_ge1 : 1 ≤ s₃ := by dsimp only [s₃]; rw [le_div_iff₀ hlogR_pos, hlogD]; linarith
  have hs₃_le3 : s₃ ≤ 3 := by dsimp only [s₃]; rw [div_le_iff₀ hlogR_pos, hlogD]; linarith
  obtain ⟨w, hw_abs, _, hw_le_D, hw_moeb, hw_sum⟩ := hUpper R D (by omega) hD_ge2 hs₃_ge1
  refine ⟨w, hw_abs, hw_le_D, hw_moeb, ?_, ?_, ?_⟩
  · have h8 : (8 : ℝ) ≤ X ^ (5 / 10000 : ℝ) := by
      have h16 := Real.rpow_le_rpow (by positivity) hX16 (by norm_num : (0 : ℝ) ≤ 5 / 10000)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16), show (2000 : ℝ) * (5 / 10000) = 1 by norm_num,
        Real.rpow_one] at h16
      linarith
    have h1 := mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hX_pos.le (499 / 1000 : ℝ))
    rw [← Real.rpow_add hX_pos, show (5 / 10000 : ℝ) + 499 / 1000 = 4995 / 10000 by norm_num] at h1
    have hfl : X ^ (4995 / 10000 : ℝ) < (Q : ℝ) + 1 := Nat.lt_floor_add_one _
    dsimp only [D]; linarith
  · have h1 : (Real.log X) ^ (3 : ℝ) ≤ X ^ (3 / 4 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h12_1 : (12 : ℝ) ≤ X ^ (1 / 12 : ℝ) := by
        have : Real.exp 5 ≤ X ^ (1 / 12 : ℝ) := by
          rw [Real.rpow_def_of_pos hX_pos]; exact Real.exp_le_exp.mpr (by linarith)
        have h5 : (2 : ℝ) ^ 5 ≤ Real.exp 5 := by
          have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 5
          rw [← Real.exp_nat_mul] at h; simpa using h
        linarith
      have hlog12 : Real.log X ≤ 12 * X ^ (1 / 12 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / 12 : ℝ))
        rw [Real.log_rpow hX_pos] at h; linarith
      have hlog_le_X16 : Real.log X ≤ X ^ (1 / 6 : ℝ) := by
        calc Real.log X ≤ 12 * X ^ (1 / 12 : ℝ) := hlog12
          _ ≤ X ^ (1 / 12 : ℝ) * X ^ (1 / 12 : ℝ) := mul_le_mul_of_nonneg_right h12_1 (by positivity)
          _ = X ^ (1 / 6 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
      have hcube := pow_le_pow_left₀ hlogX_pos.le hlog_le_X16 3
      rw [← Real.rpow_natCast (X ^ (1 / 6 : ℝ)) 3, ← Real.rpow_mul hX_pos.le] at hcube
      exact hcube.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
    rw [le_div_iff₀ (by positivity)]
    calc (R : ℝ) * (Real.log X) ^ (3 : ℝ) ≤ X ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) :=
          mul_le_mul hR_le h1 (by positivity) (by positivity)
      _ = X := by rw [← Real.rpow_add hX_pos]; norm_num
  · have hFbar_s3 : Fbar s₃ = A_bar / s₃ := Fbar_eq_A_bar_div hs₃_le3
    have hhPlus_s3 : hPlus s₃ ≤ 4 := by
      have hm := hPlus_antitone (a := 1) (b := s₃) (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr hs₃_ge1) hs₃_ge1
      have h1 : hPlus 1 ≤ 4 := by
        unfold hPlus; simp only [show (1 : ℝ) < 3 by norm_num, ↓reduceIte]
        linarith [Real.log_two_lt_d9]
      linarith
    have hbig : 10 ^ 6 * (C_M + 1) / (cOdd * δ) ≤ Real.log X :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hlogX_max)
    have hV_ub : oddDensity R ≤ (cOdd / Real.log (R : ℝ)) * (1 + δ) := by
      have h1 : oddDensity R - cOdd / Real.log (R : ℝ) ≤ C_M / (Real.log (R : ℝ)) ^ 2 := by
        have h := (abs_le.mp (hMert (R : ℝ) (by exact_mod_cast hR_ge3))).2
        rwa [Nat.floor_natCast] at h
      have h2 : C_M / (Real.log (R : ℝ)) ^ 2 ≤ δ * (cOdd / Real.log (R : ℝ)) := by
        have hlogR_big : (1 / 5 : ℝ) * Real.log X ≤ Real.log (R : ℝ) := by linarith
        rw [show δ * (cOdd / Real.log (R : ℝ)) = (δ * cOdd * Real.log (R : ℝ)) / (Real.log (R : ℝ)) ^ 2 by
          field_simp [hlogR_pos.ne']]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        have hbig' := (div_le_iff₀ (mul_pos hc hδ)).mp hbig
        have h1 := mul_le_mul_of_nonneg_right hlogR_big (mul_pos hc hδ).le
        calc C_M ≤ 200000 * (C_M + 1) := by linarith
          _ = (1 / 5 : ℝ) * (10 ^ 6 * (C_M + 1)) := by ring
          _ ≤ (1 / 5 : ℝ) * (Real.log X * (cOdd * δ)) := mul_le_mul_of_nonneg_left hbig' (by norm_num)
          _ = (1 / 5 : ℝ) * Real.log X * (cOdd * δ) := by ring
          _ ≤ Real.log (R : ℝ) * (cOdd * δ) := h1
          _ = δ * cOdd * Real.log (R : ℝ) := by ring
      linarith
    have hlogD10 : C_err * hPlus s₃ / (Real.log D) ^ (1 / 10 : ℝ) ≤ δ := by
      have hlogD_ge : (1 / 4 : ℝ) * Real.log X ≤ Real.log D := by rw [hlogD]; linarith
      have hbigD : (10 ^ 5 * C_err / δ) ^ (10 : ℝ) ≤ Real.log X :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hlogX_max)
      have hpow : (10 ^ 5 * C_err / δ) / 4 ≤ (Real.log D) ^ (1 / 10 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hbigD (by norm_num : (0 : ℝ) ≤ 1 / 10)
        rw [← Real.rpow_mul (by positivity), show (10 : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at h1
        have h2 := Real.rpow_le_rpow (by positivity) hlogD_ge (by norm_num : (0 : ℝ) ≤ 1 / 10)
        rw [Real.mul_rpow (by norm_num) hlogX_pos.le] at h2
        have h14 : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / 10 : ℝ) := by
          have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) (by norm_num : (1 / 10 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at h
        have h3 := mul_le_mul_of_nonneg_right h14 (Real.rpow_nonneg hlogX_pos.le (1 / 10 : ℝ))
        have h4 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        linarith
      rw [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      have h1 : 4 * C_err ≤ δ * ((10 ^ 5 * C_err / δ) / 4) := by field_simp [hδ.ne']; linarith
      have h2 : C_err * hPlus s₃ ≤ 4 * C_err := by nlinarith only [hCerr, hhPlus_s3]
      nlinarith only [h1, h2, hpow, hδ]
    have hF_prod : (A_bar / s₃) * (cOdd / Real.log (R : ℝ)) =
        (2 * A_bar / (998 / 1000 : ℝ)) * (cOdd / Real.log X) := by
      dsimp only [s₃]; rw [hlogD]
      field_simp [hlogR_pos.ne', hlogX_pos.ne']; ring
    have h1 : (A_bar / s₃ + δ) * ((cOdd / Real.log (R : ℝ)) * (1 + δ)) =
        ((2 * A_bar / (998 / 1000 : ℝ)) * (1 + δ) + δ * (1 + δ) * (Real.log X / Real.log (R : ℝ))) *
          (cOdd / Real.log X) := by
      rw [add_mul, ← mul_assoc (A_bar / s₃), hF_prod]
      field_simp [hlogR_pos.ne', hlogX_pos.ne']
    have hrat_R : Real.log X / Real.log (R : ℝ) ≤ 5 := by rw [div_le_iff₀ hlogR_pos]; linarith
    have hcoeff : (2 * A_bar / (998 / 1000 : ℝ)) * (1 + δ) +
        δ * (1 + δ) * (Real.log X / Real.log (R : ℝ)) ≤ 2 * A_bar + 1 / 10 := by
      dsimp only [δ]; unfold A_bar at *; linarith
    have hstep1 : (Fbar s₃ + C_err * hPlus s₃ / (Real.log D) ^ (1 / 10 : ℝ)) * oddDensity R ≤
        (A_bar / s₃ + δ) * ((cOdd / Real.log (R : ℝ)) * (1 + δ)) := by
      rw [hFbar_s3]
      exact mul_le_mul (add_le_add le_rfl hlogD10) hV_ub (oddDensity_pos R).le (by positivity)
    exact (hw_sum.trans hstep1).trans (h1 ▸ mul_le_mul_of_nonneg_right hcoeff (by positivity))

/-- Class 1 switching upper bound on `B₂(5001/10000)` (`q ≡ 7 (mod 8)`):
total primes `2m + 1` with `m ∈ B₂ᴴ ∪ B₂ᴸ` and `m ≡ 3 (mod 4)` is at most
`(4 / 1000) * (cOdd / 4) * X / (log X)^2`. -/
lemma b2_switch_upper_mod8 :
    ∀ᶠ X : ℝ in Filter.atTop,
      (((b2HiSet (b2L X) (b2M X) (b2N X)).filter fun m ↦ m % 4 = 3 ∧ (2 * m + 1).Prime).card : ℝ) +
      (((b2LoSet (b2L X) (b2M X) (b2N X)).filter fun m ↦ m % 4 = 3 ∧ (2 * m + 1).Prime).card : ℝ) ≤
        (4 / 1000 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 := by
  have hc := cOdd_pos
  filter_upwards [
    b2_sieve_weights_upper,
    exists_b2_bombieri_vinogradov,
    b2HiSet_card_upper (ε := 1 / 100000) (by norm_num),
    b2LoSet_card_upper (ε := 1 / 100000) (by norm_num),
    eventually_ge_atTop (Real.exp (max 64 (10 ^ 5 / cOdd)))] with X hW hBV hHi hLo hXexp
  have hlogX_max : max 64 (10 ^ 5 / cOdd) ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hXexp
  have hlogX : 64 ≤ Real.log X := (le_max_left _ _).trans hlogX_max
  have hlogX_pos : 0 < Real.log X := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXexp
  obtain ⟨w, hw_abs, hw_le_D, hw_moeb, h8D, hR_small, hw_sum⟩ := hW
  have h4D : 4 * X ^ (499 / 1000 : ℝ) ≤ (⌊X ^ (4995 / 10000 : ℝ)⌋₊ : ℝ) + 1 := by
    have : (0 : ℝ) ≤ X ^ (499 / 1000 : ℝ) := by positivity
    linarith
  have hd1 := b2_switch_decompose_mod4 (S := b2HiSet (b2L X) (b2M X) (b2N X))
    (fun m hm ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1) hw_abs hw_le_D hw_moeb h4D
  have hd2 := b2_switch_decompose_mod4 (S := b2LoSet (b2L X) (b2M X) (b2N X))
    (fun m hm ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1) hw_abs hw_le_D hw_moeb h4D
  have hrem_le : 4 * (X / (Real.log X) ^ (3 : ℝ)) ≤ (4 / 10000 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (Real.log X) ^ 3 = (Real.log X) ^ 2 * Real.log X by ring]
    have h1 : 10 ^ 5 / cOdd ≤ Real.log X := (le_max_right _ _).trans hlogX_max
    have h2 : 10 ^ 5 ≤ cOdd * Real.log X := by linarith [(div_le_iff₀ hc).mp h1]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 4 ≤ (4 / 10000 : ℝ) * (cOdd / 4) * Real.log X := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ X * (Real.log X) ^ 2 by positivity)
    linarith [show X * (Real.log X) ^ 2 * 4 = 4 * X * (Real.log X) ^ 2 by ring,
      show X * (Real.log X) ^ 2 * ((4 / 10000 : ℝ) * (cOdd / 4) * Real.log X) =
        (4 / 10000 : ℝ) * (cOdd / 4) * X * ((Real.log X) ^ 2 * Real.log X) by ring]
  have hcard_sum : ((b2HiSet (b2L X) (b2M X) (b2N X)).card : ℝ) / 2 +
      ((b2LoSet (b2L X) (b2M X) (b2N X)).card : ℝ) / 2 ≤
      (2 / 4999 + 2 / 100000 : ℝ) * (X / (4 * Real.log X)) := by
    linarith [show (X / (2 * Real.log X)) / 2 = X / (4 * Real.log X) by ring,
      show ((2 / 4999 + 1 / 100000 : ℝ) * (X / (2 * Real.log X))) / 2 +
        ((1 / 100000 : ℝ) * (X / (2 * Real.log X))) / 2 =
        (2 / 4999 + 2 / 100000 : ℝ) * (X / (4 * Real.log X)) by ring]
  have hmain : (((b2HiSet (b2L X) (b2M X) (b2N X)).card : ℝ) / 2 +
      ((b2LoSet (b2L X) (b2M X) (b2N X)).card : ℝ) / 2) *
        (∑ d ∈ (oddProd ⌊X ^ (1 / 4 : ℝ)⌋₊).divisors, w d * (1 / (d.totient : ℝ))) ≤
      (36 / 10000 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 := by
    have h1 : (((b2HiSet (b2L X) (b2M X) (b2N X)).card : ℝ) / 2 +
        ((b2LoSet (b2L X) (b2M X) (b2N X)).card : ℝ) / 2) *
          (∑ d ∈ (oddProd ⌊X ^ (1 / 4 : ℝ)⌋₊).divisors, w d * (1 / (d.totient : ℝ))) ≤
        ((2 / 4999 + 2 / 100000 : ℝ) * (X / (4 * Real.log X))) *
          ((2 * A_bar + 1 / 10 : ℝ) * (cOdd / Real.log X)) := by
      calc _ ≤ (((b2HiSet (b2L X) (b2M X) (b2N X)).card : ℝ) / 2 +
              ((b2LoSet (b2L X) (b2M X) (b2N X)).card : ℝ) / 2) *
                ((2 * A_bar + 1 / 10 : ℝ) * (cOdd / Real.log X)) :=
            mul_le_mul_of_nonneg_left hw_sum (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard_sum (by unfold A_bar; positivity)
    have hcoef : (2 / 4999 + 2 / 100000 : ℝ) * (2 * A_bar + 1 / 10 : ℝ) ≤ 36 / 10000 := by
      unfold A_bar; norm_num
    have hrew : ((2 / 4999 + 2 / 100000 : ℝ) * (X / (4 * Real.log X))) *
        ((2 * A_bar + 1 / 10 : ℝ) * (cOdd / Real.log X)) =
        ((2 / 4999 + 2 / 100000 : ℝ) * (2 * A_bar + 1 / 10 : ℝ)) * ((cOdd / 4) * X / (Real.log X) ^ 2) := by
      ring
    rw [hrew] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right hcoef (by positivity)).trans_eq (by ring))
  have hcomb : (((b2HiSet (b2L X) (b2M X) (b2N X)).filter fun m ↦ m % 4 = 3 ∧ (2 * m + 1).Prime).card : ℝ) +
      (((b2LoSet (b2L X) (b2M X) (b2N X)).filter fun m ↦ m % 4 = 3 ∧ (2 * m + 1).Prime).card : ℝ) ≤
      (((b2HiSet (b2L X) (b2M X) (b2N X)).card : ℝ) / 2 +
        ((b2LoSet (b2L X) (b2M X) (b2N X)).card : ℝ) / 2) *
          (∑ d ∈ (oddProd ⌊X ^ (1 / 4 : ℝ)⌋₊).divisors, w d * (1 / (d.totient : ℝ))) +
      4 * (X / (Real.log X) ^ (3 : ℝ)) := by
    have hbv1 := hBV.1; have hbv2 := hBV.2
    linarith [hd1, hd2, hR_small, hbv1, hbv2]
  linarith [hcomb, hmain, hrem_le,
    show (36 / 10000 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 +
      (4 / 10000 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 =
      (4 / 1000 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 by ring]

/-- Class 2 switching upper bound on `B₂(5001/10000)` at `Y = (X + 1) / 2` (`q ≡ 5 (mod 32)`):
total primes `4n + 1` with `n ∈ B₂ᴴ(Y) ∪ B₂ᴸ(Y)` and `n ≡ 1 (mod 8)` is at most
`(4 / 1000) * (cOdd / 16) * X / (log X)^2`. -/
lemma b2_switch_upper_mod32 :
    ∀ᶠ X : ℝ in Filter.atTop,
      let Y := (X + 1) / 2
      (((b2HiSet (b2L Y) (b2M Y) (b2N Y)).filter fun n ↦ n % 8 = 1 ∧ (4 * n + 1).Prime).card : ℝ) +
      (((b2LoSet (b2L Y) (b2M Y) (b2N Y)).filter fun n ↦ n % 8 = 1 ∧ (4 * n + 1).Prime).card : ℝ) ≤
        (4 / 1000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 := by
  have hc := cOdd_pos
  have hY_tendsto : Tendsto (fun X : ℝ ↦ (X + 1) / 2) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)
  filter_upwards [
    hY_tendsto.eventually b2_sieve_weights_upper,
    hY_tendsto.eventually exists_b2_bombieri_vinogradov,
    hY_tendsto.eventually (b2HiSet_card_upper (ε := 1 / 100000) (by norm_num)),
    hY_tendsto.eventually (b2LoSet_card_upper (ε := 1 / 100000) (by norm_num)),
    hY_tendsto.eventually (eventually_ge_atTop (Real.exp (max 64 (10 ^ 6 / cOdd))))] with
      X hW hBV hHi hLo hYexp
  intro Y
  have hlogY_max : max 64 (10 ^ 6 / cOdd) ≤ Real.log Y := by
    simpa [Y, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hYexp
  have hlogY : 64 ≤ Real.log Y := (le_max_left _ _).trans hlogY_max
  have hlogY_pos : 0 < Real.log Y := by linarith
  have hY_pos : 0 < Y := lt_of_lt_of_le (Real.exp_pos _) hYexp
  have hY1 : 1 ≤ Y := le_trans (Real.one_le_exp (by positivity)) hYexp
  have hX_pos : 0 < X := by dsimp [Y] at hY1; linarith
  have hY_le_X : Y ≤ X := by dsimp [Y] at hY1 ⊢; linarith
  have hlogX_ge : Real.log Y ≤ Real.log X := Real.log_le_log hY_pos hY_le_X
  have hlogX_pos : 0 < Real.log X := by linarith
  have hY_to_X : Y / (Real.log Y) ^ 2 ≤ (105 / 100 : ℝ) * (X / 2) / (Real.log X) ^ 2 := by
    have hlogX_le : Real.log X ≤ Real.log Y * (65 / 64 : ℝ) := by
      have h1 := Real.log_le_log hX_pos (by dsimp [Y]; linarith : X ≤ 2 * Y)
      rw [Real.log_mul (by norm_num) hY_pos.ne'] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have h2Y_le : 2 * Y ≤ X * (101 / 100 : ℝ) := by
      have hY100 : 100 ≤ X := by
        have : Real.exp 6 ≤ Y := (Real.exp_le_exp.mpr (by norm_num : (6 : ℝ) ≤ 64)).trans
          ((Real.exp_le_exp.mpr (le_max_left _ _)).trans hYexp)
        have h26 : (64 : ℝ) ≤ Real.exp 6 := by
          have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 6
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
        dsimp [Y] at this; linarith
      dsimp [Y]; linarith
    rw [div_le_div_iff₀ (sq_pos_of_pos hlogY_pos) (sq_pos_of_pos hlogX_pos)]
    have hsq : (Real.log X) ^ 2 ≤ (Real.log Y) ^ 2 * (65 / 64 : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ hlogX_pos.le hlogX_le 2; rwa [mul_pow] at this
    calc Y * (Real.log X) ^ 2
        ≤ Y * ((Real.log Y) ^ 2 * (65 / 64 : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsq hY_pos.le
      _ = (2 * Y) * ((65 / 64 : ℝ) ^ 2 / 2 * (Real.log Y) ^ 2) := by ring
      _ ≤ (X * (101 / 100 : ℝ)) * ((65 / 64 : ℝ) ^ 2 / 2 * (Real.log Y) ^ 2) :=
          mul_le_mul_of_nonneg_right h2Y_le (by positivity)
      _ ≤ (105 / 100 : ℝ) * (X / 2) * (Real.log Y) ^ 2 := by
          have hnn : 0 ≤ X * (Real.log Y) ^ 2 := by positivity
          nlinarith [show (X * (101 / 100 : ℝ)) * ((65 / 64 : ℝ) ^ 2 / 2 * (Real.log Y) ^ 2) =
            ((101 / 100 : ℝ) * (65 / 64 : ℝ) ^ 2 / 2) * (X * (Real.log Y) ^ 2) by ring,
            show (105 / 100 : ℝ) * (X / 2) * (Real.log Y) ^ 2 =
            ((105 / 100 : ℝ) / 2) * (X * (Real.log Y) ^ 2) by ring]
  obtain ⟨w, hw_abs, hw_le_D, hw_moeb, h8D, hR_small, hw_sum⟩ := hW
  have hd1 := b2_switch_decompose_mod8 (S := b2HiSet (b2L Y) (b2M Y) (b2N Y))
    (fun n hn ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1) hw_abs hw_le_D hw_moeb h8D
  have hd2 := b2_switch_decompose_mod8 (S := b2LoSet (b2L Y) (b2M Y) (b2N Y))
    (fun n hn ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1) hw_abs hw_le_D hw_moeb h8D
  have hrem_le : 4 * (Y / (Real.log Y) ^ (3 : ℝ)) ≤ (2 / 10000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (Real.log Y) ^ 3 = (Real.log Y) ^ 2 * Real.log Y by ring, ← div_div]
    have h1 : 10 ^ 6 / cOdd ≤ Real.log Y := (le_max_right _ _).trans hlogY_max
    have h2 : 4 * ((Y / (Real.log Y) ^ 2) / Real.log Y) ≤
        4 * (((105 / 100 : ℝ) * (X / 2) / (Real.log X) ^ 2) / (10 ^ 6 / cOdd)) :=
      mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hY_to_X (by positivity) h1) (by norm_num)
    have hrew : 4 * (((105 / 100 : ℝ) * (X / 2) / (Real.log X) ^ 2) / (10 ^ 6 / cOdd)) =
        (4 * (105 / 100 : ℝ) / 2 * 16 / 10 ^ 6) * ((cOdd / 16) * X / (Real.log X) ^ 2) := by
      field_simp [hc.ne', hlogX_pos.ne']
    rw [hrew] at h2
    have hc_le : (4 * (105 / 100 : ℝ) / 2 * 16 / 10 ^ 6) ≤ 2 / 10000 := by norm_num
    exact h2.trans ((mul_le_mul_of_nonneg_right hc_le (by positivity)).trans_eq (by ring))
  have hcard_sum : ((b2HiSet (b2L Y) (b2M Y) (b2N Y)).card : ℝ) / 4 +
      ((b2LoSet (b2L Y) (b2M Y) (b2N Y)).card : ℝ) / 4 ≤
      (2 / 4999 + 2 / 100000 : ℝ) * (Y / (8 * Real.log Y)) := by
    linarith [show ((2 / 4999 + 1 / 100000 : ℝ) * (Y / (2 * Real.log Y))) / 4 +
      ((1 / 100000 : ℝ) * (Y / (2 * Real.log Y))) / 4 =
      (2 / 4999 + 2 / 100000 : ℝ) * (Y / (8 * Real.log Y)) by ring]
  have hmain : (((b2HiSet (b2L Y) (b2M Y) (b2N Y)).card : ℝ) / 4 +
      ((b2LoSet (b2L Y) (b2M Y) (b2N Y)).card : ℝ) / 4) *
        (∑ d ∈ (oddProd ⌊Y ^ (1 / 4 : ℝ)⌋₊).divisors, w d * (1 / (d.totient : ℝ))) ≤
      (38 / 10000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 := by
    have h1 : (((b2HiSet (b2L Y) (b2M Y) (b2N Y)).card : ℝ) / 4 +
        ((b2LoSet (b2L Y) (b2M Y) (b2N Y)).card : ℝ) / 4) *
          (∑ d ∈ (oddProd ⌊Y ^ (1 / 4 : ℝ)⌋₊).divisors, w d * (1 / (d.totient : ℝ))) ≤
        ((2 / 4999 + 2 / 100000 : ℝ) * (Y / (8 * Real.log Y))) *
          ((2 * A_bar + 1 / 10 : ℝ) * (cOdd / Real.log Y)) := by
      calc _ ≤ (((b2HiSet (b2L Y) (b2M Y) (b2N Y)).card : ℝ) / 4 +
              ((b2LoSet (b2L Y) (b2M Y) (b2N Y)).card : ℝ) / 4) *
                ((2 * A_bar + 1 / 10 : ℝ) * (cOdd / Real.log Y)) :=
            mul_le_mul_of_nonneg_left hw_sum (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard_sum (by unfold A_bar; positivity)
    have hrew1 : ((2 / 4999 + 2 / 100000 : ℝ) * (Y / (8 * Real.log Y))) *
        ((2 * A_bar + 1 / 10 : ℝ) * (cOdd / Real.log Y)) =
        ((2 / 4999 + 2 / 100000 : ℝ) * (2 * A_bar + 1 / 10 : ℝ)) *
          ((cOdd / 8) * (Y / (Real.log Y) ^ 2)) := by ring
    have h2 : (cOdd / 8) * (Y / (Real.log Y) ^ 2) ≤
        (105 / 100 : ℝ) * ((cOdd / 16) * X / (Real.log X) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hY_to_X (show 0 ≤ cOdd / 8 by positivity)
      linarith [show (cOdd / 8) * ((105 / 100 : ℝ) * (X / 2) / (Real.log X) ^ 2) =
        (105 / 100 : ℝ) * ((cOdd / 16) * X / (Real.log X) ^ 2) by ring]
    have hcoef : (2 / 4999 + 2 / 100000 : ℝ) * (2 * A_bar + 1 / 10 : ℝ) * (105 / 100 : ℝ) ≤ 38 / 10000 := by
      unfold A_bar; norm_num
    rw [hrew1] at h1
    calc _ ≤ ((2 / 4999 + 2 / 100000 : ℝ) * (2 * A_bar + 1 / 10 : ℝ)) *
            ((105 / 100 : ℝ) * ((cOdd / 16) * X / (Real.log X) ^ 2)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by unfold A_bar; positivity))
      _ = ((2 / 4999 + 2 / 100000 : ℝ) * (2 * A_bar + 1 / 10 : ℝ) * (105 / 100 : ℝ)) *
            ((cOdd / 16) * X / (Real.log X) ^ 2) := by ring
      _ ≤ (38 / 10000 : ℝ) * ((cOdd / 16) * X / (Real.log X) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (38 / 10000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 := by ring
  have hcomb : (((b2HiSet (b2L Y) (b2M Y) (b2N Y)).filter fun n ↦ n % 8 = 1 ∧ (4 * n + 1).Prime).card : ℝ) +
      (((b2LoSet (b2L Y) (b2M Y) (b2N Y)).filter fun n ↦ n % 8 = 1 ∧ (4 * n + 1).Prime).card : ℝ) ≤
      (((b2HiSet (b2L Y) (b2M Y) (b2N Y)).card : ℝ) / 4 +
        ((b2LoSet (b2L Y) (b2M Y) (b2N Y)).card : ℝ) / 4) *
          (∑ d ∈ (oddProd ⌊Y ^ (1 / 4 : ℝ)⌋₊).divisors, w d * (1 / (d.totient : ℝ))) +
      4 * (Y / (Real.log Y) ^ (3 : ℝ)) := by
    have hbv1 := hBV.1; have hbv2 := hBV.2
    linarith [hd1, hd2, hR_small, hbv1, hbv2]
  linarith [hcomb, hmain, hrem_le,
    show (38 / 10000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 +
      (2 / 10000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 =
      (4 / 1000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 by ring]

/-! ### 5. High-Order Supplies (`factorOrder q > X^(5001/10000)`) & Four Headline Theorems -/

/-- Elementary count of primes with `factorOrder q ≤ U`: at most `U ^ 2`, since for each
`u ∈ [1, U]` the distinct primes with `factorOrder q = u` multiply to `≤ 2^u - 1 < 2^u`. -/
lemma small_factorOrder_card_le (X : ℝ) (U : ℕ) :
    ((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ q.Prime ∧ 1 ≤ factorOrder q ∧ factorOrder q ≤ U).card ≤
      U ^ 2 := by
  let S := (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ q.Prime ∧ 1 ≤ factorOrder q ∧ factorOrder q ≤ U
  have hsub : S ⊆ (Finset.Icc 1 U).biUnion fun u ↦ S.filter fun q ↦ factorOrder q = u := fun q hq ↦ by
    have h := (Finset.mem_filter.mp hq).2.2
    exact Finset.mem_biUnion.mpr ⟨factorOrder q, Finset.mem_Icc.mpr h, Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
  have hfib : ∀ u ∈ Finset.Icc 1 U, (S.filter fun q ↦ factorOrder q = u).card ≤ u := fun u hu ↦ by
    have hu1 := (Finset.mem_Icc.mp hu).1
    let F := S.filter fun q ↦ factorOrder q = u
    have hprod_dvd : (∏ q ∈ F, q) ∣ mersenne u :=
      Finset.prod_primes_dvd (mersenne u)
        (fun q hq ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1.prime)
        (fun q hq ↦ by
          have hfeq := (Finset.mem_filter.mp hq).2
          exact hfeq ▸ factorOrder_dvd.mp dvd_rfl)
    have h2_le_prod : 2 ^ F.card ≤ ∏ q ∈ F, q := by
      calc 2 ^ F.card = ∏ _q ∈ F, 2 := by simp
        _ ≤ ∏ q ∈ F, q := Finset.prod_le_prod fun q hq ↦
            (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1.two_le
    have hprod_lt : ∏ q ∈ F, q < 2 ^ u :=
      (Nat.le_of_dvd (mersenne_pos.mpr hu1) hprod_dvd).trans_lt
        (Nat.sub_lt (Nat.pow_pos (by decide : 0 < 2)) (by decide))
    have hpow_lt : 2 ^ F.card < 2 ^ u := lt_of_le_of_lt h2_le_prod hprod_lt
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt).le
  calc S.card ≤ ((Finset.Icc 1 U).biUnion fun u ↦ S.filter fun q ↦ factorOrder q = u).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ Finset.Icc 1 U, (S.filter fun q ↦ factorOrder q = u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ Finset.Icc 1 U, U := Finset.sum_le_sum fun u hu ↦ (hfib u hu).trans (Finset.mem_Icc.mp hu).2
    _ = U ^ 2 := by rw [Finset.sum_const, Nat.card_Icc]; simp [sq]

/-- Extracted Step 1 for `chen_high_order_mod8_supply`: quantitative `(1/200) * (cOdd/4)` lower
bound on squarefree `ω((q - 1)/2) ≤ 2` Chen primes `q ≡ 7 (mod 8)`. -/
private lemma chen_good_supply_mod8 :
    ∀ᶠ X : ℝ in Filter.atTop,
      let z₀ := ⌊X ^ (1 / 8 : ℝ)⌋₊
      let S1 := (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
        q.Prime ∧ q % 8 = 7 ∧ Nat.Coprime ((q - 1) / 2) (oddProd z₀)
      let Sq := S1.filter fun q ↦ Squarefree ((q - 1) / 2)
      let Good := Sq.filter fun q ↦ ((q - 1) / 2).primeFactors.card ≤ 2
      (1 / 200 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 ≤ (Good.card : ℝ) := by
  have hc := cOdd_pos
  have hlog2_pow8 : Tendsto (fun X : ℝ ↦ (Real.log X) ^ 2 / X ^ (1 / 8 : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero
    refine h.congr' ?_; filter_upwards [eventually_gt_atTop (1 : ℝ)] with X _; simp
  filter_upwards [
    chen_term1_lower (ε := 1 / 1000) (by norm_num),
    chen_term2_upper (ε := 1 / 1000) (by norm_num),
    chen_term3_upper (ε := 1 / 1000) (by norm_num),
    eventually_ge_atTop (Real.exp (max 64 (10 ^ 5 / cOdd))),
    hlog2_pow8.eventually (eventually_lt_nhds (by positivity : 0 < (1 / 10000 : ℝ) * (cOdd / 4) / 8))] with
      X hT1 hT2 hT3 hXexp hdec8
  intro z₀ S1 Sq Good
  set y₀ : ℕ := ⌊X ^ (1 / 3 : ℝ)⌋₊
  set N : ℕ := ⌊(X - 1) / 2⌋₊
  have hlogX_max : max 64 (10 ^ 5 / cOdd) ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hXexp
  have hlogX : 64 ≤ Real.log X := (le_max_left _ _).trans hlogX_max
  have hlogX_pos : 0 < Real.log X := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXexp
  have hX1 : 1 ≤ X := le_trans (Real.one_le_exp (by positivity)) hXexp
  have hz₀_ge3 : 3 ≤ z₀ := Nat.le_floor <| by
    have h1 : Real.exp 8 ≤ X ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 8 := by
      have h22 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
      rw [← Real.exp_nat_mul] at h22; norm_num at h22
      linarith [Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 8)]
    push_cast; exact h3.trans h1
  have hz₀_r : X ^ (1 / 8 : ℝ) / 2 ≤ (z₀ : ℝ) := by
    have h2 : (2 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]
      linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log X * (1 / 8))]
    linarith [Nat.lt_floor_add_one (X ^ (1 / 8 : ℝ))]
  let NonSq := S1.filter fun q ↦ ¬ Squarefree ((q - 1) / 2)
  let SqBig := Sq.filter fun q ↦ 3 ≤ ((q - 1) / 2).primeFactors.card
  have hS1_rough : ∀ q ∈ S1, ∀ r : ℕ, r.Prime → r ∣ (q - 1) / 2 → z₀ < r := fun q hq r hr hrd ↦ by
    rcases Finset.mem_filter.mp hq with ⟨_, _, hq8, hcop⟩
    have hr_odd : Odd r := (Nat.odd_iff.mpr (by omega : ((q - 1) / 2) % 2 = 1)).of_dvd_nat hrd
    have hr3 : 3 ≤ r := by have := hr.two_le; have := Nat.odd_iff.mp hr_odd; omega
    by_contra hle
    have hr_dvd_prod : r ∣ oddProd z₀ :=
      Nat.dvd_of_mem_primeFactors (mem_primeFactors_oddProd.mpr ⟨hr, hr3, by omega⟩)
    exact hr.ne_one (Nat.eq_one_of_dvd_coprimes hcop hrd hr_dvd_prod)
  have hpart1 : (S1.card : ℝ) = (NonSq.card : ℝ) + (Sq.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := S1) (p := fun q ↦ Squarefree ((q - 1) / 2))
    have h1 : (S1.filter fun q ↦ ¬ Squarefree ((q - 1) / 2)) = NonSq := rfl
    rw [h1] at h; exact_mod_cast (by linarith : S1.card = NonSq.card + Sq.card)
  have hpart2 : (Sq.card : ℝ) = (Good.card : ℝ) + (SqBig.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := Sq)
      (p := fun q ↦ ((q - 1) / 2).primeFactors.card ≤ 2)
    have h1 : Sq.filter (fun q ↦ ¬ ((q - 1) / 2).primeFactors.card ≤ 2) = SqBig := by
      ext q; simp only [SqBig, Finset.mem_filter]
      constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨ha, by omega⟩
    rw [h1] at h; exact_mod_cast h.symm
  have hGood_lb : (1 / 200 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 ≤ (Good.card : ℝ) := by
    have hNonSq_le : (NonSq.card : ℝ) ≤ (1 / 1000 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 := by
      have hsub : NonSq ⊆ (Finset.Icc (z₀ + 1) ⌊X⌋₊).biUnion fun p ↦
          (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦ 2 ≤ q ∧ p ^ 2 ∣ q - 1 := fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqS1, hnsq⟩
        rcases Finset.mem_filter.mp hqS1 with ⟨hqI, hqP, hq8, _⟩
        have hm_pos : 0 < (q - 1) / 2 := by omega
        have hnot_all : ¬ ∀ p : ℕ, p.Prime → ¬ p * p ∣ (q - 1) / 2 := fun hall ↦
          hnsq (Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpp ↦ hall p hp hpp)
        push Not at hnot_all
        obtain ⟨p, hpP, hpp⟩ := hnot_all
        have hp_gt : z₀ < p := hS1_rough q hqS1 p hpP ((dvd_mul_right p p).trans hpp)
        have hp_le : p ≤ ⌊X⌋₊ := by
          have h1 : p ≤ (q - 1) / 2 := Nat.le_of_dvd hm_pos ((dvd_mul_right p p).trans hpp)
          have h2 : q ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hqI).2; omega
        refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨by omega, hp_le⟩,
          Finset.mem_filter.mpr ⟨hqI, hqP.two_le, ?_⟩⟩
        have hpp' : p ^ 2 ∣ (q - 1) / 2 := by rwa [sq]
        exact (show 2 * ((q - 1) / 2) = q - 1 by omega) ▸ dvd_mul_of_dvd_right hpp' 2
      have h1 : (NonSq.card : ℝ) ≤ 2 * X / X ^ (1 / 8 : ℝ) := by
        calc (NonSq.card : ℝ)
            ≤ ∑ p ∈ Finset.Icc (z₀ + 1) ⌊X⌋₊, X / ((p : ℝ) ^ 2) := by
              calc (NonSq.card : ℝ) ≤ (((Finset.Icc (z₀ + 1) ⌊X⌋₊).biUnion fun p ↦
                      (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦ 2 ≤ q ∧ p ^ 2 ∣ q - 1).card : ℝ) :=
                    Nat.cast_le.mpr (Finset.card_le_card hsub)
                _ ≤ ∑ p ∈ Finset.Icc (z₀ + 1) ⌊X⌋₊,
                      (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦ 2 ≤ q ∧ p ^ 2 ∣ q - 1).card : ℝ) := by
                    exact_mod_cast Finset.card_biUnion_le
                _ ≤ _ := Finset.sum_le_sum fun p hp ↦ by
                    have hp_pos : 1 ≤ p := by have := (Finset.mem_Icc.mp hp).1; omega
                    calc _ ≤ ((⌊X⌋₊ / p ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr (card_dvd_sub_one_le (Nat.pow_pos hp_pos) ⌊X⌋₊)
                      _ ≤ (⌊X⌋₊ : ℝ) / ((p ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
                      _ ≤ X / ((p : ℝ) ^ 2) := by push_cast; exact div_le_div_of_nonneg_right (Nat.floor_le hX_pos.le) (by positivity)
          _ = X * ∑ p ∈ Finset.Icc (z₀ + 1) ⌊X⌋₊, 1 / ((p : ℝ) ^ 2) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ X * (1 / (z₀ : ℝ)) := mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le (by omega)) hX_pos.le
          _ ≤ 2 * X / X ^ (1 / 8 : ℝ) := by
              rw [mul_one_div]
              have h := div_le_div_of_nonneg_left hX_pos.le (by positivity) hz₀_r
              linarith [show X / (X ^ (1 / 8 : ℝ) / 2) = 2 * X / X ^ (1 / 8 : ℝ) by ring]
      have h2 := (div_lt_iff₀ (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ))).mp hdec8
      refine h1.trans ?_
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ)) (by positivity)]
      have h3 := mul_le_mul_of_nonneg_left h2.le (show 0 ≤ 2 * X by positivity)
      linarith [show 2 * X * ((1 / 10000 : ℝ) * (cOdd / 4) / 8 * X ^ (1 / 8 : ℝ)) =
        (1 / 40000 : ℝ) * (cOdd / 4) * X * X ^ (1 / 8 : ℝ) by ring,
        show (0 : ℝ) ≤ (cOdd / 4) * X * X ^ (1 / 8 : ℝ) by positivity]
    have hSqBig_le : (SqBig.card : ℝ) ≤
        (1 / 2 : ℝ) * (∑ p ∈ (Finset.Ioc z₀ y₀).filter Nat.Prime,
          (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
            q.Prime ∧ q % 8 = 7 ∧ p ∣ (q - 1) / 2 ∧ Nat.Coprime ((q - 1) / 2) (oddProd z₀)).card : ℝ)) +
        (1 / 2 : ℝ) * (((chenTripleSet z₀ y₀ N).filter fun m ↦ m % 4 = 3 ∧ (2 * m + 1).Prime).card : ℝ) := by
      have hpt : ∀ q ∈ SqBig, (1 : ℝ) ≤
          (1 / 2 : ℝ) * (((Finset.Ioc z₀ y₀).filter fun p : ℕ ↦ p.Prime ∧ p ∣ (q - 1) / 2).card : ℝ) +
          (1 / 2 : ℝ) * (if (q - 1) / 2 ∈ chenTripleSet z₀ y₀ N then 1 else 0) := fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqSq, h3⟩
        rcases Finset.mem_filter.mp hqSq with ⟨hq1, hsq⟩
        rcases Finset.mem_filter.mp hq1 with ⟨hqI, hqP, hq8, _⟩
        have hq_le : (q : ℝ) ≤ X := (Nat.cast_le.mpr (Finset.mem_Icc.mp hqI).2).trans (Nat.floor_le hX_pos.le)
        have hm_le : (q - 1) / 2 ≤ N := Nat.le_floor <| by
          have hcast : ((2 * ((q - 1) / 2) + 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (by omega)
          push_cast at hcast; linarith
        have hcube : (q - 1) / 2 < (y₀ + 1) ^ 3 := by
          have hy : X ^ (1 / 3 : ℝ) < (y₀ : ℝ) + 1 := Nat.lt_floor_add_one _
          have hpow : X < ((y₀ : ℝ) + 1) ^ 3 := by
            have h1 := pow_lt_pow_left₀ hy (by positivity) (by decide : 3 ≠ 0)
            rwa [← Real.rpow_natCast (X ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hX_pos.le,
              show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one] at h1
          have hm_lt : (((q - 1) / 2 : ℕ) : ℝ) < ((y₀ + 1 : ℕ) : ℝ) ^ 3 := by
            have : (((q - 1) / 2 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (by omega)
            push_cast; linarith
          exact_mod_cast hm_lt
        exact chen_weight_of_three_primeFactors (by omega) hm_le hsq (hS1_rough q hq1) hcube h3
      have hsum1 := Finset.sum_le_sum hpt
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum] at hsum1
      have hp2 : (∑ q ∈ SqBig, (((Finset.Ioc z₀ y₀).filter fun p : ℕ ↦ p.Prime ∧ p ∣ (q - 1) / 2).card : ℝ)) ≤
          ∑ p ∈ (Finset.Ioc z₀ y₀).filter Nat.Prime,
            (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
              q.Prime ∧ q % 8 = 7 ∧ p ∣ (q - 1) / 2 ∧ Nat.Coprime ((q - 1) / 2) (oddProd z₀)).card : ℝ) := by
        have hrew : ∀ q ∈ SqBig,
            (((Finset.Ioc z₀ y₀).filter fun p : ℕ ↦ p.Prime ∧ p ∣ (q - 1) / 2).card : ℝ) =
              ∑ p ∈ (Finset.Ioc z₀ y₀).filter Nat.Prime, if p ∣ (q - 1) / 2 then (1 : ℝ) else 0 := fun q _ ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext p; simp only [Finset.mem_filter]; tauto
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        refine Nat.cast_le.mpr (Finset.card_le_card fun q hq ↦ ?_)
        rcases Finset.mem_filter.mp hq with ⟨hqSq, hpd⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hqSq).1).1 with ⟨hqI, hqP, hq8, hcop⟩
        exact Finset.mem_filter.mpr ⟨hqI, hqP, hq8, hpd, hcop⟩
      have hp3 : (∑ q ∈ SqBig, if (q - 1) / 2 ∈ chenTripleSet z₀ y₀ N then (1 : ℝ) else 0) ≤
          (((chenTripleSet z₀ y₀ N).filter fun m ↦ m % 4 = 3 ∧ (2 * m + 1).Prime).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        let S3 := SqBig.filter fun q ↦ (q - 1) / 2 ∈ chenTripleSet z₀ y₀ N
        have hinj : Set.InjOn (fun q ↦ (q - 1) / 2) (S3 : Set ℕ) := fun a ha b hb hab ↦ by
          have ha1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).1).1
          have hb1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).1).1
          have ha8 := (Finset.mem_filter.mp ha1).2.2.1
          have hb8 := (Finset.mem_filter.mp hb1).2.2.1
          dsimp at hab; omega
        have hsub : S3.image (fun q ↦ (q - 1) / 2) ⊆
            (chenTripleSet z₀ y₀ N).filter fun m ↦ m % 4 = 3 ∧ (2 * m + 1).Prime := fun m hm ↦ by
          rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
          rcases Finset.mem_filter.mp hq with ⟨hqSq, htri⟩
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hqSq).1).1 with ⟨_, hqP, hq8, _⟩
          exact Finset.mem_filter.mpr ⟨htri, by omega, by rwa [show 2 * ((q - 1) / 2) + 1 = q by omega]⟩
        exact_mod_cast (Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card hsub)
      linarith
    have hmargin : (1 / 200 : ℝ) ≤
        (8 * (1 - d4_bar) - 1 / 1000) -
        (1 / 2) * (2 * A_bar * Real.log 6 + 1 / 1000) -
        (1 / 2) * (2 * A_bar * (3684 / 10000) + 1 / 1000) - 1 / 1000 := by
      have hlog6 := log_six_le; unfold A_bar d4_bar; linarith
    have hmul := mul_le_mul_of_nonneg_right hmargin (show 0 ≤ (cOdd / 4) * X / (Real.log X) ^ 2 by positivity)
    linarith [hT1, hT2, hT3, hNonSq_le, hSqBig_le, hpart1, hpart2, hmul,
      show (1 / 200 : ℝ) * ((cOdd / 4) * X / (Real.log X) ^ 2) =
        (1 / 200 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 by ring,
      show ((8 * (1 - d4_bar) - 1 / 1000) - (1 / 2) * (2 * A_bar * Real.log 6 + 1 / 1000) -
        (1 / 2) * (2 * A_bar * (3684 / 10000) + 1 / 1000) - 1 / 1000) *
        ((cOdd / 4) * X / (Real.log X) ^ 2) =
        (8 * (1 - d4_bar) - 1 / 1000) * (cOdd / 4) * X / (Real.log X) ^ 2 -
        (1 / 2) * ((2 * A_bar * Real.log 6 + 1 / 1000) * (cOdd / 4) * X / (Real.log X) ^ 2) -
        (1 / 2) * ((2 * A_bar * (3684 / 10000) + 1 / 1000) * (cOdd / 4) * X / (Real.log X) ^ 2) -
        (1 / 1000 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 by ring]
  exact hGood_lb

/-- **Class 1 High-Order Supply**: eventually at least `c * X / (log X)^2` primes `q ≤ X`
(`q ≡ 7 (mod 8)`) satisfy `(q - 1) / 2` squarefree, `ω ≤ 2`, non-intrinsic `factorOrder q`,
`2 ≤ ω(Φ_{factorOrder q}(2))`, AND `X ^ (5001 / 10000) < factorOrder q`! -/
lemma chen_high_order_mod8_supply :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in Filter.atTop,
      let z₀ := ⌊X ^ (1 / 8 : ℝ)⌋₊
      ∃ Qhi : Finset ℕ,
        c * X / (Real.log X) ^ 2 ≤ (Qhi.card : ℝ) ∧
        ∀ q ∈ Qhi,
          q ∈ Finset.Icc 1 ⌊X⌋₊ ∧ q.Prime ∧ q % 8 = 7 ∧
          Squarefree ((q - 1) / 2) ∧ ((q - 1) / 2).primeFactors.card ≤ 2 ∧
          (∀ r : ℕ, r.Prime → r ∣ (q - 1) / 2 → z₀ < r) ∧
          factorOrder q ∣ (q - 1) / 2 ∧
          X ^ (5001 / 10000 : ℝ) < (factorOrder q : ℝ) ∧
          (¬ ∃ p : ℕ, intrinsicIndex (factorOrder q) p) ∧
          2 ≤ (Nat.cyclotomicEval (factorOrder q) 2).primeFactors.card := by
  have hc := cOdd_pos
  refine ⟨(1 / 2000 : ℝ) * (cOdd / 4), by positivity, ?_⟩
  have hlog2_pow8 : Tendsto (fun X : ℝ ↦ (Real.log X) ^ 2 / X ^ (1 / 8 : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero
    refine h.congr' ?_; filter_upwards [eventually_gt_atTop (1 : ℝ)] with X _; simp
  have hlog2_pow2 : Tendsto (fun X : ℝ ↦ (Real.log X) ^ 2 / X ^ (2 / 10000 : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 2 / 10000)).tendsto_div_nhds_zero
    refine h.congr' ?_; filter_upwards [eventually_gt_atTop (1 : ℝ)] with X _; simp
  filter_upwards [
    chen_good_supply_mod8,
    b2_switch_upper_mod8,
    pow_two_floor_gt_add_two,
    eventually_ge_atTop (Real.exp (max 64 (10 ^ 5 / cOdd))),
    hlog2_pow8.eventually (eventually_lt_nhds (by positivity : 0 < (1 / 10000 : ℝ) * (cOdd / 4) / 8)),
    hlog2_pow2.eventually (eventually_lt_nhds (by positivity : 0 < (1 / 10000 : ℝ) * (cOdd / 4) / 4)),
    log_rpow_eventually_le_rpow (A := 4) (δ := 1 / 10000) (by norm_num)] with
      X hGood_lb hB2 hpow2 hXexp hdec8 hdec2 hlog4
  intro z₀
  have hlogX_max : max 64 (10 ^ 5 / cOdd) ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hXexp
  have hlogX : 64 ≤ Real.log X := (le_max_left _ _).trans hlogX_max
  have hlogX_pos : 0 < Real.log X := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXexp
  have hX1 : 1 ≤ X := le_trans (Real.one_le_exp (by positivity)) hXexp
  have hz₀_ge3 : 3 ≤ z₀ := Nat.le_floor <| by
    have h1 : Real.exp 8 ≤ X ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 8 := by
      have h22 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
      rw [← Real.exp_nat_mul] at h22; norm_num at h22
      linarith [Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 8)]
    push_cast; exact h3.trans h1
  have hz₀_r : X ^ (1 / 8 : ℝ) / 2 ≤ (z₀ : ℝ) := by
    have h2 : (2 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]
      linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log X * (1 / 8))]
    linarith [Nat.lt_floor_add_one (X ^ (1 / 8 : ℝ))]
  let S1 := (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
    q.Prime ∧ q % 8 = 7 ∧ Nat.Coprime ((q - 1) / 2) (oddProd z₀)
  let Sq := S1.filter fun q ↦ Squarefree ((q - 1) / 2)
  let Good := Sq.filter fun q ↦ ((q - 1) / 2).primeFactors.card ≤ 2
  have hS1_rough : ∀ q ∈ S1, ∀ r : ℕ, r.Prime → r ∣ (q - 1) / 2 → z₀ < r := fun q hq r hr hrd ↦ by
    rcases Finset.mem_filter.mp hq with ⟨_, _, hq8, hcop⟩
    have hr_odd : Odd r := (Nat.odd_iff.mpr (by omega : ((q - 1) / 2) % 2 = 1)).of_dvd_nat hrd
    have hr3 : 3 ≤ r := by have := hr.two_le; have := Nat.odd_iff.mp hr_odd; omega
    by_contra hle
    have hr_dvd_prod : r ∣ oddProd z₀ :=
      Nat.dvd_of_mem_primeFactors (mem_primeFactors_oddProd.mpr ⟨hr, hr3, by omega⟩)
    exact hr.ne_one (Nat.eq_one_of_dvd_coprimes hcop hrd hr_dvd_prod)
  -- Step 2: Remove 4 bad sets from `Good`:
  --   (a) `Qsmall := {q ∈ Good : q ≤ X / (log X)^3}` (size ≤ X / (log X)^3)
  --   (b) `QlowOrd := {q ∈ Good : factorOrder q ≤ ⌊X^(4999/10000)⌋₊}` (size ≤ X^(9998/10000))
  --   (c) `Qint := {q ∈ Good : ∃ p, intrinsicIndex (factorOrder q) p}` (size ≤ 2 * X^(7/8))
  --   (d) `QB2 := {q ∈ Good : (q - 1)/2 ∈ b2HiSet ∪ b2LoSet}` (size ≤ (4/1000) * (cOdd/4) * X / (log X)^2)
  set Uord : ℕ := ⌊X ^ (4999 / 10000 : ℝ)⌋₊
  let Qsmall := Good.filter fun q : ℕ ↦ (q : ℝ) ≤ X / (Real.log X) ^ 3
  let Qlow := Good.filter fun q : ℕ ↦ factorOrder q ≤ Uord
  let Qint := Good.filter fun q : ℕ ↦ ∃ p : ℕ, intrinsicIndex (factorOrder q) p
  let QB2 := Good.filter fun q : ℕ ↦
    (q - 1) / 2 ∈ b2HiSet (b2L X) (b2M X) (b2N X) ∨ (q - 1) / 2 ∈ b2LoSet (b2L X) (b2M X) (b2N X)
  let Qhi := Good.filter fun q : ℕ ↦
    X / (Real.log X) ^ 3 < (q : ℝ) ∧ Uord < factorOrder q ∧
    (¬ ∃ p : ℕ, intrinsicIndex (factorOrder q) p) ∧
    (q - 1) / 2 ∉ b2HiSet (b2L X) (b2M X) (b2N X) ∧ (q - 1) / 2 ∉ b2LoSet (b2L X) (b2M X) (b2N X)
  have hQ_cover : Good.card ≤ Qhi.card + Qsmall.card + Qlow.card + Qint.card + QB2.card := by
    have hsub : Good ⊆ Qhi ∪ Qsmall ∪ Qlow ∪ Qint ∪ QB2 := fun q hq ↦ by
      by_cases h1 : (q : ℝ) ≤ X / (Real.log X) ^ 3
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h1⟩))))
      · by_cases h2 : factorOrder q ≤ Uord
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hq, h2⟩)))
        · by_cases h3 : ∃ p : ℕ, intrinsicIndex (factorOrder q) p
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h3⟩))
          · by_cases h4 : (q - 1) / 2 ∈ b2HiSet (b2L X) (b2M X) (b2N X) ∨
                (q - 1) / 2 ∈ b2LoSet (b2L X) (b2M X) (b2N X)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h4⟩)
            · push Not at h4
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_filter.mpr
                  ⟨hq, lt_of_not_ge h1, lt_of_not_ge h2, h3, h4.1, h4.2⟩))))
    calc Good.card ≤ (Qhi ∪ Qsmall ∪ Qlow ∪ Qint ∪ QB2).card := Finset.card_le_card hsub
      _ ≤ (Qhi ∪ Qsmall ∪ Qlow ∪ Qint).card + QB2.card := Finset.card_union_le _ _
      _ ≤ (Qhi ∪ Qsmall ∪ Qlow).card + Qint.card + QB2.card := by have := Finset.card_union_le (Qhi ∪ Qsmall ∪ Qlow) Qint; omega
      _ ≤ (Qhi ∪ Qsmall).card + Qlow.card + Qint.card + QB2.card := by have := Finset.card_union_le (Qhi ∪ Qsmall) Qlow; omega
      _ ≤ Qhi.card + Qsmall.card + Qlow.card + Qint.card + QB2.card := by have := Finset.card_union_le Qhi Qsmall; omega
  have hQsmall_le : (Qsmall.card : ℝ) ≤ (1 / 10000 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 := by
    have hsub : Qsmall ⊆ Finset.Icc 1 ⌊X / (Real.log X) ^ 3⌋₊ := fun q hq ↦ by
      have hqI := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hqI).1, Nat.le_floor (Finset.mem_filter.mp hq).2⟩
    have h1 : (Qsmall.card : ℝ) ≤ X / (Real.log X) ^ 3 :=
      (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (by simp))).trans (Nat.floor_le (by positivity))
    have hbig : 10 ^ 5 / cOdd ≤ Real.log X := (le_max_right _ _).trans hlogX_max
    have h2 : 10 ^ 5 ≤ cOdd * Real.log X := by linarith [(div_le_iff₀ hc).mp hbig]
    refine h1.trans ?_
    rw [show (Real.log X) ^ 3 = (Real.log X) ^ 2 * Real.log X by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 1 ≤ (1 / 10000 : ℝ) * (cOdd / 4) * Real.log X := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ X * (Real.log X) ^ 2 by positivity)
    linarith [show X * (Real.log X) ^ 2 * 1 = X * (Real.log X) ^ 2 by ring,
      show X * (Real.log X) ^ 2 * ((1 / 10000 : ℝ) * (cOdd / 4) * Real.log X) =
        (1 / 10000 : ℝ) * (cOdd / 4) * X * ((Real.log X) ^ 2 * Real.log X) by ring]
  have hQlow_le : (Qlow.card : ℝ) ≤ (1 / 10000 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 := by
    have hsub : Qlow ⊆ (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦ q.Prime ∧ 1 ≤ factorOrder q ∧ factorOrder q ≤ Uord := fun q hq ↦ by
      have hq1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
      rcases Finset.mem_filter.mp hq1 with ⟨hqI, hqP, hq8, _⟩
      have hd_dvd : factorOrder q ∣ (q - 1) / 2 := seven_order_dvd_half hqP hq8
      exact Finset.mem_filter.mpr ⟨hqI, hqP, Nat.pos_of_dvd_of_pos hd_dvd (by omega), (Finset.mem_filter.mp hq).2⟩
    have h1 : (Qlow.card : ℝ) ≤ X ^ (9998 / 10000 : ℝ) := by
      calc (Qlow.card : ℝ) ≤ (Uord ^ 2 : ℕ) :=
            Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (small_factorOrder_card_le X Uord))
        _ = (Uord : ℝ) ^ 2 := by push_cast; rfl
        _ ≤ (X ^ (4999 / 10000 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 2
        _ = X ^ (9998 / 10000 : ℝ) := by
            rw [← Real.rpow_natCast (X ^ (4999 / 10000 : ℝ)) 2, ← Real.rpow_mul hX_pos.le]; norm_num
    have h2 := (div_lt_iff₀ (Real.rpow_pos_of_pos hX_pos (2 / 10000 : ℝ))).mp hdec2
    have hXsplit : X ^ (9998 / 10000 : ℝ) * X ^ (2 / 10000 : ℝ) = X := by
      rw [← Real.rpow_add hX_pos]; norm_num
    refine h1.trans ?_
    rw [le_div_iff₀ (sq_pos_of_pos hlogX_pos)]
    calc X ^ (9998 / 10000 : ℝ) * (Real.log X) ^ 2
        ≤ X ^ (9998 / 10000 : ℝ) * ((1 / 10000 : ℝ) * (cOdd / 4) / 4 * X ^ (2 / 10000 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2.le (Real.rpow_nonneg hX_pos.le (9998 / 10000 : ℝ))
      _ = (1 / 40000 : ℝ) * (cOdd / 4) * (X ^ (9998 / 10000 : ℝ) * X ^ (2 / 10000 : ℝ)) := by ring
      _ = (1 / 40000 : ℝ) * (cOdd / 4) * X := by rw [hXsplit]
      _ ≤ (1 / 10000 : ℝ) * (cOdd / 4) * X := by
          have hnn : (0 : ℝ) ≤ (cOdd / 4) * X := by positivity
          linarith
  have hQint_le : (Qint.card : ℝ) ≤ (1 / 10000 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 := by
    have h_eq_m : ∀ q ∈ Qint,
        let p := intrinsicFactor (factorOrder q)
        p.Prime ∧ p ≤ ⌊X⌋₊ / z₀ ∧ q = 2 * (p * factorOrder p) + 1 := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqG, ⟨p, hp_int⟩⟩
      rcases Finset.mem_filter.mp hqG with ⟨hqSq, hcard2⟩
      rcases Finset.mem_filter.mp hqSq with ⟨hqS1, hsq⟩
      rcases Finset.mem_filter.mp hqS1 with ⟨hqI, hqP, hq8, _⟩
      have hp_eq : intrinsicFactor (factorOrder q) = p := intrinsicFactor_eq hp_int
      dsimp only; rw [hp_eq]
      have hd_dvd : factorOrder q ∣ (q - 1) / 2 := seven_order_dvd_half hqP hq8
      have hd_sq : Squarefree (factorOrder q) := hsq.squarefree_of_dvd hd_dvd
      rcases hp_int with ⟨hpP, hpO, j, hj_pos, hd_eq⟩
      have hj1 : j = 1 := by
        by_contra hne
        have h2 : p * p ∣ factorOrder q :=
          (show p * p ∣ p ^ j by rw [← sq]; exact pow_dvd_pow p (by omega)).trans
            (hd_eq ▸ dvd_mul_right _ _)
        exact hpP.not_isUnit (hd_sq p h2)
      subst hj1; rw [pow_one] at hd_eq
      have hordp_gt1 : 1 < factorOrder p := by
        have hpos : 0 < factorOrder p := Nat.pos_of_dvd_of_pos (factorOrder_dvd_predecessor hpP hpO)
          (by have := hpP.two_le; omega)
        by_contra hle; have h1 : factorOrder p = 1 := by omega
        have hdvd := factorOrder_dvd.mp (h1 ▸ dvd_rfl : factorOrder p ∣ 1)
        have : mersenne 1 = 1 := by decide
        rw [this] at hdvd; exact hpP.ne_one (Nat.eq_one_of_dvd_one hdvd)
      obtain ⟨r, hrP, hrd⟩ := Nat.exists_prime_and_dvd (by omega : factorOrder p ≠ 1)
      have hr_dvd_m : r ∣ (q - 1) / 2 := (hrd.trans (dvd_mul_left _ p)).trans (hd_eq ▸ hd_dvd)
      have hr_gt : z₀ < r := hS1_rough q hqS1 r hrP hr_dvd_m
      have hr_lt_p : r < p := by
        have h1 : r ≤ p - 1 := Nat.le_of_dvd (by have := hpP.two_le; omega)
          (hrd.trans (factorOrder_dvd_predecessor hpP hpO))
        omega
      have hpf_ge2 : 2 ≤ (factorOrder q).primeFactors.card := by
        have hsub : ({p, r} : Finset ℕ) ⊆ (factorOrder q).primeFactors := by
          have hd_ne0 : factorOrder q ≠ 0 := by rw [hd_eq]; exact (Nat.mul_pos hpP.pos (by omega)).ne'
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Nat.mem_primeFactors.mpr ⟨hpP, hd_eq ▸ dvd_mul_right x _, hd_ne0⟩
          · rw [Finset.mem_singleton.mp hx']
            exact Nat.mem_primeFactors.mpr ⟨hrP, hd_eq ▸ hrd.trans (dvd_mul_left _ p), hd_ne0⟩
        calc 2 = ({p, r} : Finset ℕ).card := (Finset.card_pair hr_lt_p.ne').symm
          _ ≤ (factorOrder q).primeFactors.card := Finset.card_le_card hsub
      have hpf_eq : (factorOrder q).primeFactors = ((q - 1) / 2).primeFactors :=
        Finset.eq_of_subset_of_card_le (Nat.primeFactors_mono hd_dvd (by omega)) (by omega)
      have hd_eq_m : factorOrder q = (q - 1) / 2 := by
        rw [← Nat.prod_primeFactors_of_squarefree hd_sq, hpf_eq, Nat.prod_primeFactors_of_squarefree hsq]
      have hq_le : q ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hqI).2
      have hordp_ge_z0 : z₀ < factorOrder p := lt_of_lt_of_le hr_gt (Nat.le_of_dvd (by omega) hrd)
      have hp_le : p ≤ ⌊X⌋₊ / z₀ := (Nat.le_div_iff_mul_le (by omega)).mpr (by
        have h1 : p * z₀ ≤ p * factorOrder p := Nat.mul_le_mul_left p hordp_ge_z0.le
        rw [← hd_eq, hd_eq_m] at h1; omega)
      exact ⟨hpP, hp_le, by rw [← hd_eq, hd_eq_m]; omega⟩
    have hinj : Set.InjOn (fun q ↦ intrinsicFactor (factorOrder q)) (Qint : Set ℕ) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have h1 := (h_eq_m q₁ (Finset.mem_coe.mp hq₁)).2.2
      have h2 := (h_eq_m q₂ (Finset.mem_coe.mp hq₂)).2.2
      dsimp only at heq; rw [h1, h2, heq]
    have hsub : Qint.image (fun q ↦ intrinsicFactor (factorOrder q)) ⊆ Finset.Icc 1 (⌊X⌋₊ / z₀) := fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      have ⟨hpP, hp_le, _⟩ := h_eq_m q hq
      exact Finset.mem_Icc.mpr ⟨hpP.one_le, hp_le⟩
    have h1 : (Qint.card : ℝ) ≤ 2 * X / X ^ (1 / 8 : ℝ) := by
      have hnat : Qint.card ≤ ⌊X⌋₊ / z₀ := by
        calc Qint.card = (Qint.image (fun q ↦ intrinsicFactor (factorOrder q))).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.Icc 1 (⌊X⌋₊ / z₀)).card := Finset.card_le_card hsub
          _ = ⌊X⌋₊ / z₀ := by simp
      have hr : (Qint.card : ℝ) ≤ X / (z₀ : ℝ) :=
        (Nat.cast_le.mpr hnat).trans (Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hX_pos.le) (by positivity)))
      have h2 := div_le_div_of_nonneg_left hX_pos.le (by positivity) hz₀_r
      linarith [show X / (X ^ (1 / 8 : ℝ) / 2) = 2 * X / X ^ (1 / 8 : ℝ) by ring]
    have h2 := (div_lt_iff₀ (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ))).mp hdec8
    refine h1.trans ?_
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ)) (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left h2.le (show 0 ≤ 2 * X by positivity)
    linarith [show 2 * X * ((1 / 10000 : ℝ) * (cOdd / 4) / 8 * X ^ (1 / 8 : ℝ)) =
      (1 / 40000 : ℝ) * (cOdd / 4) * X * X ^ (1 / 8 : ℝ) by ring,
      show (0 : ℝ) ≤ (cOdd / 4) * X * X ^ (1 / 8 : ℝ) by positivity]
  have hQB2_le : (QB2.card : ℝ) ≤ (4 / 1000 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 := by
    have hinj : Set.InjOn (fun q ↦ (q - 1) / 2) (QB2 : Set ℕ) := fun a ha b hb hab ↦ by
      have ha8 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).1).1).2.2.1
      have hb8 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).1).1).2.2.1
      dsimp at hab; omega
    have hsub : QB2.image (fun q ↦ (q - 1) / 2) ⊆
        ((b2HiSet (b2L X) (b2M X) (b2N X)).filter fun m ↦ m % 4 = 3 ∧ (2 * m + 1).Prime) ∪
        ((b2LoSet (b2L X) (b2M X) (b2N X)).filter fun m ↦ m % 4 = 3 ∧ (2 * m + 1).Prime) := fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
      have hq1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
      rcases Finset.mem_filter.mp hq1 with ⟨_, hqP, hq8, _⟩
      have hq2 : 2 * ((q - 1) / 2) + 1 = q := by omega
      rcases (Finset.mem_filter.mp hq).2 with hHi | hLo
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hHi, by omega, by rw [hq2]; exact hqP⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hLo, by omega, by rw [hq2]; exact hqP⟩)
    have hnat : QB2.card ≤
        ((b2HiSet (b2L X) (b2M X) (b2N X)).filter fun m ↦ m % 4 = 3 ∧ (2 * m + 1).Prime).card +
        ((b2LoSet (b2L X) (b2M X) (b2N X)).filter fun m ↦ m % 4 = 3 ∧ (2 * m + 1).Prime).card := by
      calc QB2.card = (QB2.image (fun q ↦ (q - 1) / 2)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact (Nat.cast_le.mpr hnat).trans (by push_cast; exact hB2)
  refine ⟨Qhi, ?_, fun q hq ↦ ?_⟩
  · have hcast : (Good.card : ℝ) ≤ (Qhi.card : ℝ) + (Qsmall.card : ℝ) + (Qlow.card : ℝ) +
        (Qint.card : ℝ) + (QB2.card : ℝ) := by exact_mod_cast hQ_cover
    linarith [hGood_lb, hQsmall_le, hQlow_le, hQint_le, hQB2_le,
      show (1 / 200 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 -
        (4 / 1000 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 -
        3 * ((1 / 10000 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2) =
        (7 / 10000 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 by ring,
      show (1 / 2000 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 ≤
        (7 / 10000 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 by
          have : 0 ≤ (cOdd / 4) * X / (Real.log X) ^ 2 := by positivity
          linarith [show (1 / 2000 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 =
            (1 / 2000 : ℝ) * ((cOdd / 4) * X / (Real.log X) ^ 2) by ring,
            show (7 / 10000 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 =
            (7 / 10000 : ℝ) * ((cOdd / 4) * X / (Real.log X) ^ 2) by ring]]
  · rcases Finset.mem_filter.mp hq with ⟨hqG, hq_big, hord_gtU, hnot_int, hnot_hi, hnot_lo⟩
    rcases Finset.mem_filter.mp hqG with ⟨hqSq, hcard2⟩
    rcases Finset.mem_filter.mp hqSq with ⟨hqS1, hsq⟩
    rcases Finset.mem_filter.mp hqS1 with ⟨hqI, hqP, hq8, _⟩
    have hd_dvd : factorOrder q ∣ (q - 1) / 2 := seven_order_dvd_half hqP hq8
    have hd_sq : Squarefree (factorOrder q) := hsq.squarefree_of_dvd hd_dvd
    have hd_pos : 0 < factorOrder q := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hrough : ∀ r : ℕ, r.Prime → r ∣ (q - 1) / 2 → z₀ < r := hS1_rough q hqS1
    have hd_gt1 : 1 < factorOrder q := by
      by_contra hle; have h1 : factorOrder q = 1 := by omega
      have hdvd := factorOrder_dvd.mp (show factorOrder q ∣ 1 by rw [h1])
      have : mersenne 1 = 1 := by decide
      rw [this] at hdvd; exact hqP.ne_one (Nat.eq_one_of_dvd_one hdvd)
    have h2fac : 2 ≤ (Nat.cyclotomicEval (factorOrder q) 2).primeFactors.card :=
      cyclotomicEval_two_primeFactors_ge_two hd_gt1 hd_sq (by omega)
        (fun r hr hrd ↦ (hrough r hr (hrd.trans hd_dvd)).le) hqP rfl
        (by have hpow2' : ⌊X⌋₊ + 2 < 2 ^ z₀ := hpow2; have := (Finset.mem_Icc.mp hqI).2; omega)
    -- Prove `X ^ (5001 / 10000) < factorOrder q`:
    have hord_gt5001 : X ^ (5001 / 10000 : ℝ) < (factorOrder q : ℝ) := by
      by_contra hle
      push Not at hle
      have hm_gt : X ^ (5001 / 10000 : ℝ) < (((q - 1) / 2 : ℕ) : ℝ) := by
        have h1 : X / (3 * (Real.log X) ^ 3) < (((q - 1) / 2 : ℕ) : ℝ) := by
          have h2 : 2 * (((q - 1) / 2 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast (show 2 * ((q - 1) / 2) + 1 = q by omega)
          have hX3 : 4 ≤ X / (Real.log X) ^ 3 := by
            have h1' : 4 * (Real.log X) ^ 3 ≤ X := by
              have h4 : (4 : ℝ) ≤ Real.log X := by linarith
              calc 4 * (Real.log X) ^ 3 ≤ (Real.log X) ^ (4 : ℝ) := by
                    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                      show (Real.log X) ^ 4 = Real.log X * (Real.log X) ^ 3 by ring]
                    exact mul_le_mul_of_nonneg_right h4 (by positivity)
                _ ≤ X ^ (1 / 10000 : ℝ) := hlog4
                _ ≤ X := by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 10000 : ℝ) ≤ 1)
            exact (le_div_iff₀ (by positivity)).mpr h1'
          linarith [show X / (3 * (Real.log X) ^ 3) = (1 / 3 : ℝ) * (X / (Real.log X) ^ 3) by ring]
        have h2 : X ^ (5001 / 10000 : ℝ) ≤ X / (3 * (Real.log X) ^ 3) := by
          rw [le_div_iff₀ (by positivity)]
          have h3 : 3 * (Real.log X) ^ 3 ≤ X ^ (4999 / 10000 : ℝ) := by
            have h3' : (3 : ℝ) ≤ Real.log X := by linarith
            calc 3 * (Real.log X) ^ 3 ≤ (Real.log X) ^ (4 : ℝ) := by
                  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                    show (Real.log X) ^ 4 = Real.log X * (Real.log X) ^ 3 by ring]
                  exact mul_le_mul_of_nonneg_right h3' (by positivity)
              _ ≤ X ^ (1 / 10000 : ℝ) := hlog4
              _ ≤ X ^ (4999 / 10000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
          calc X ^ (5001 / 10000 : ℝ) * (3 * (Real.log X) ^ 3)
              ≤ X ^ (5001 / 10000 : ℝ) * X ^ (4999 / 10000 : ℝ) := mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = X := by rw [← Real.rpow_add hX_pos]; norm_num
        linarith
      have hne_full : factorOrder q ≠ (q - 1) / 2 := by intro heq; rw [heq] at hle; linarith
      -- Since `factorOrder q ∣ (q-1)/2` properly and `(q-1)/2` is squarefree with `ω ≤ 2`, `(q-1)/2 = p₁ * p₂`!
      have hm_card2 : ((q - 1) / 2).primeFactors.card = 2 := by
        obtain ⟨k, hk⟩ := hd_dvd
        have hk_gt1 : 1 < k := by
          by_contra h; have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl <;> simp at hk <;> omega
        obtain ⟨r1, hr1P, hr1d⟩ := Nat.exists_prime_and_dvd hd_gt1.ne'
        obtain ⟨r2, hr2P, hr2d⟩ := Nat.exists_prime_and_dvd hk_gt1.ne'
        have hr12 : r1 ≠ r2 := fun heq ↦ hr1P.not_isUnit (hsq r1 (hk ▸ mul_dvd_mul hr1d (heq ▸ hr2d)))
        have hsub : ({r1, r2} : Finset ℕ) ⊆ ((q - 1) / 2).primeFactors := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Nat.mem_primeFactors.mpr ⟨hr1P, hk ▸ dvd_mul_of_dvd_left hr1d k, by omega⟩
          · rw [Finset.mem_singleton.mp hx']
            exact Nat.mem_primeFactors.mpr ⟨hr2P, hk ▸ dvd_mul_of_dvd_right hr2d _, by omega⟩
        have h2le : 2 ≤ ((q - 1) / 2).primeFactors.card :=
          (Finset.card_pair hr12).symm.le.trans (Finset.card_le_card hsub)
        omega
      obtain ⟨a, b, hab_ne, hpair⟩ := Finset.card_eq_two.mp hm_card2
      set p₁ := min a b; set p₂ := max a b
      have hp12 : p₁ < p₂ := by
        dsimp [p₁, p₂]; rcases lt_or_gt_of_ne hab_ne with h | h
        · simp [min_eq_left h.le, max_eq_right h.le, h]
        · simp [min_eq_right h.le, max_eq_left h.le, h]
      have hpair' : ((q - 1) / 2).primeFactors = {p₁, p₂} := by
        rw [hpair]; dsimp [p₁, p₂]; rcases le_total a b with h | h
        · simp [min_eq_left h, max_eq_right h]
        · simp [min_eq_right h, max_eq_left h, Finset.pair_comm]
      have hp₁_mem : p₁ ∈ ((q - 1) / 2).primeFactors := hpair' ▸ Finset.mem_insert_self p₁ {p₂}
      have hp₂_mem : p₂ ∈ ((q - 1) / 2).primeFactors := hpair' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂)
      have hp₁P := Nat.prime_of_mem_primeFactors hp₁_mem
      have hp₂P := Nat.prime_of_mem_primeFactors hp₂_mem
      have hm_eq : (q - 1) / 2 = p₁ * p₂ := by
        have hprod := Nat.prod_primeFactors_of_squarefree hsq
        rw [hpair', Finset.prod_pair hp12.ne] at hprod; exact hprod.symm
      have hord_mem : factorOrder q = p₁ ∨ factorOrder q = p₂ := by
        have hsub_pf : (factorOrder q).primeFactors ⊆ {p₁, p₂} := hpair' ▸ Nat.primeFactors_mono hd_dvd (by omega)
        have hne_both : (factorOrder q).primeFactors ≠ {p₁, p₂} := fun heq ↦ hne_full (by
          rw [← Nat.prod_primeFactors_of_squarefree hd_sq, heq, ← hpair', Nat.prod_primeFactors_of_squarefree hsq])
        have hcard1 : (factorOrder q).primeFactors.card = 1 := by
          have hge1 : 1 ≤ (factorOrder q).primeFactors.card :=
            Finset.card_pos.mpr ⟨Nat.minFac (factorOrder q),
              Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hd_gt1.ne', Nat.minFac_dvd _, hd_pos.ne'⟩⟩
          have hlt2 : (factorOrder q).primeFactors.card < 2 := by
            have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_pf, hne_both⟩)
            rwa [Finset.card_pair hp12.ne] at this
          omega
        obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard1
        have hr_in : r ∈ ({p₁, p₂} : Finset ℕ) := hsub_pf (hr_eq ▸ Finset.mem_singleton_self r)
        have hd_eq_r : factorOrder q = r := by
          have := Nat.prod_primeFactors_of_squarefree hd_sq
          rw [hr_eq, Finset.prod_singleton] at this; exact this.symm
        rcases Finset.mem_insert.mp hr_in with rfl | h2
        · exact Or.inl hd_eq_r
        · rw [Finset.mem_singleton.mp h2] at hd_eq_r; exact Or.inr hd_eq_r
      have hp₁_ge_L : b2L X ≤ p₁ := by
        rcases hord_mem with h1 | h2
        · have hU_ge_L : b2L X ≤ Uord := Nat.floor_mono (div_le_self (by positivity)
            (by have h1 : (1 : ℝ) ≤ (Real.log X) ^ 3 := one_le_pow₀ (by linarith); linarith))
          omega
        · have hp₂_le : (p₂ : ℝ) ≤ X ^ (5001 / 10000 : ℝ) := h2 ▸ hle
          have hm_ge : X / (3 * (Real.log X) ^ 3) ≤ (p₁ : ℝ) * (p₂ : ℝ) := by
            have h1' : X / (3 * (Real.log X) ^ 3) < (((q - 1) / 2 : ℕ) : ℝ) := by
              have h2' : 2 * (((q - 1) / 2 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast (show 2 * ((q - 1) / 2) + 1 = q by omega)
              have hX3 : 4 ≤ X / (Real.log X) ^ 3 := by
                have h1'' : 4 * (Real.log X) ^ 3 ≤ X := by
                  have h4 : (4 : ℝ) ≤ Real.log X := by linarith
                  calc 4 * (Real.log X) ^ 3 ≤ (Real.log X) ^ (4 : ℝ) := by
                        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                          show (Real.log X) ^ 4 = Real.log X * (Real.log X) ^ 3 by ring]
                        exact mul_le_mul_of_nonneg_right h4 (by positivity)
                    _ ≤ X ^ (1 / 10000 : ℝ) := hlog4
                    _ ≤ X := by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 10000 : ℝ) ≤ 1)
                exact (le_div_iff₀ (by positivity)).mpr h1''
              linarith [show X / (3 * (Real.log X) ^ 3) = (1 / 3 : ℝ) * (X / (Real.log X) ^ 3) by ring]
            rw [hm_eq] at h1'; exact_mod_cast h1'.le
          have hp₁_ge : X ^ (4999 / 10000 : ℝ) / (8 * (Real.log X) ^ 3) ≤ (p₁ : ℝ) := by
            have hXsplit : X = X ^ (4999 / 10000 : ℝ) * X ^ (5001 / 10000 : ℝ) := by
              rw [← Real.rpow_add hX_pos]; norm_num
            have h1' : X / (3 * (Real.log X) ^ 3) / X ^ (5001 / 10000 : ℝ) ≤ (p₁ : ℝ) := by
              rw [div_le_iff₀ (by positivity)]
              exact hm_ge.trans (mul_le_mul_of_nonneg_left hp₂_le (Nat.cast_nonneg p₁))
            have h2' : X / (3 * (Real.log X) ^ 3) / X ^ (5001 / 10000 : ℝ) =
                X ^ (4999 / 10000 : ℝ) / (3 * (Real.log X) ^ 3) := by
              field_simp [show X ^ (5001 / 10000 : ℝ) ≠ 0 by positivity, hlogX_pos.ne']
              exact hXsplit.trans (mul_comm _ _)
            rw [h2'] at h1'
            exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (by linarith [pow_nonneg hlogX_pos.le 3])).trans h1'
          exact (Nat.floor_le (by positivity)).trans hp₁_ge |> Nat.cast_le.mp
      have hm_le_N : p₁ * p₂ ≤ b2N X := by
        rw [← hm_eq]; exact Nat.le_floor (by
          have hq_le : (q : ℝ) ≤ X := (Nat.cast_le.mpr (Finset.mem_Icc.mp hqI).2).trans (Nat.floor_le hX_pos.le)
          have h2' : 2 * (((q - 1) / 2 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast (show 2 * ((q - 1) / 2) + 1 = q by omega)
          linarith)
      have hM_sq : b2N X < (b2M X + 1) ^ 2 := by
        have hlt : Real.sqrt ((X - 1) / 2) < (b2M X : ℝ) + 1 := Nat.lt_floor_add_one _
        have hsq' := pow_lt_pow_left₀ hlt (by positivity) (by decide : 2 ≠ 0)
        rw [Real.sq_sqrt (by linarith)] at hsq'
        have hNle : (b2N X : ℝ) ≤ (X - 1) / 2 := Nat.floor_le (by linarith)
        have : (b2N X : ℝ) < ((b2M X + 1 : ℕ) : ℝ) ^ 2 := by push_cast; linarith
        exact_mod_cast this
      rcases b2_semiprime_mem_union hp₁P hp₂P hp₁_ge_L hp12 hm_le_N hM_sq with hHi | hLo
      · exact hnot_hi (hm_eq ▸ hHi)
      · exact hnot_lo (hm_eq ▸ hLo)
    exact ⟨hqI, hqP, hq8, hsq, hcard2, hrough, hd_dvd, hord_gt5001, hnot_int, h2fac⟩

/-- **Index two alternative (`chen_index2_artin_or_mersenne_composite_5001`)**:
unconditionally (standard Lean axioms only), there exists `c > 0` such that for EVERY
sufficiently large `X`:
- **Either** at least `c * X / (Real.log X) ^ 2` primes `q ≤ X` (`q ≡ 7 (mod 8)`) satisfy
  `factorOrder q = (q - 1) / 2`,
- **Or** at least `c * X ^ (5001 / 10000) / (Real.log X) ^ 2` distinct **prime** exponents
  `X ^ (5001 / 10000) < p ≤ X` produce **composite Mersenne numbers**
  `2 ≤ (mersenne p).primeFactors.card`. -/
theorem chen_index2_artin_or_mersenne_composite_5001 :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in Filter.atTop,
      c * X / (Real.log X) ^ 2 ≤
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
          q.Prime ∧ q % 8 = 7 ∧ factorOrder q = (q - 1) / 2).card : ℝ) ∨
      c * X ^ (5001 / 10000 : ℝ) / (Real.log X) ^ 2 ≤
        (((Finset.Icc 1 ⌊X⌋₊).filter fun p : ℕ ↦
          p.Prime ∧ X ^ (5001 / 10000 : ℝ) < (p : ℝ) ∧
            2 ≤ (mersenne p).primeFactors.card).card : ℝ) := by
  obtain ⟨c, hc, hHi⟩ := chen_high_order_mod8_supply
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [hHi, eventually_ge_atTop (Real.exp 64)] with X hG hXexp
  obtain ⟨Qhi, hQcard, hQprop⟩ := hG
  have hX_pos : 0 < X := (Real.exp_pos 64).trans_le hXexp
  let Qfull := Qhi.filter fun q ↦ factorOrder q = (q - 1) / 2
  let Qprop := Qhi.filter fun q ↦ factorOrder q ≠ (q - 1) / 2
  have hpart : (Qhi.card : ℝ) = (Qfull.card : ℝ) + (Qprop.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Qhi)
      (p := fun q ↦ factorOrder q = (q - 1) / 2)).symm
  by_cases hbranch : (c / 2) * X / (Real.log X) ^ 2 ≤ (Qfull.card : ℝ)
  · left
    have hsub : Qfull ⊆ (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
        q.Prime ∧ q % 8 = 7 ∧ factorOrder q = (q - 1) / 2 := fun q hq ↦ by
      have ⟨hqI, hqP, hq8, _, _, _, _, _, _, _⟩ := hQprop q (Finset.mem_filter.mp hq).1
      exact Finset.mem_filter.mpr ⟨hqI, hqP, hq8, (Finset.mem_filter.mp hq).2⟩
    exact hbranch.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
  · right
    have hQprop_lb : (c / 2) * X / (Real.log X) ^ 2 ≤ (Qprop.card : ℝ) := by
      linarith [show (c / 2) * X / (Real.log X) ^ 2 + (c / 2) * X / (Real.log X) ^ 2 =
        c * X / (Real.log X) ^ 2 by ring]
    let Mprop := Qprop.image factorOrder
    have hMprop_lb : (c / 2) * X ^ (5001 / 10000 : ℝ) / (Real.log X) ^ 2 ≤ (Mprop.card : ℝ) := by
      have hpartM : (Qprop.card : ℝ) = ∑ m ∈ Mprop, ((Qprop.filter fun q ↦ factorOrder q = m).card : ℝ) := by
        exact_mod_cast Finset.card_eq_sum_card_image factorOrder Qprop
      have hfib : ∀ m ∈ Mprop, ((Qprop.filter fun q ↦ factorOrder q = m).card : ℝ) ≤ X ^ (4999 / 10000 : ℝ) := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨q₀, hq₀, rfl⟩
        have ⟨_, hq₀P, hq₀8, _, _, _, hd₀, hgt₀, _, _⟩ := hQprop q₀ (Finset.mem_filter.mp hq₀).1
        have hm_pos : 1 ≤ factorOrder q₀ := Nat.pos_of_dvd_of_pos hd₀ (by omega)
        have hsub : Qprop.filter (fun q ↦ factorOrder q = factorOrder q₀) ⊆
            (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦ 2 ≤ q ∧ factorOrder q₀ ∣ q - 1 := fun q hq ↦ by
          have ⟨hqI, hqP, hq8, _, _, _, _, _, _, _⟩ := hQprop q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
          have hfeq := (Finset.mem_filter.mp hq).2
          exact Finset.mem_filter.mpr ⟨hqI, hqP.two_le, hfeq ▸ factorOrder_dvd_predecessor hqP (Nat.odd_iff.mpr (by omega))⟩
        calc ((Qprop.filter fun q ↦ factorOrder q = factorOrder q₀).card : ℝ)
            ≤ ((⌊X⌋₊ / factorOrder q₀ : ℕ) : ℝ) :=
              Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (card_dvd_sub_one_le hm_pos ⌊X⌋₊))
          _ ≤ X / (factorOrder q₀ : ℝ) := Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hX_pos.le) (by positivity))
          _ ≤ X / X ^ (5001 / 10000 : ℝ) := div_le_div_of_nonneg_left hX_pos.le (by positivity) hgt₀.le
          _ = X ^ (4999 / 10000 : ℝ) := by rw [div_eq_iff (by positivity), ← Real.rpow_add hX_pos]; norm_num
      have hsum : (Qprop.card : ℝ) ≤ (Mprop.card : ℝ) * X ^ (4999 / 10000 : ℝ) := by
        rw [hpartM]; exact (Finset.sum_le_sum hfib).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      have hdiv : (Qprop.card : ℝ) / X ^ (4999 / 10000 : ℝ) ≤ (Mprop.card : ℝ) :=
        (div_le_iff₀ (by positivity)).mpr hsum
      have hpow_eq : ((c / 2) * X / (Real.log X) ^ 2) / X ^ (4999 / 10000 : ℝ) =
          (c / 2) * X ^ (5001 / 10000 : ℝ) / (Real.log X) ^ 2 := by
        have hXsplit : X = X ^ (5001 / 10000 : ℝ) * X ^ (4999 / 10000 : ℝ) := by
          rw [← Real.rpow_add hX_pos]; norm_num
        have hlogX : 64 ≤ Real.log X := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 64) hXexp
        have hlog_ne : (Real.log X) ^ 2 ≠ 0 := by positivity
        have h4999_ne : X ^ (4999 / 10000 : ℝ) ≠ 0 := by positivity
        field_simp [hlog_ne, h4999_ne]
        rw [mul_comm, ← hXsplit]
      exact hpow_eq ▸ (div_le_div_of_nonneg_right hQprop_lb (by positivity)).trans hdiv
    have hsub_P : Mprop ⊆ (Finset.Icc 1 ⌊X⌋₊).filter fun p : ℕ ↦
        p.Prime ∧ X ^ (5001 / 10000 : ℝ) < (p : ℝ) ∧ 2 ≤ (mersenne p).primeFactors.card := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      rcases Finset.mem_filter.mp hq with ⟨hqG, hne_full⟩
      have ⟨hqI, hqP, hq8, hsq, hcard2, _, hd_dvd, hgt, _, h2fac⟩ := hQprop q hqG
      have hd_pos : 0 < factorOrder q := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      have hd_gt1 : 1 < factorOrder q := by
        have : (1 : ℝ) < X ^ (5001 / 10000 : ℝ) := by
          rw [Real.rpow_def_of_pos hX_pos]; exact Real.one_lt_exp_iff.mpr (by
            have : 64 ≤ Real.log X := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 64) hXexp
            linarith)
        exact_mod_cast (lt_trans this hgt)
      -- Proper squarefree divisor of a number with `ω ≤ 2` is prime:
      have hp_prime : (factorOrder q).Prime := by
        obtain ⟨k, hk⟩ := hd_dvd
        have hk_gt1 : 1 < k := by
          by_contra h; have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl <;> simp at hk <;> omega
        obtain ⟨r, hrP, hrk⟩ := Nat.exists_prime_and_dvd hk_gt1.ne'
        have hr_ndvd : ¬ r ∣ factorOrder q := fun hrd ↦ hrP.not_isUnit (hsq r (hk ▸ mul_dvd_mul hrd hrk))
        have hssub : (factorOrder q).primeFactors ⊂ ((q - 1) / 2).primeFactors :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Nat.primeFactors_mono (hk ▸ dvd_mul_right _ _) (by omega), fun heq ↦ by
            have hrm : r ∈ ((q - 1) / 2).primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hrP, hk ▸ dvd_mul_of_dvd_right hrk _, by omega⟩
            rw [← heq] at hrm; exact hr_ndvd (Nat.dvd_of_mem_primeFactors hrm)⟩
        have hlt2 := Finset.card_lt_card hssub
        have hcard1 : (factorOrder q).primeFactors.card = 1 := by
          have hge1 : 1 ≤ (factorOrder q).primeFactors.card :=
            Finset.card_pos.mpr ⟨Nat.minFac (factorOrder q),
              Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hd_gt1.ne', Nat.minFac_dvd _, hd_pos.ne'⟩⟩
          omega
        obtain ⟨r0, hr0_eq⟩ := Finset.card_eq_one.mp hcard1
        have hr0P := Nat.prime_of_mem_primeFactors (hr0_eq ▸ Finset.mem_singleton_self r0)
        have hd_sq := hsq.squarefree_of_dvd (hk ▸ dvd_mul_right _ _)
        have heq_r0 : factorOrder q = r0 := by
          have := Nat.prod_primeFactors_of_squarefree hd_sq
          rw [hr0_eq, Finset.prod_singleton] at this; exact this.symm
        exact heq_r0 ▸ hr0P
      have hmer_eq : Nat.cyclotomicEval (factorOrder q) 2 = mersenne (factorOrder q) :=
        cyclotomic_mersenne_prime hp_prime
      have hle_X : factorOrder q ≤ ⌊X⌋₊ :=
        (Nat.le_of_dvd (by omega) hd_dvd).trans ((by omega : (q - 1) / 2 ≤ q).trans (Finset.mem_Icc.mp hqI).2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hle_X⟩, hp_prime, hgt, hmer_eq ▸ h2fac⟩
    exact hMprop_lb.trans (Nat.cast_le.mpr (Finset.card_le_card hsub_P))

/-- **Theorem 2, odd indices (`chen_cyclotomic_p2_gt_sqrt`)**:
unconditionally (standard Lean axioms only), there exists `c > 0` such that eventually for
large `X`, at least `c * X ^ (5001 / 10000) / (Real.log X) ^ 2` distinct normalized cyclotomic
values `primitiveValue m` with `0 < m < X`, `Odd m`, `Squarefree m`, `m.primeFactors.card ≤ 2`,
and `X ^ (5001 / 10000) < m` satisfy `2 ≤ (primitiveValue m).primeFactors.card`. -/
theorem chen_cyclotomic_p2_gt_sqrt :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in Filter.atTop,
      c * X ^ (5001 / 10000 : ℝ) / (Real.log X) ^ 2 ≤
        (((((Finset.range ⌈X⌉₊).filter fun m : ℕ ↦
          0 < m ∧ Odd m ∧ Squarefree m ∧ m.primeFactors.card ≤ 2 ∧
            X ^ (5001 / 10000 : ℝ) < (m : ℝ)).image
          primitiveValue).filter fun v : ℕ ↦ 2 ≤ v.primeFactors.card).card : ℝ) := by
  obtain ⟨c, hc, hHi⟩ := chen_high_order_mod8_supply
  refine ⟨c, hc, ?_⟩
  filter_upwards [hHi, eventually_ge_atTop (Real.exp 64)] with X hG hXexp
  obtain ⟨Qhi, hQcard, hQprop⟩ := hG
  have hX_pos : 0 < X := (Real.exp_pos 64).trans_le hXexp
  let Mhi := Qhi.image factorOrder
  have hMhi_lb : c * X ^ (5001 / 10000 : ℝ) / (Real.log X) ^ 2 ≤ (Mhi.card : ℝ) := by
    have hpart : (Qhi.card : ℝ) = ∑ m ∈ Mhi, ((Qhi.filter fun q ↦ factorOrder q = m).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_image factorOrder Qhi
    have hfib : ∀ m ∈ Mhi, ((Qhi.filter fun q ↦ factorOrder q = m).card : ℝ) ≤ X ^ (4999 / 10000 : ℝ) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨q₀, hq₀, rfl⟩
      have ⟨_, hq₀P, hq₀8, _, _, _, hd₀, hgt₀, _, _⟩ := hQprop q₀ hq₀
      have hm_pos : 1 ≤ factorOrder q₀ := Nat.pos_of_dvd_of_pos hd₀ (by omega)
      have hsub : Qhi.filter (fun q ↦ factorOrder q = factorOrder q₀) ⊆
          (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦ 2 ≤ q ∧ factorOrder q₀ ∣ q - 1 := fun q hq ↦ by
        have ⟨hqI, hqP, hq8, _, _, _, _, _, _, _⟩ := hQprop q (Finset.mem_filter.mp hq).1
        have hfeq := (Finset.mem_filter.mp hq).2
        exact Finset.mem_filter.mpr ⟨hqI, hqP.two_le, hfeq ▸ factorOrder_dvd_predecessor hqP (Nat.odd_iff.mpr (by omega))⟩
      calc ((Qhi.filter fun q ↦ factorOrder q = factorOrder q₀).card : ℝ)
          ≤ ((⌊X⌋₊ / factorOrder q₀ : ℕ) : ℝ) :=
            Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (card_dvd_sub_one_le hm_pos ⌊X⌋₊))
        _ ≤ X / (factorOrder q₀ : ℝ) := Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hX_pos.le) (by positivity))
        _ ≤ X / X ^ (5001 / 10000 : ℝ) := div_le_div_of_nonneg_left hX_pos.le (by positivity) hgt₀.le
        _ = X ^ (4999 / 10000 : ℝ) := by rw [div_eq_iff (by positivity), ← Real.rpow_add hX_pos]; norm_num
    have hsum : (Qhi.card : ℝ) ≤ (Mhi.card : ℝ) * X ^ (4999 / 10000 : ℝ) := by
      rw [hpart]; exact (Finset.sum_le_sum hfib).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hdiv : (Qhi.card : ℝ) / X ^ (4999 / 10000 : ℝ) ≤ (Mhi.card : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr hsum
    have hpow_eq : (c * X / (Real.log X) ^ 2) / X ^ (4999 / 10000 : ℝ) =
        c * X ^ (5001 / 10000 : ℝ) / (Real.log X) ^ 2 := by
      have hXsplit : X = X ^ (5001 / 10000 : ℝ) * X ^ (4999 / 10000 : ℝ) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      have hlogX : 64 ≤ Real.log X := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 64) hXexp
      have hlog_ne : (Real.log X) ^ 2 ≠ 0 := by positivity
      have h4999_ne : X ^ (4999 / 10000 : ℝ) ≠ 0 := by positivity
      field_simp [hlog_ne, h4999_ne]
      rw [mul_comm, ← hXsplit]
    exact hpow_eq ▸ (div_le_div_of_nonneg_right hQcard (by positivity)).trans hdiv
  have hinj_pv : Set.InjOn primitiveValue (Mhi : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hm₁) with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hm₂) with ⟨q₂, hq₂, rfl⟩
    have ⟨_, hq₁P, hq₁8, _, _, _, hd₁, _, hi₁, _⟩ := hQprop q₁ hq₁
    have ⟨_, hq₂P, hq₂8, _, _, _, hd₂, _, hi₂, _⟩ := hQprop q₂ hq₂
    exact order_eq_of_primitiveValue_eq (Nat.pos_of_dvd_of_pos hd₁ (by omega))
      (Nat.pos_of_dvd_of_pos hd₂ (by omega)) hq₁P hq₂P rfl rfl hi₁ hi₂ heq
  have hmaps_pv : Mhi.image primitiveValue ⊆
      (((Finset.range ⌈X⌉₊).filter fun m : ℕ ↦
        0 < m ∧ Odd m ∧ Squarefree m ∧ m.primeFactors.card ≤ 2 ∧
          X ^ (5001 / 10000 : ℝ) < (m : ℝ)).image primitiveValue).filter
        fun v : ℕ ↦ 2 ≤ v.primeFactors.card := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
    rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
    have ⟨hqI, hqP, hq8, hsq, hcard2, _, hd_dvd, hgt, hnot_int, h2fac⟩ := hQprop q hq
    have hd_pos : 0 < factorOrder q := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hd_le_m : factorOrder q ≤ (q - 1) / 2 := Nat.le_of_dvd (by omega) hd_dvd
    have hd_lt_ceil : factorOrder q < ⌈X⌉₊ := by
      have hq_le : (q : ℝ) ≤ X := (Nat.cast_le.mpr (Finset.mem_Icc.mp hqI).2).trans (Nat.floor_le hX_pos.le)
      have : (factorOrder q : ℝ) < (q : ℝ) := Nat.cast_lt.mpr (by omega)
      exact Nat.lt_ceil.mpr (by linarith)
    have hd_odd : Odd (factorOrder q) := (Nat.odd_iff.mpr (by omega : ((q - 1) / 2) % 2 = 1)).of_dvd_nat hd_dvd
    have hd_card2 : (factorOrder q).primeFactors.card ≤ 2 :=
      (Finset.card_le_card (Nat.primeFactors_mono hd_dvd (by omega))).trans hcard2
    have hpf_pv : 2 ≤ (primitiveValue (factorOrder q)).primeFactors.card := by
      rw [primitiveValue_eq_cyclotomicEval_of_not_intrinsic hnot_int]; exact h2fac
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨factorOrder q, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hd_lt_ceil, hd_pos, hd_odd, hsq.squarefree_of_dvd hd_dvd, hd_card2, hgt⟩,
      rfl⟩, hpf_pv⟩
  exact hMhi_lb.trans (by exact_mod_cast (Finset.card_image_of_injOn hinj_pv).symm.le.trans (Finset.card_le_card hmaps_pv))

/-- Extracted Step 1 for `chen_high_order_mod32_supply`: quantitative `(1/200) * (cOdd/16)` lower
bound on squarefree `ω((q - 1)/4) ≤ 2` Chen primes `q ≡ 5 (mod 32)`. -/
private lemma chen_good_supply_mod32 :
    ∀ᶠ X : ℝ in Filter.atTop,
      let z₀ := ⌊((X + 1) / 2) ^ (1 / 8 : ℝ)⌋₊
      let S1 := (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
        q.Prime ∧ q % 32 = 5 ∧ Nat.Coprime ((q - 1) / 4) (oddProd z₀)
      let Sq := S1.filter fun q ↦ Squarefree ((q - 1) / 4)
      let Good := Sq.filter fun q ↦ ((q - 1) / 4).primeFactors.card ≤ 2
      (1 / 200 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 ≤ (Good.card : ℝ) := by
  have hc := cOdd_pos
  have hlog2_pow8 : Tendsto (fun X : ℝ ↦ (Real.log X) ^ 2 / X ^ (1 / 8 : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero
    refine h.congr' ?_; filter_upwards [eventually_gt_atTop (1 : ℝ)] with X _; simp
  filter_upwards [
    chen_term1_lower_mod32 (ε := 1 / 1000) (by norm_num),
    chen_term2_upper_mod32 (ε := 1 / 1000) (by norm_num),
    chen_term3_upper_mod32 (ε := 1 / 1000) (by norm_num),
    eventually_ge_atTop (Real.exp (max 64 (10 ^ 5 / cOdd))),
    hlog2_pow8.eventually (eventually_lt_nhds (by positivity : 0 < (1 / 10000 : ℝ) * (cOdd / 16) / 32))] with
      X hT1 hT2 hT3 hXexp hdec8
  intro z₀ S1 Sq Good
  set Y : ℝ := (X + 1) / 2
  set y₀ : ℕ := ⌊Y ^ (1 / 3 : ℝ)⌋₊
  set N : ℕ := ⌊(X - 1) / 4⌋₊
  have hlogX_max : max 64 (10 ^ 5 / cOdd) ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hXexp
  have hlogX : 64 ≤ Real.log X := (le_max_left _ _).trans hlogX_max
  have hlogX_pos : 0 < Real.log X := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXexp
  have hX1 : 1 ≤ X := le_trans (Real.one_le_exp (by positivity)) hXexp
  have hY_pos : 0 < Y := by dsimp [Y]; linarith
  have hY_ge_half : X / 2 ≤ Y := by dsimp [Y]; linarith
  have hz₀_r : X ^ (1 / 8 : ℝ) / 4 ≤ (z₀ : ℝ) := by
    have hY_pow : X ^ (1 / 8 : ℝ) / 2 ≤ Y ^ (1 / 8 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hY_ge_half (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [Real.div_rpow hX_pos.le (by norm_num)] at h1
      have h218 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 8 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at this
      exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) (by positivity) h218).trans h1
    have h4 : (4 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]
      have h22 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
      rw [← Real.exp_nat_mul] at h22; norm_num at h22
      linarith [Real.exp_le_exp.mpr (by linarith : (2 : ℝ) ≤ Real.log X * (1 / 8))]
    linarith [Nat.lt_floor_add_one (Y ^ (1 / 8 : ℝ))]
  have hz₀_ge10 : 10 ≤ z₀ := by
    have h40 : (40 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]
      have h26 : (64 : ℝ) ≤ (Real.exp 1) ^ 6 := by
        have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 6
        linarith [show (2 : ℝ) ^ 6 = 64 by norm_num]
      rw [← Real.exp_nat_mul] at h26; norm_num at h26
      linarith [Real.exp_le_exp.mpr (by linarith : (6 : ℝ) ≤ Real.log X * (1 / 8))]
    exact_mod_cast (by linarith : (10 : ℝ) ≤ (z₀ : ℝ))
  let NonSq := S1.filter fun q ↦ ¬ Squarefree ((q - 1) / 4)
  let SqBig := Sq.filter fun q ↦ 3 ≤ ((q - 1) / 4).primeFactors.card
  have hS1_rough : ∀ q ∈ S1, ∀ r : ℕ, r.Prime → r ∣ (q - 1) / 4 → z₀ < r := fun q hq r hr hrd ↦ by
    rcases Finset.mem_filter.mp hq with ⟨_, _, hq32, hcop⟩
    have hr_odd : Odd r := (Nat.odd_iff.mpr (by omega : ((q - 1) / 4) % 2 = 1)).of_dvd_nat hrd
    have hr3 : 3 ≤ r := by have := hr.two_le; have := Nat.odd_iff.mp hr_odd; omega
    by_contra hle
    have hr_dvd_prod : r ∣ oddProd z₀ :=
      Nat.dvd_of_mem_primeFactors (mem_primeFactors_oddProd.mpr ⟨hr, hr3, by omega⟩)
    exact hr.ne_one (Nat.eq_one_of_dvd_coprimes hcop hrd hr_dvd_prod)
  have hpart1 : (S1.card : ℝ) = (NonSq.card : ℝ) + (Sq.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := S1) (p := fun q ↦ Squarefree ((q - 1) / 4))
    have h1 : (S1.filter fun q ↦ ¬ Squarefree ((q - 1) / 4)) = NonSq := rfl
    rw [h1] at h; exact_mod_cast (by linarith : S1.card = NonSq.card + Sq.card)
  have hpart2 : (Sq.card : ℝ) = (Good.card : ℝ) + (SqBig.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := Sq)
      (p := fun q ↦ ((q - 1) / 4).primeFactors.card ≤ 2)
    have h1 : Sq.filter (fun q ↦ ¬ ((q - 1) / 4).primeFactors.card ≤ 2) = SqBig := by
      ext q; simp only [SqBig, Finset.mem_filter]
      constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨ha, by omega⟩
    rw [h1] at h; exact_mod_cast h.symm
  have hGood_lb : (1 / 200 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 ≤ (Good.card : ℝ) := by
    have hNonSq_le : (NonSq.card : ℝ) ≤ (1 / 1000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 := by
      have hsub : NonSq ⊆ (Finset.Icc (z₀ + 1) ⌊X⌋₊).biUnion fun p ↦
          (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦ 2 ≤ q ∧ p ^ 2 ∣ q - 1 := fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqS1, hnsq⟩
        rcases Finset.mem_filter.mp hqS1 with ⟨hqI, hqP, hq32, _⟩
        have hm_pos : 0 < (q - 1) / 4 := by omega
        have hnot_all : ¬ ∀ p : ℕ, p.Prime → ¬ p * p ∣ (q - 1) / 4 := fun hall ↦
          hnsq (Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpp ↦ hall p hp hpp)
        push Not at hnot_all
        obtain ⟨p, hpP, hpp⟩ := hnot_all
        have hp_gt : z₀ < p := hS1_rough q hqS1 p hpP ((dvd_mul_right p p).trans hpp)
        have hp_le : p ≤ ⌊X⌋₊ := by
          have h1 : p ≤ (q - 1) / 4 := Nat.le_of_dvd hm_pos ((dvd_mul_right p p).trans hpp)
          have h2 : q ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hqI).2; omega
        refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨by omega, hp_le⟩,
          Finset.mem_filter.mpr ⟨hqI, hqP.two_le, ?_⟩⟩
        have hpp' : p ^ 2 ∣ (q - 1) / 4 := by rwa [sq]
        exact (show 4 * ((q - 1) / 4) = q - 1 by omega) ▸ dvd_mul_of_dvd_right hpp' 4
      have h1 : (NonSq.card : ℝ) ≤ 4 * X / X ^ (1 / 8 : ℝ) := by
        calc (NonSq.card : ℝ) ≤ ∑ p ∈ Finset.Icc (z₀ + 1) ⌊X⌋₊, X / ((p : ℝ) ^ 2) := by
              calc (NonSq.card : ℝ) ≤ (((Finset.Icc (z₀ + 1) ⌊X⌋₊).biUnion fun p ↦
                      (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦ 2 ≤ q ∧ p ^ 2 ∣ q - 1).card : ℝ) :=
                    Nat.cast_le.mpr (Finset.card_le_card hsub)
                _ ≤ ∑ p ∈ Finset.Icc (z₀ + 1) ⌊X⌋₊,
                      (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦ 2 ≤ q ∧ p ^ 2 ∣ q - 1).card : ℝ) := by
                    exact_mod_cast Finset.card_biUnion_le
                _ ≤ _ := Finset.sum_le_sum fun p hp ↦ by
                    have hp_pos : 1 ≤ p := by have := (Finset.mem_Icc.mp hp).1; omega
                    calc _ ≤ ((⌊X⌋₊ / p ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr (card_dvd_sub_one_le (Nat.pow_pos hp_pos) ⌊X⌋₊)
                      _ ≤ (⌊X⌋₊ : ℝ) / ((p ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
                      _ ≤ X / ((p : ℝ) ^ 2) := by push_cast; exact div_le_div_of_nonneg_right (Nat.floor_le hX_pos.le) (by positivity)
          _ = X * ∑ p ∈ Finset.Icc (z₀ + 1) ⌊X⌋₊, 1 / ((p : ℝ) ^ 2) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ X * (1 / (z₀ : ℝ)) := mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le (by omega)) hX_pos.le
          _ ≤ 4 * X / X ^ (1 / 8 : ℝ) := by
              rw [mul_one_div]
              have h := div_le_div_of_nonneg_left hX_pos.le (by positivity) hz₀_r
              linarith [show X / (X ^ (1 / 8 : ℝ) / 4) = 4 * X / X ^ (1 / 8 : ℝ) by ring]
      have h2 := (div_lt_iff₀ (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ))).mp hdec8
      refine h1.trans ?_
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ)) (by positivity)]
      have h3 := mul_le_mul_of_nonneg_left h2.le (show 0 ≤ 4 * X by positivity)
      linarith [show 4 * X * ((1 / 10000 : ℝ) * (cOdd / 16) / 32 * X ^ (1 / 8 : ℝ)) =
        (1 / 80000 : ℝ) * (cOdd / 16) * X * X ^ (1 / 8 : ℝ) by ring,
        show (0 : ℝ) ≤ (cOdd / 16) * X * X ^ (1 / 8 : ℝ) by positivity]
    have hSqBig_le : (SqBig.card : ℝ) ≤
        (1 / 2 : ℝ) * (∑ p ∈ (Finset.Ioc z₀ y₀).filter Nat.Prime,
          (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
            q.Prime ∧ q % 32 = 5 ∧ p ∣ (q - 1) / 4 ∧ Nat.Coprime ((q - 1) / 4) (oddProd z₀)).card : ℝ)) +
        (1 / 2 : ℝ) * (((chenTripleSet z₀ y₀ N).filter fun n ↦ n % 8 = 1 ∧ (4 * n + 1).Prime).card : ℝ) := by
      have hpt : ∀ q ∈ SqBig, (1 : ℝ) ≤
          (1 / 2 : ℝ) * (((Finset.Ioc z₀ y₀).filter fun p : ℕ ↦ p.Prime ∧ p ∣ (q - 1) / 4).card : ℝ) +
          (1 / 2 : ℝ) * (if (q - 1) / 4 ∈ chenTripleSet z₀ y₀ N then 1 else 0) := fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqSq, h3⟩
        rcases Finset.mem_filter.mp hqSq with ⟨hq1, hsq⟩
        rcases Finset.mem_filter.mp hq1 with ⟨hqI, hqP, hq32, _⟩
        have hq_le : (q : ℝ) ≤ X := (Nat.cast_le.mpr (Finset.mem_Icc.mp hqI).2).trans (Nat.floor_le hX_pos.le)
        have hn_le : (q - 1) / 4 ≤ N := Nat.le_floor <| by
          have hcast : ((4 * ((q - 1) / 4) + 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (by omega)
          push_cast at hcast; linarith
        have hcube : (q - 1) / 4 < (y₀ + 1) ^ 3 := by
          have hy : Y ^ (1 / 3 : ℝ) < (y₀ : ℝ) + 1 := Nat.lt_floor_add_one _
          have hpow : Y < ((y₀ : ℝ) + 1) ^ 3 := by
            have h1 := pow_lt_pow_left₀ hy (by positivity) (by decide : 3 ≠ 0)
            rwa [← Real.rpow_natCast (Y ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hY_pos.le,
              show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one] at h1
          have hn_lt : (((q - 1) / 4 : ℕ) : ℝ) < ((y₀ + 1 : ℕ) : ℝ) ^ 3 := by
            have hcast : ((4 * ((q - 1) / 4) + 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (by omega)
            push_cast at hcast ⊢; dsimp [Y] at hpow; linarith
          exact_mod_cast hn_lt
        exact chen_weight_of_three_primeFactors (by omega) hn_le hsq (hS1_rough q hq1) hcube h3
      have hsum1 := Finset.sum_le_sum hpt
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum] at hsum1
      have hp2 : (∑ q ∈ SqBig, (((Finset.Ioc z₀ y₀).filter fun p : ℕ ↦ p.Prime ∧ p ∣ (q - 1) / 4).card : ℝ)) ≤
          ∑ p ∈ (Finset.Ioc z₀ y₀).filter Nat.Prime,
            (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
              q.Prime ∧ q % 32 = 5 ∧ p ∣ (q - 1) / 4 ∧ Nat.Coprime ((q - 1) / 4) (oddProd z₀)).card : ℝ) := by
        have hrew : ∀ q ∈ SqBig,
            (((Finset.Ioc z₀ y₀).filter fun p : ℕ ↦ p.Prime ∧ p ∣ (q - 1) / 4).card : ℝ) =
              ∑ p ∈ (Finset.Ioc z₀ y₀).filter Nat.Prime, if p ∣ (q - 1) / 4 then (1 : ℝ) else 0 := fun q _ ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext p; simp only [Finset.mem_filter]; tauto
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        refine Nat.cast_le.mpr (Finset.card_le_card fun q hq ↦ ?_)
        rcases Finset.mem_filter.mp hq with ⟨hqSq, hpd⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hqSq).1).1 with ⟨hqI, hqP, hq32, hcop⟩
        exact Finset.mem_filter.mpr ⟨hqI, hqP, hq32, hpd, hcop⟩
      have hp3 : (∑ q ∈ SqBig, if (q - 1) / 4 ∈ chenTripleSet z₀ y₀ N then (1 : ℝ) else 0) ≤
          (((chenTripleSet z₀ y₀ N).filter fun n ↦ n % 8 = 1 ∧ (4 * n + 1).Prime).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        let S3 := SqBig.filter fun q ↦ (q - 1) / 4 ∈ chenTripleSet z₀ y₀ N
        have hinj : Set.InjOn (fun q ↦ (q - 1) / 4) (S3 : Set ℕ) := fun a ha b hb hab ↦ by
          have ha1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).1).1
          have hb1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).1).1
          have ha32 := (Finset.mem_filter.mp ha1).2.2.1
          have hb32 := (Finset.mem_filter.mp hb1).2.2.1
          dsimp at hab; omega
        have hsub : S3.image (fun q ↦ (q - 1) / 4) ⊆
            (chenTripleSet z₀ y₀ N).filter fun n ↦ n % 8 = 1 ∧ (4 * n + 1).Prime := fun n hn ↦ by
          rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
          rcases Finset.mem_filter.mp hq with ⟨hqSq, htri⟩
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hqSq).1).1 with ⟨_, hqP, hq32, _⟩
          exact Finset.mem_filter.mpr ⟨htri, by omega, by rwa [show 4 * ((q - 1) / 4) + 1 = q by omega]⟩
        exact_mod_cast (Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card hsub)
      linarith
    have hmargin : (1 / 200 : ℝ) ≤
        (8 * (1 - d4_bar) - 1 / 1000) -
        (1 / 2) * (2 * A_bar * Real.log 6 + 1 / 1000) -
        (1 / 2) * (2 * A_bar * (3684 / 10000) + 1 / 1000) - 1 / 1000 := by
      have hlog6 := log_six_le; unfold A_bar d4_bar; linarith
    have hmul := mul_le_mul_of_nonneg_right hmargin (show 0 ≤ (cOdd / 16) * X / (Real.log X) ^ 2 by positivity)
    linarith [hT1, hT2, hT3, hNonSq_le, hSqBig_le, hpart1, hpart2, hmul,
      show (1 / 200 : ℝ) * ((cOdd / 16) * X / (Real.log X) ^ 2) =
        (1 / 200 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 by ring,
      show ((8 * (1 - d4_bar) - 1 / 1000) - (1 / 2) * (2 * A_bar * Real.log 6 + 1 / 1000) -
        (1 / 2) * (2 * A_bar * (3684 / 10000) + 1 / 1000) - 1 / 1000) *
        ((cOdd / 16) * X / (Real.log X) ^ 2) =
        (8 * (1 - d4_bar) - 1 / 1000) * (cOdd / 16) * X / (Real.log X) ^ 2 -
        (1 / 2) * ((2 * A_bar * Real.log 6 + 1 / 1000) * (cOdd / 16) * X / (Real.log X) ^ 2) -
        (1 / 2) * ((2 * A_bar * (3684 / 10000) + 1 / 1000) * (cOdd / 16) * X / (Real.log X) ^ 2) -
        (1 / 1000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 by ring]
  exact hGood_lb

/-- Extracted intrinsic-factor cardinality bound for `chen_high_order_mod32_supply`. -/
private lemma chen_mod32_Qint_card_le {X : ℝ} {z₀ : ℕ} (hz₀_ge10 : 10 ≤ z₀)
    {Good Qint : Finset ℕ}
    (hGood_def : ∀ q ∈ Good, q ∈ Finset.Icc 1 ⌊X⌋₊ ∧ q.Prime ∧ q % 32 = 5 ∧
      Squarefree ((q - 1) / 4) ∧ ((q - 1) / 4).primeFactors.card ≤ 2 ∧
      (∀ r : ℕ, r.Prime → r ∣ (q - 1) / 4 → z₀ < r))
    (hQint_sub : ∀ q ∈ Qint, q ∈ Good ∧ ∃ p : ℕ, intrinsicIndex (factorOrder q) p) :
    Qint.card ≤ ⌊X⌋₊ / z₀ + 15 := by
  let Qint_big := Qint.filter fun q ↦ 15 < q
  have hpart_i : Qint.card ≤ Qint_big.card + 15 := by
    have hsub : Qint ⊆ Qint_big ∪ Finset.Icc 1 15 := fun q hq ↦ by
      by_cases h15 : 15 < q
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h15⟩)
      · have hqI := (hGood_def q (hQint_sub q hq).1).1
        exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hqI).1, by omega⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by simp))
  have h_eq_m : ∀ q ∈ Qint_big,
      let p := intrinsicFactor (factorOrder q)
      p.Prime ∧ p ≤ ⌊X⌋₊ / z₀ ∧ q = p * factorOrder p + 1 := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨hqI0, hq15⟩
    rcases hQint_sub q hqI0 with ⟨hqG, ⟨p, hp_int⟩⟩
    obtain ⟨hqI, hqP, hq32, hsq, hcard2, hrough⟩ := hGood_def q hqG
    have hp_eq : intrinsicFactor (factorOrder q) = p := intrinsicFactor_eq hp_int
    dsimp only; rw [hp_eq]
    have hq8 : q ≡ 5 [MOD 8] := by change q % 8 = 5 % 8; omega
    obtain ⟨hord_eq, hn_dvd, _, hn_pos, _⟩ := five_exact_order hqP hq8
    have hq4_eq : q / 4 = (q - 1) / 4 := by omega
    rw [hq4_eq] at hn_dvd
    have hn_sq : Squarefree (oddQuarterOrder q) := hsq.squarefree_of_dvd hn_dvd
    rcases hp_int with ⟨hpP, hpO, j, hj_pos, hd_eq⟩
    have h4cop : Nat.Coprime 4 p := by
      simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hpO.coprime_two_left.pow_left 2
    have hp_dvd_n : p ∣ oddQuarterOrder q :=
      h4cop.symm.dvd_of_dvd_mul_left (hord_eq ▸ hd_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _)
    have hj1 : j = 1 := by
      by_contra hne
      have h2 : p * p ∣ 4 * oddQuarterOrder q :=
        hord_eq ▸ hd_eq ▸ dvd_mul_of_dvd_left (show p * p ∣ p ^ j by rw [← sq]; exact pow_dvd_pow p (by omega)) _
      have h4cop2 : Nat.Coprime 4 (p * p) := by
        simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using (hpO.mul hpO).coprime_two_left.pow_left 2
      exact hpP.not_isUnit (hn_sq p (h4cop2.symm.dvd_of_dvd_mul_left h2))
    subst hj1; rw [pow_one] at hd_eq
    have h4_dvd_ordp : 4 ∣ factorOrder p :=
      h4cop.dvd_of_dvd_mul_left (hd_eq ▸ hord_eq ▸ dvd_mul_right 4 _)
    have hordp_div4_gt1 : 1 < factorOrder p / 4 := by
      by_contra hle
      have hordp_pos : 0 < factorOrder p :=
        Nat.pos_of_dvd_of_pos (factorOrder_dvd_predecessor hpP hpO) (by have := hpP.two_le; omega)
      have hordp4 : factorOrder p = 4 := by obtain ⟨t, ht⟩ := h4_dvd_ordp; omega
      have hdvd15 : p ∣ 3 * 5 := by
        have := factorOrder_dvd.mp (show factorOrder p ∣ 4 by rw [hordp4]); simpa [mersenne] using this
      have hp_gt : z₀ < p := hrough p hpP (hp_dvd_n.trans hn_dvd)
      rcases hpP.dvd_mul.mp hdvd15 with h3 | h5
      · have := Nat.le_of_dvd (by decide) h3; omega
      · have := Nat.le_of_dvd (by decide) h5; omega
    obtain ⟨r, hrP, hrd⟩ := Nat.exists_prime_and_dvd (by omega : factorOrder p / 4 ≠ 1)
    have hn_eq_prod : oddQuarterOrder q = p * (factorOrder p / 4) := by
      obtain ⟨t, ht⟩ := h4_dvd_ordp
      have hmul : 4 * oddQuarterOrder q = 4 * (p * t) := by rw [← hord_eq, hd_eq, ht]; ring
      have := Nat.mul_left_cancel (by decide : 0 < 4) hmul
      rw [this, ht, Nat.mul_div_cancel_left t (by decide : 0 < 4)]
    have hr_dvd_n : r ∣ oddQuarterOrder q := hn_eq_prod ▸ dvd_mul_of_dvd_right hrd p
    have hr_gt : z₀ < r := hrough r hrP (hr_dvd_n.trans hn_dvd)
    have hr_lt_p : r < p := by
      have h1 : r ∣ factorOrder p := hrd.trans (Nat.div_dvd_of_dvd h4_dvd_ordp)
      have h2 : r ≤ p - 1 := Nat.le_of_dvd (by have := hpP.two_le; omega)
        (h1.trans (factorOrder_dvd_predecessor hpP hpO))
      omega
    have hpf_ge2 : 2 ≤ (oddQuarterOrder q).primeFactors.card := by
      have hsub : ({p, r} : Finset ℕ) ⊆ (oddQuarterOrder q).primeFactors := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Nat.mem_primeFactors.mpr ⟨hpP, hp_dvd_n, hn_pos.ne'⟩
        · rw [Finset.mem_singleton.mp hx']; exact Nat.mem_primeFactors.mpr ⟨hrP, hr_dvd_n, hn_pos.ne'⟩
      calc 2 = ({p, r} : Finset ℕ).card := (Finset.card_pair hr_lt_p.ne').symm
        _ ≤ (oddQuarterOrder q).primeFactors.card := Finset.card_le_card hsub
    have hpf_eq : (oddQuarterOrder q).primeFactors = ((q - 1) / 4).primeFactors :=
      Finset.eq_of_subset_of_card_le (Nat.primeFactors_mono hn_dvd (by omega)) (by omega)
    have hn_eq_m : oddQuarterOrder q = (q - 1) / 4 := by
      rw [← Nat.prod_primeFactors_of_squarefree hn_sq, hpf_eq, Nat.prod_primeFactors_of_squarefree hsq]
    have hq_le : q ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hqI).2
    have hordp_ge_z0 : z₀ < factorOrder p := by
      have := Nat.le_of_dvd (by have := hpP.two_le; omega) (hrd.trans (Nat.div_dvd_of_dvd h4_dvd_ordp)); omega
    have hp_le : p ≤ ⌊X⌋₊ / z₀ := (Nat.le_div_iff_mul_le (by omega)).mpr (by
      have h1 : p * z₀ ≤ p * factorOrder p := Nat.mul_le_mul_left p hordp_ge_z0.le
      rw [← hd_eq, hord_eq, hn_eq_m] at h1; omega)
    exact ⟨hpP, hp_le, by rw [← hd_eq, hord_eq, hn_eq_m]; omega⟩
  have hinj : Set.InjOn (fun q ↦ intrinsicFactor (factorOrder q)) (Qint_big : Set ℕ) := fun q₁ hq₁ q₂ hq₂ heq ↦ by
    have h1 := (h_eq_m q₁ (Finset.mem_coe.mp hq₁)).2.2
    have h2 := (h_eq_m q₂ (Finset.mem_coe.mp hq₂)).2.2
    dsimp only at heq; rw [h1, h2, heq]
  have hsub : Qint_big.image (fun q ↦ intrinsicFactor (factorOrder q)) ⊆ Finset.Icc 1 (⌊X⌋₊ / z₀) := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    have ⟨hpP, hp_le, _⟩ := h_eq_m q hq
    exact Finset.mem_Icc.mpr ⟨hpP.one_le, hp_le⟩
  have hbig_le : Qint_big.card ≤ ⌊X⌋₊ / z₀ := by
    calc Qint_big.card = (Qint_big.image (fun q ↦ intrinsicFactor (factorOrder q))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 (⌊X⌋₊ / z₀)).card := Finset.card_le_card hsub
      _ = ⌊X⌋₊ / z₀ := by simp
  omega

/-- Extracted `B₂` dichotomy step for `chen_high_order_mod32_supply`: if `q ∈ Qhi`, then
`X ^ (5001 / 10000) < factorOrder q`. -/
private lemma chen_mod32_order_gt_5001 {X : ℝ} {q : ℕ}
    (hlogX : 64 ≤ Real.log X) (hX_pos : 0 < X) (hX1 : 1 ≤ X)
    (hlog4 : (Real.log X) ^ (4 : ℝ) ≤ X ^ (1 / 10000 : ℝ))
    (hq_le : q ≤ ⌊X⌋₊) (hq32 : q % 32 = 5)
    (hsq : Squarefree ((q - 1) / 4)) (hcard2 : ((q - 1) / 4).primeFactors.card ≤ 2)
    (hord_eq : factorOrder q = 4 * oddQuarterOrder q)
    (hn_dvd : oddQuarterOrder q ∣ (q - 1) / 4)
    (hn_pos : 0 < oddQuarterOrder q) (hn_gt1 : 1 < oddQuarterOrder q)
    (hn_sq : Squarefree (oddQuarterOrder q))
    (hq_big : X / (Real.log X) ^ 3 < (q : ℝ))
    (hord_gtU : ⌊4 * ((X + 1) / 2) ^ (4999 / 10000 : ℝ)⌋₊ < factorOrder q)
    (hnot_hi : (q - 1) / 4 ∉ b2HiSet (b2L ((X + 1) / 2)) (b2M ((X + 1) / 2)) (b2N ((X + 1) / 2)))
    (hnot_lo : (q - 1) / 4 ∉ b2LoSet (b2L ((X + 1) / 2)) (b2M ((X + 1) / 2)) (b2N ((X + 1) / 2))) :
    X ^ (5001 / 10000 : ℝ) < (factorOrder q : ℝ) := by
  set Y : ℝ := (X + 1) / 2
  have hlogX_pos : 0 < Real.log X := by linarith
  have hY_pos : 0 < Y := by dsimp [Y]; linarith
  have hY_ge_half : X / 2 ≤ Y := by dsimp [Y]; linarith
  by_contra hle
  push Not at hle
  have hn_le_cut : (oddQuarterOrder q : ℝ) ≤ X ^ (5001 / 10000 : ℝ) / 4 := by
    have : (4 : ℝ) * (oddQuarterOrder q : ℝ) = (factorOrder q : ℝ) := by exact_mod_cast hord_eq.symm
    linarith
  have hm_gt : X / (5 * (Real.log X) ^ 3) < (((q - 1) / 4 : ℕ) : ℝ) := by
    have h4 : 4 * (((q - 1) / 4 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast (show 4 * ((q - 1) / 4) + 1 = q by omega)
    have hX3 : 5 ≤ X / (Real.log X) ^ 3 := by
      have h1 : 5 * (Real.log X) ^ 3 ≤ X := by
        have h5 : (5 : ℝ) ≤ Real.log X := by linarith
        calc 5 * (Real.log X) ^ 3 ≤ (Real.log X) ^ (4 : ℝ) := by
              rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                show (Real.log X) ^ 4 = Real.log X * (Real.log X) ^ 3 by ring]
              exact mul_le_mul_of_nonneg_right h5 (by positivity)
          _ ≤ X ^ (1 / 10000 : ℝ) := hlog4
          _ ≤ X := by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 10000 : ℝ) ≤ 1)
      exact (le_div_iff₀ (by positivity)).mpr h1
    linarith [show X / (5 * (Real.log X) ^ 3) = (1 / 5 : ℝ) * (X / (Real.log X) ^ 3) by ring]
  have hcut_lt : X ^ (5001 / 10000 : ℝ) / 4 ≤ X / (5 * (Real.log X) ^ 3) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h5 : 5 * (Real.log X) ^ 3 ≤ 4 * X ^ (4999 / 10000 : ℝ) := by
      have h5' : (5 : ℝ) ≤ Real.log X := by linarith
      calc 5 * (Real.log X) ^ 3 ≤ (Real.log X) ^ (4 : ℝ) := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
              show (Real.log X) ^ 4 = Real.log X * (Real.log X) ^ 3 by ring]
            exact mul_le_mul_of_nonneg_right h5' (by positivity)
        _ ≤ X ^ (1 / 10000 : ℝ) := hlog4
        _ ≤ 4 * X ^ (4999 / 10000 : ℝ) := by
            have := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 10000 : ℝ) ≤ 4999 / 10000)
            linarith [show (0 : ℝ) ≤ X ^ (4999 / 10000 : ℝ) by positivity]
    calc X ^ (5001 / 10000 : ℝ) * (5 * (Real.log X) ^ 3)
        ≤ X ^ (5001 / 10000 : ℝ) * (4 * X ^ (4999 / 10000 : ℝ)) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = 4 * (X ^ (5001 / 10000 : ℝ) * X ^ (4999 / 10000 : ℝ)) := by ring
      _ = 4 * X := by rw [← Real.rpow_add hX_pos]; norm_num
      _ = X * 4 := by ring
  have hne_full : oddQuarterOrder q ≠ (q - 1) / 4 := by intro heq; rw [heq] at hn_le_cut; linarith
  have hm_card2 : ((q - 1) / 4).primeFactors.card = 2 := by
    obtain ⟨k, hk⟩ := hn_dvd
    have hk_gt1 : 1 < k := by
      by_contra h; have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp at hk <;> omega
    obtain ⟨r1, hr1P, hr1d⟩ := Nat.exists_prime_and_dvd hn_gt1.ne'
    obtain ⟨r2, hr2P, hr2d⟩ := Nat.exists_prime_and_dvd hk_gt1.ne'
    have hr12 : r1 ≠ r2 := fun heq ↦ hr1P.not_isUnit (hsq r1 (hk ▸ mul_dvd_mul hr1d (heq ▸ hr2d)))
    have hsub : ({r1, r2} : Finset ℕ) ⊆ ((q - 1) / 4).primeFactors := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Nat.mem_primeFactors.mpr ⟨hr1P, hk ▸ dvd_mul_of_dvd_left hr1d k, by omega⟩
      · rw [Finset.mem_singleton.mp hx']
        exact Nat.mem_primeFactors.mpr ⟨hr2P, hk ▸ dvd_mul_of_dvd_right hr2d _, by omega⟩
    have h2le : 2 ≤ ((q - 1) / 4).primeFactors.card :=
      (Finset.card_pair hr12).symm.le.trans (Finset.card_le_card hsub)
    omega
  obtain ⟨a, b, hab_ne, hpair⟩ := Finset.card_eq_two.mp hm_card2
  set p₁ := min a b; set p₂ := max a b
  have hp12 : p₁ < p₂ := by
    dsimp [p₁, p₂]; rcases lt_or_gt_of_ne hab_ne with h | h
    · simp [min_eq_left h.le, max_eq_right h.le, h]
    · simp [min_eq_right h.le, max_eq_left h.le, h]
  have hpair' : ((q - 1) / 4).primeFactors = {p₁, p₂} := by
    rw [hpair]; dsimp [p₁, p₂]; rcases le_total a b with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, Finset.pair_comm]
  have hp₁_mem : p₁ ∈ ((q - 1) / 4).primeFactors := hpair' ▸ Finset.mem_insert_self p₁ {p₂}
  have hp₂_mem : p₂ ∈ ((q - 1) / 4).primeFactors := hpair' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂)
  have hp₁P := Nat.prime_of_mem_primeFactors hp₁_mem
  have hp₂P := Nat.prime_of_mem_primeFactors hp₂_mem
  have hm_eq : (q - 1) / 4 = p₁ * p₂ := by
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    rw [hpair', Finset.prod_pair hp12.ne] at hprod; exact hprod.symm
  have hn_mem : oddQuarterOrder q = p₁ ∨ oddQuarterOrder q = p₂ := by
    have hsub_pf : (oddQuarterOrder q).primeFactors ⊆ {p₁, p₂} := hpair' ▸ Nat.primeFactors_mono hn_dvd (by omega)
    have hne_both : (oddQuarterOrder q).primeFactors ≠ {p₁, p₂} := fun heq ↦ hne_full (by
      rw [← Nat.prod_primeFactors_of_squarefree hn_sq, heq, ← hpair', Nat.prod_primeFactors_of_squarefree hsq])
    have hcard1 : (oddQuarterOrder q).primeFactors.card = 1 := by
      have hge1 : 1 ≤ (oddQuarterOrder q).primeFactors.card :=
        Finset.card_pos.mpr ⟨Nat.minFac (oddQuarterOrder q),
          Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn_gt1.ne', Nat.minFac_dvd _, hn_pos.ne'⟩⟩
      have hlt2 : (oddQuarterOrder q).primeFactors.card < 2 := by
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_pf, hne_both⟩)
        rwa [Finset.card_pair hp12.ne] at this
      omega
    obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard1
    have hr_in : r ∈ ({p₁, p₂} : Finset ℕ) := hsub_pf (hr_eq ▸ Finset.mem_singleton_self r)
    have hd_eq_r : oddQuarterOrder q = r := by
      have := Nat.prod_primeFactors_of_squarefree hn_sq
      rw [hr_eq, Finset.prod_singleton] at this; exact this.symm
    rcases Finset.mem_insert.mp hr_in with rfl | h2
    · exact Or.inl hd_eq_r
    · rw [Finset.mem_singleton.mp h2] at hd_eq_r; exact Or.inr hd_eq_r
  have hp₁_ge_L : b2L Y ≤ p₁ := by
    have hlogX_sub1 : Real.log X - 1 ≤ Real.log Y := by
      have h1 := Real.log_le_log (by positivity) hY_ge_half
      rw [Real.log_div hX_pos.ne' two_ne_zero] at h1
      have : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have hlogY_ge : 63 ≤ Real.log Y := by linarith
    rcases hn_mem with h1 | h2
    · have h4p1 : 4 * Y ^ (4999 / 10000 : ℝ) < 4 * (p₁ : ℝ) := by
        have hltU : (⌊4 * Y ^ (4999 / 10000 : ℝ)⌋₊ : ℝ) + 1 ≤ (factorOrder q : ℝ) := by exact_mod_cast hord_gtU
        have hfl := Nat.lt_floor_add_one (4 * Y ^ (4999 / 10000 : ℝ))
        have hfeq : (factorOrder q : ℝ) = 4 * (p₁ : ℝ) := by exact_mod_cast (h1 ▸ hord_eq)
        linarith
      have hp1_gt : Y ^ (4999 / 10000 : ℝ) < (p₁ : ℝ) := by linarith
      have hL_le : (b2L Y : ℝ) ≤ Y ^ (4999 / 10000 : ℝ) :=
        (Nat.floor_le (by positivity)).trans (div_le_self (by positivity)
          (by have h1 : (1 : ℝ) ≤ (Real.log Y) ^ 3 := one_le_pow₀ (by linarith); linarith))
      exact_mod_cast (hL_le.trans hp1_gt.le)
    · have hp₂_le : (p₂ : ℝ) ≤ X ^ (5001 / 10000 : ℝ) / 4 := h2 ▸ hn_le_cut
      have hm_ge : X / (5 * (Real.log X) ^ 3) ≤ (p₁ : ℝ) * (p₂ : ℝ) := by
        rw [hm_eq] at hm_gt; exact_mod_cast hm_gt.le
      have hp₁_ge : (4 / 5 : ℝ) * X ^ (4999 / 10000 : ℝ) / (Real.log X) ^ 3 ≤ (p₁ : ℝ) := by
        have hXsplit : X = X ^ (4999 / 10000 : ℝ) * X ^ (5001 / 10000 : ℝ) := by
          rw [← Real.rpow_add hX_pos]; norm_num
        have h1' : X / (5 * (Real.log X) ^ 3) / (X ^ (5001 / 10000 : ℝ) / 4) ≤ (p₁ : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          exact hm_ge.trans (mul_le_mul_of_nonneg_left hp₂_le (Nat.cast_nonneg p₁))
        have h2' : X / (5 * (Real.log X) ^ 3) / (X ^ (5001 / 10000 : ℝ) / 4) =
            (4 / 5 : ℝ) * X ^ (4999 / 10000 : ℝ) / (Real.log X) ^ 3 := by
          field_simp [show X ^ (5001 / 10000 : ℝ) ≠ 0 by positivity, hlogX_pos.ne']
          linarith [hXsplit, mul_comm (X ^ (4999 / 10000 : ℝ)) (X ^ (5001 / 10000 : ℝ))]
        rwa [h2'] at h1'
      have hLY_le : Y ^ (4999 / 10000 : ℝ) / (8 * (Real.log Y) ^ 3) ≤
          (4 / 5 : ℝ) * X ^ (4999 / 10000 : ℝ) / (Real.log X) ^ 3 := by
        have hY_le_X : Y ≤ X := by dsimp [Y]; linarith
        have hpow : Y ^ (4999 / 10000 : ℝ) ≤ X ^ (4999 / 10000 : ℝ) :=
          Real.rpow_le_rpow hY_pos.le hY_le_X (by norm_num)
        have hlog_rat : (Real.log X) ^ 3 ≤ 4 * (Real.log Y) ^ 3 := by
          have h1 : Real.log X ≤ (64 / 63 : ℝ) * Real.log Y := by linarith
          have h3 := pow_le_pow_left₀ hlogX_pos.le h1 3
          rw [mul_pow] at h3
          have hnn : 0 ≤ (Real.log Y) ^ 3 := by positivity
          have hc4 : ((64 / 63 : ℝ) ^ 3) ≤ 4 := by norm_num
          linarith [mul_le_mul_of_nonneg_right hc4 hnn]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc Y ^ (4999 / 10000 : ℝ) * (Real.log X) ^ 3
            ≤ X ^ (4999 / 10000 : ℝ) * (4 * (Real.log Y) ^ 3) := mul_le_mul hpow hlog_rat (by positivity) (by positivity)
          _ ≤ (4 / 5 : ℝ) * X ^ (4999 / 10000 : ℝ) * (8 * (Real.log Y) ^ 3) := by
              have hnn : 0 ≤ X ^ (4999 / 10000 : ℝ) * (Real.log Y) ^ 3 := by positivity
              linarith [show X ^ (4999 / 10000 : ℝ) * (4 * (Real.log Y) ^ 3) =
                  4 * (X ^ (4999 / 10000 : ℝ) * (Real.log Y) ^ 3) by ring,
                show (4 / 5 : ℝ) * X ^ (4999 / 10000 : ℝ) * (8 * (Real.log Y) ^ 3) =
                  (32 / 5 : ℝ) * (X ^ (4999 / 10000 : ℝ) * (Real.log Y) ^ 3) by ring]
      exact_mod_cast ((Nat.floor_le (by positivity)).trans (hLY_le.trans hp₁_ge))
  have hm_le_N : p₁ * p₂ ≤ b2N Y := by
    have hN_eq : b2N Y = ⌊(X - 1) / 4⌋₊ := by dsimp [b2N, Y]; congr 1; ring
    rw [hN_eq, ← hm_eq]; exact Nat.le_floor (by
      have hq_le' : (q : ℝ) ≤ X := (Nat.cast_le.mpr hq_le).trans (Nat.floor_le hX_pos.le)
      have h4' : 4 * (((q - 1) / 4 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast (show 4 * ((q - 1) / 4) + 1 = q by omega)
      linarith)
  have hM_sq : b2N Y < (b2M Y + 1) ^ 2 := by
    have hlt : Real.sqrt ((Y - 1) / 2) < (b2M Y : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsq' := pow_lt_pow_left₀ hlt (by positivity) (by decide : 2 ≠ 0)
    rw [Real.sq_sqrt (by dsimp [Y]; linarith)] at hsq'
    have hNle : (b2N Y : ℝ) ≤ (Y - 1) / 2 := Nat.floor_le (by dsimp [Y]; linarith)
    have : (b2N Y : ℝ) < ((b2M Y + 1 : ℕ) : ℝ) ^ 2 := by push_cast; linarith
    exact_mod_cast this
  rcases b2_semiprime_mem_union hp₁P hp₂P hp₁_ge_L hp12 hm_le_N hM_sq with hHi | hLo
  · exact hnot_hi (hm_eq ▸ hHi)
  · exact hnot_lo (hm_eq ▸ hLo)

/-- **Class 2 Aurifeuillean High-Order Supply**: eventually at least `c * X / (log X)^2` primes
`q ≤ X` (`q ≡ 5 (mod 32)`) satisfy `(q - 1)/4` squarefree, `ω ≤ 2`, non-intrinsic `factorOrder q`,
`3 ≤ ω(Φ_{factorOrder q}(2))`, AND `X ^ (5001 / 10000) < factorOrder q`! -/
lemma chen_high_order_mod32_supply :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in Filter.atTop,
      let z₀ := ⌊((X + 1) / 2) ^ (1 / 8 : ℝ)⌋₊
      ∃ Qhi : Finset ℕ,
        c * X / (Real.log X) ^ 2 ≤ (Qhi.card : ℝ) ∧
        ∀ q ∈ Qhi,
          q ∈ Finset.Icc 1 ⌊X⌋₊ ∧ q.Prime ∧ q % 32 = 5 ∧
          Squarefree ((q - 1) / 4) ∧ ((q - 1) / 4).primeFactors.card ≤ 2 ∧
          (∀ r : ℕ, r.Prime → r ∣ (q - 1) / 4 → z₀ < r) ∧
          factorOrder q = 4 * oddQuarterOrder q ∧
          oddQuarterOrder q ∣ (q - 1) / 4 ∧
          X ^ (5001 / 10000 : ℝ) < (factorOrder q : ℝ) ∧
          (¬ ∃ p : ℕ, intrinsicIndex (factorOrder q) p) ∧
          3 ≤ (Nat.cyclotomicEval (factorOrder q) 2).primeFactors.card := by
  have hc := cOdd_pos
  refine ⟨(1 / 2000 : ℝ) * (cOdd / 16), by positivity, ?_⟩
  have hlog2_pow8 : Tendsto (fun X : ℝ ↦ (Real.log X) ^ 2 / X ^ (1 / 8 : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero
    refine h.congr' ?_; filter_upwards [eventually_gt_atTop (1 : ℝ)] with X _; simp
  have hlog2_pow2 : Tendsto (fun X : ℝ ↦ (Real.log X) ^ 2 / X ^ (2 / 10000 : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 2 / 10000)).tendsto_div_nhds_zero
    refine h.congr' ?_; filter_upwards [eventually_gt_atTop (1 : ℝ)] with X _; simp
  filter_upwards [
    chen_good_supply_mod32,
    b2_switch_upper_mod32,
    auri_log_bound_eventually,
    eventually_ge_atTop (Real.exp (max 64 (10 ^ 6 / cOdd))),
    hlog2_pow8.eventually (eventually_lt_nhds (by positivity : 0 < (1 / 10000 : ℝ) * (cOdd / 16) / 32)),
    hlog2_pow2.eventually (eventually_lt_nhds (by positivity : 0 < (1 / 10000 : ℝ) * (cOdd / 16) / 32)),
    log_rpow_eventually_le_rpow (A := 4) (δ := 1 / 10000) (by norm_num)] with
      X hGood_lb hB2 hblog hXexp hdec8 hdec2 hlog4
  intro z₀
  set Y : ℝ := (X + 1) / 2
  set N : ℕ := ⌊(X - 1) / 4⌋₊
  have hlogX_max : max 64 (10 ^ 6 / cOdd) ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hXexp
  have hlogX : 64 ≤ Real.log X := (le_max_left _ _).trans hlogX_max
  have hlogX_pos : 0 < Real.log X := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXexp
  have hX1 : 1 ≤ X := le_trans (Real.one_le_exp (by positivity)) hXexp
  have hY_pos : 0 < Y := by dsimp [Y]; linarith
  have hY_ge_half : X / 2 ≤ Y := by dsimp [Y]; linarith
  have hz₀_r : X ^ (1 / 8 : ℝ) / 4 ≤ (z₀ : ℝ) := by
    have hY_pow : X ^ (1 / 8 : ℝ) / 2 ≤ Y ^ (1 / 8 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hY_ge_half (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [Real.div_rpow hX_pos.le (by norm_num)] at h1
      have h218 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 8 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at this
      exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) (by positivity) h218).trans h1
    have h4 : (4 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]
      have h22 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
      rw [← Real.exp_nat_mul] at h22; norm_num at h22
      linarith [Real.exp_le_exp.mpr (by linarith : (2 : ℝ) ≤ Real.log X * (1 / 8))]
    linarith [Nat.lt_floor_add_one (Y ^ (1 / 8 : ℝ))]
  have hz₀_ge10 : 10 ≤ z₀ := by
    have h40 : (40 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]
      have h26 : (64 : ℝ) ≤ (Real.exp 1) ^ 6 := by
        have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 6
        linarith [show (2 : ℝ) ^ 6 = 64 by norm_num]
      rw [← Real.exp_nat_mul] at h26; norm_num at h26
      linarith [Real.exp_le_exp.mpr (by linarith : (6 : ℝ) ≤ Real.log X * (1 / 8))]
    exact_mod_cast (by linarith : (10 : ℝ) ≤ (z₀ : ℝ))
  let S1 := (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
    q.Prime ∧ q % 32 = 5 ∧ Nat.Coprime ((q - 1) / 4) (oddProd z₀)
  let Sq := S1.filter fun q ↦ Squarefree ((q - 1) / 4)
  let Good := Sq.filter fun q ↦ ((q - 1) / 4).primeFactors.card ≤ 2
  have hS1_rough : ∀ q ∈ S1, ∀ r : ℕ, r.Prime → r ∣ (q - 1) / 4 → z₀ < r := fun q hq r hr hrd ↦ by
    rcases Finset.mem_filter.mp hq with ⟨_, _, hq32, hcop⟩
    have hr_odd : Odd r := (Nat.odd_iff.mpr (by omega : ((q - 1) / 4) % 2 = 1)).of_dvd_nat hrd
    have hr3 : 3 ≤ r := by have := hr.two_le; have := Nat.odd_iff.mp hr_odd; omega
    by_contra hle
    have hr_dvd_prod : r ∣ oddProd z₀ :=
      Nat.dvd_of_mem_primeFactors (mem_primeFactors_oddProd.mpr ⟨hr, hr3, by omega⟩)
    exact hr.ne_one (Nat.eq_one_of_dvd_coprimes hcop hrd hr_dvd_prod)
  -- Step 2: Remove 5 bad sets from `Good`:
  let b : ℕ := Nat.log 2 (16 * ⌊X⌋₊ + 16) + 1
  have hb_ge3 : 3 ≤ b := by
    have : 2 ^ 2 ≤ 16 * ⌊X⌋₊ + 16 := by omega
    have h := Nat.le_log_of_pow_le (by decide : 1 < 2) this; omega
  have h2b_gt : 16 * ⌊X⌋₊ + 16 < 2 ^ b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  let Npow : ℕ := ⌊X⌋₊ / (4 * z₀) + 2
  set Uord : ℕ := ⌊4 * Y ^ (4999 / 10000 : ℝ)⌋₊
  let Qsmall := Good.filter fun q : ℕ ↦ (q : ℝ) ≤ X / (Real.log X) ^ 3 ∨ q ≤ 15
  let Qlow := Good.filter fun q : ℕ ↦ factorOrder q ≤ Uord
  let Qpow := Good.filter fun q : ℕ ↦ q ∈ fivePowerLoss b Npow
  let Qint := Good.filter fun q : ℕ ↦ ∃ p : ℕ, intrinsicIndex (factorOrder q) p
  let QB2 := Good.filter fun q : ℕ ↦
    (q - 1) / 4 ∈ b2HiSet (b2L Y) (b2M Y) (b2N Y) ∨ (q - 1) / 4 ∈ b2LoSet (b2L Y) (b2M Y) (b2N Y)
  let Qhi := Good.filter fun q : ℕ ↦
    X / (Real.log X) ^ 3 < (q : ℝ) ∧ 15 < q ∧ Uord < factorOrder q ∧
    q ∉ fivePowerLoss b Npow ∧ (¬ ∃ p : ℕ, intrinsicIndex (factorOrder q) p) ∧
    (q - 1) / 4 ∉ b2HiSet (b2L Y) (b2M Y) (b2N Y) ∧ (q - 1) / 4 ∉ b2LoSet (b2L Y) (b2M Y) (b2N Y)
  have hQ_cover : Good.card ≤ Qhi.card + Qsmall.card + Qlow.card + Qpow.card + Qint.card + QB2.card := by
    have hsub : Good ⊆ Qhi ∪ Qsmall ∪ Qlow ∪ Qpow ∪ Qint ∪ QB2 := fun q hq ↦ by
      by_cases h1 : (q : ℝ) ≤ X / (Real.log X) ^ 3 ∨ q ≤ 15
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h1⟩)))))
      · push Not at h1
        by_cases h2 : factorOrder q ≤ Uord
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h2⟩))))
        · by_cases h3 : q ∈ fivePowerLoss b Npow
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hq, h3⟩)))
          · by_cases h4 : ∃ p : ℕ, intrinsicIndex (factorOrder q) p
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h4⟩))
            · by_cases h5 : (q - 1) / 4 ∈ b2HiSet (b2L Y) (b2M Y) (b2N Y) ∨
                  (q - 1) / 4 ∈ b2LoSet (b2L Y) (b2M Y) (b2N Y)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h5⟩)
              · push Not at h5
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
                    ⟨hq, h1.1, h1.2, lt_of_not_ge h2, h3, h4, h5.1, h5.2⟩)))))
    calc Good.card ≤ (Qhi ∪ Qsmall ∪ Qlow ∪ Qpow ∪ Qint ∪ QB2).card := Finset.card_le_card hsub
      _ ≤ (Qhi ∪ Qsmall ∪ Qlow ∪ Qpow ∪ Qint).card + QB2.card := Finset.card_union_le _ _
      _ ≤ (Qhi ∪ Qsmall ∪ Qlow ∪ Qpow).card + Qint.card + QB2.card := by have := Finset.card_union_le (Qhi ∪ Qsmall ∪ Qlow ∪ Qpow) Qint; omega
      _ ≤ (Qhi ∪ Qsmall ∪ Qlow).card + Qpow.card + Qint.card + QB2.card := by have := Finset.card_union_le (Qhi ∪ Qsmall ∪ Qlow) Qpow; omega
      _ ≤ (Qhi ∪ Qsmall).card + Qlow.card + Qpow.card + Qint.card + QB2.card := by have := Finset.card_union_le (Qhi ∪ Qsmall) Qlow; omega
      _ ≤ Qhi.card + Qsmall.card + Qlow.card + Qpow.card + Qint.card + QB2.card := by have := Finset.card_union_le Qhi Qsmall; omega
  have hQsmall_le : (Qsmall.card : ℝ) ≤ (1 / 10000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 := by
    have h15_le : (15 : ℝ) ≤ X / (Real.log X) ^ 3 := by
      have h1 : 15 * (Real.log X) ^ 3 ≤ X := by
        have h15 : (15 : ℝ) ≤ Real.log X := by linarith
        calc 15 * (Real.log X) ^ 3 ≤ (Real.log X) ^ (4 : ℝ) := by
              rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                show (Real.log X) ^ 4 = Real.log X * (Real.log X) ^ 3 by ring]
              exact mul_le_mul_of_nonneg_right h15 (by positivity)
          _ ≤ X ^ (1 / 10000 : ℝ) := hlog4
          _ ≤ X := by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 10000 : ℝ) ≤ 1)
      exact (le_div_iff₀ (by positivity)).mpr h1
    have hsub : Qsmall ⊆ Finset.Icc 1 ⌊X / (Real.log X) ^ 3⌋₊ := fun q hq ↦ by
      have hqI := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1
      have hle : (q : ℝ) ≤ X / (Real.log X) ^ 3 := by
        rcases (Finset.mem_filter.mp hq).2 with h | h
        · exact h
        · exact (Nat.cast_le.mpr h).trans (by norm_num; exact h15_le)
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hqI).1, Nat.le_floor hle⟩
    have h1 : (Qsmall.card : ℝ) ≤ X / (Real.log X) ^ 3 :=
      (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (by simp))).trans (Nat.floor_le (by positivity))
    have hbig : 10 ^ 6 / cOdd ≤ Real.log X := (le_max_right _ _).trans hlogX_max
    have h2 : 10 ^ 6 ≤ cOdd * Real.log X := by linarith [(div_le_iff₀ hc).mp hbig]
    refine h1.trans ?_
    rw [show (Real.log X) ^ 3 = (Real.log X) ^ 2 * Real.log X by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 1 ≤ (1 / 10000 : ℝ) * (cOdd / 16) * Real.log X := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ X * (Real.log X) ^ 2 by positivity)
    linarith [show X * (Real.log X) ^ 2 * 1 = X * (Real.log X) ^ 2 by ring,
      show X * (Real.log X) ^ 2 * ((1 / 10000 : ℝ) * (cOdd / 16) * Real.log X) =
        (1 / 10000 : ℝ) * (cOdd / 16) * X * ((Real.log X) ^ 2 * Real.log X) by ring]
  have hQlow_le : (Qlow.card : ℝ) ≤ (1 / 10000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 := by
    have hsub : Qlow ⊆ (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦ q.Prime ∧ 1 ≤ factorOrder q ∧ factorOrder q ≤ Uord := fun q hq ↦ by
      have hq1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
      rcases Finset.mem_filter.mp hq1 with ⟨hqI, hqP, hq32, _⟩
      have hd_dvd := factorOrder_dvd_predecessor hqP (Nat.odd_iff.mpr (by omega))
      exact Finset.mem_filter.mpr ⟨hqI, hqP, Nat.pos_of_dvd_of_pos hd_dvd (by omega), (Finset.mem_filter.mp hq).2⟩
    have hY_le_X : Y ≤ X := by dsimp [Y]; linarith
    have h1 : (Qlow.card : ℝ) ≤ 16 * X ^ (9998 / 10000 : ℝ) := by
      calc (Qlow.card : ℝ) ≤ (Uord ^ 2 : ℕ) :=
            Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (small_factorOrder_card_le X Uord))
        _ = (Uord : ℝ) ^ 2 := by push_cast; rfl
        _ ≤ (4 * Y ^ (4999 / 10000 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 2
        _ ≤ (4 * X ^ (4999 / 10000 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hY_pos.le hY_le_X (by norm_num)) (by norm_num)) 2
        _ = 16 * X ^ (9998 / 10000 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast (X ^ (4999 / 10000 : ℝ)) 2, ← Real.rpow_mul hX_pos.le]; norm_num
    have h2 := (div_lt_iff₀ (Real.rpow_pos_of_pos hX_pos (2 / 10000 : ℝ))).mp hdec2
    have hXsplit : X ^ (9998 / 10000 : ℝ) * X ^ (2 / 10000 : ℝ) = X := by
      rw [← Real.rpow_add hX_pos]; norm_num
    refine h1.trans ?_
    rw [le_div_iff₀ (sq_pos_of_pos hlogX_pos)]
    calc 16 * X ^ (9998 / 10000 : ℝ) * (Real.log X) ^ 2
        ≤ 16 * X ^ (9998 / 10000 : ℝ) * ((1 / 10000 : ℝ) * (cOdd / 16) / 32 * X ^ (2 / 10000 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2.le (by positivity)
      _ = (1 / 20000 : ℝ) * (cOdd / 16) * (X ^ (9998 / 10000 : ℝ) * X ^ (2 / 10000 : ℝ)) := by ring
      _ = (1 / 20000 : ℝ) * (cOdd / 16) * X := by rw [hXsplit]
      _ ≤ (1 / 10000 : ℝ) * (cOdd / 16) * X := by
          have hnn : (0 : ℝ) ≤ (cOdd / 16) * X := by positivity
          linarith
  have hQpow_int_le : (Qpow.card : ℝ) + (Qint.card : ℝ) ≤ (1 / 10000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 := by
    have hQpow_nat : Qpow.card ≤ Npow :=
      (Finset.card_le_card fun q hq ↦ (Finset.mem_filter.mp hq).2).trans (fivePowerLoss_card (by omega) Npow)
    have hQint_nat : Qint.card ≤ ⌊X⌋₊ / z₀ + 15 :=
      chen_mod32_Qint_card_le hz₀_ge10
        (fun q hqG ↦ by
          rcases Finset.mem_filter.mp hqG with ⟨hqSq, hcard2⟩
          rcases Finset.mem_filter.mp hqSq with ⟨hqS1, hsq⟩
          rcases Finset.mem_filter.mp hqS1 with ⟨hqI, hqP, hq32, _⟩
          exact ⟨hqI, hqP, hq32, hsq, hcard2, hS1_rough q hqS1⟩)
        (fun q hq ↦ Finset.mem_filter.mp hq)
    have hnat : Qpow.card + Qint.card ≤ 2 * (⌊X⌋₊ / z₀) + 17 := by
      have : ⌊X⌋₊ / (4 * z₀) ≤ ⌊X⌋₊ / z₀ := Nat.div_le_div_left (by omega) (by omega)
      omega
    have h17_le : (17 : ℝ) ≤ X / (z₀ : ℝ) := by
      have hz_le : (z₀ : ℝ) ≤ X ^ (1 / 8 : ℝ) :=
        (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow hY_pos.le (by linarith : (X + 1) / 2 ≤ X) (by norm_num))
      rw [le_div_iff₀ (by positivity)]
      have hX78 : (17 : ℝ) ≤ X ^ (7 / 8 : ℝ) := by
        rw [Real.rpow_def_of_pos hX_pos]
        have h26 : (64 : ℝ) ≤ (Real.exp 1) ^ 6 := by
          have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 6
          linarith [show (2 : ℝ) ^ 6 = 64 by norm_num]
        rw [← Real.exp_nat_mul] at h26; norm_num at h26
        linarith [Real.exp_le_exp.mpr (by linarith : (6 : ℝ) ≤ Real.log X * (7 / 8))]
      calc 17 * (z₀ : ℝ) ≤ X ^ (7 / 8 : ℝ) * X ^ (1 / 8 : ℝ) := mul_le_mul hX78 hz_le (by positivity) (by positivity)
        _ = X := by rw [← Real.rpow_add hX_pos]; norm_num
    have hreal : (Qpow.card : ℝ) + (Qint.card : ℝ) ≤ 12 * X / X ^ (1 / 8 : ℝ) := by
      have h1 : (Qpow.card : ℝ) + (Qint.card : ℝ) ≤ 2 * ((⌊X⌋₊ / z₀ : ℕ) : ℝ) + 17 := by exact_mod_cast hnat
      have h2 : ((⌊X⌋₊ / z₀ : ℕ) : ℝ) ≤ X / (z₀ : ℝ) :=
        Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hX_pos.le) (by positivity))
      have h3 : 3 * X / (z₀ : ℝ) ≤ 12 * X / X ^ (1 / 8 : ℝ) := by
        have := div_le_div_of_nonneg_left (show 0 ≤ 3 * X by positivity) (by positivity) hz₀_r
        linarith [show 3 * X / (X ^ (1 / 8 : ℝ) / 4) = 12 * X / X ^ (1 / 8 : ℝ) by ring]
      linarith [show 2 * (X / (z₀ : ℝ)) + X / (z₀ : ℝ) = 3 * X / (z₀ : ℝ) by ring]
    have h2 := (div_lt_iff₀ (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ))).mp hdec8
    refine hreal.trans ?_
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ)) (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left h2.le (show 0 ≤ 12 * X by positivity)
    linarith [show 12 * X * ((1 / 10000 : ℝ) * (cOdd / 16) / 32 * X ^ (1 / 8 : ℝ)) =
      (12 / 320000 : ℝ) * (cOdd / 16) * X * X ^ (1 / 8 : ℝ) by ring,
      show (0 : ℝ) ≤ (cOdd / 16) * X * X ^ (1 / 8 : ℝ) by positivity]
  have hQB2_le : (QB2.card : ℝ) ≤ (4 / 1000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 := by
    have hinj : Set.InjOn (fun q ↦ (q - 1) / 4) (QB2 : Set ℕ) := fun a ha b hb hab ↦ by
      have ha32 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).1).1).2.2.1
      have hb32 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).1).1).2.2.1
      dsimp at hab; omega
    have hsub : QB2.image (fun q ↦ (q - 1) / 4) ⊆
        ((b2HiSet (b2L Y) (b2M Y) (b2N Y)).filter fun n ↦ n % 8 = 1 ∧ (4 * n + 1).Prime) ∪
        ((b2LoSet (b2L Y) (b2M Y) (b2N Y)).filter fun n ↦ n % 8 = 1 ∧ (4 * n + 1).Prime) := fun n hn ↦ by
      rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
      have hq1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
      rcases Finset.mem_filter.mp hq1 with ⟨_, hqP, hq32, _⟩
      have hq4 : 4 * ((q - 1) / 4) + 1 = q := by omega
      rcases (Finset.mem_filter.mp hq).2 with hHi | hLo
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hHi, by omega, by rw [hq4]; exact hqP⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hLo, by omega, by rw [hq4]; exact hqP⟩)
    have hnat : QB2.card ≤
        ((b2HiSet (b2L Y) (b2M Y) (b2N Y)).filter fun n ↦ n % 8 = 1 ∧ (4 * n + 1).Prime).card +
        ((b2LoSet (b2L Y) (b2M Y) (b2N Y)).filter fun n ↦ n % 8 = 1 ∧ (4 * n + 1).Prime).card := by
      calc QB2.card = (QB2.image (fun q ↦ (q - 1) / 4)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact (Nat.cast_le.mpr hnat).trans (by push_cast; exact hB2)
  refine ⟨Qhi, ?_, fun q hq ↦ ?_⟩
  · have hcast : (Good.card : ℝ) ≤ (Qhi.card : ℝ) + (Qsmall.card : ℝ) + (Qlow.card : ℝ) +
        ((Qpow.card : ℝ) + (Qint.card : ℝ)) + (QB2.card : ℝ) := by
      have : (Good.card : ℝ) ≤ (Qhi.card : ℝ) + (Qsmall.card : ℝ) + (Qlow.card : ℝ) +
          (Qpow.card : ℝ) + (Qint.card : ℝ) + (QB2.card : ℝ) := by exact_mod_cast hQ_cover
      linarith
    linarith [hGood_lb, hQsmall_le, hQlow_le, hQpow_int_le, hQB2_le,
      show (1 / 200 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 -
        (4 / 1000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 -
        3 * ((1 / 10000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2) =
        (7 / 10000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 by ring,
      show (1 / 2000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 ≤
        (7 / 10000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 by
          have : 0 ≤ (cOdd / 16) * X / (Real.log X) ^ 2 := by positivity
          linarith [show (1 / 2000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 =
            (1 / 2000 : ℝ) * ((cOdd / 16) * X / (Real.log X) ^ 2) by ring,
            show (7 / 10000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 =
            (7 / 10000 : ℝ) * ((cOdd / 16) * X / (Real.log X) ^ 2) by ring]]
  · rcases Finset.mem_filter.mp hq with ⟨hqG, hq_big, hq15, hord_gtU, hnot_pow, hnot_int, hnot_hi, hnot_lo⟩
    rcases Finset.mem_filter.mp hqG with ⟨hqSq, hcard2⟩
    rcases Finset.mem_filter.mp hqSq with ⟨hqS1, hsq⟩
    rcases Finset.mem_filter.mp hqS1 with ⟨hqI, hqP, hq32, _⟩
    have hq8 : q ≡ 5 [MOD 8] := by change q % 8 = 5 % 8; omega
    obtain ⟨hord_eq, hn_dvd, hn_odd, hn_pos, hzsig⟩ := five_exact_order hqP hq8
    have hq4_eq : q / 4 = (q - 1) / 4 := by omega
    rw [hq4_eq] at hn_dvd
    have hn_gt1 : 1 < oddQuarterOrder q := five_large_order hqP hq8 hq15
    have hn_sq : Squarefree (oddQuarterOrder q) := hsq.squarefree_of_dvd hn_dvd
    have hn_card2 : (oddQuarterOrder q).primeFactors.card ≤ 2 :=
      (Finset.card_le_card (Nat.primeFactors_mono hn_dvd (by omega))).trans hcard2
    have hrough : ∀ r : ℕ, r.Prime → r ∣ (q - 1) / 4 → z₀ < r := hS1_rough q hqS1
    have hn_rough : ∀ r : ℕ, r.Prime → r ∣ oddQuarterOrder q → z₀ < r := fun r hr hrd ↦ hrough r hr (hrd.trans hn_dvd)
    have hq3 : q ≡ 2 [MOD 3] := by
      have h3ndvd_n : ¬ 3 ∣ (q - 1) / 4 := fun h3 ↦ by have := hrough 3 Nat.prime_three h3; omega
      have h3ndvd_q : ¬ 3 ∣ q := fun h3 ↦ by have := ((Nat.dvd_prime hqP).mp h3).resolve_left (by decide); omega
      change q % 3 = 2 % 3; omega
    have hht : oddQuarterOrder q + 4 ≤ (4 * oddQuarterOrder q).totient :=
      auri_totient_ge_add_four hn_odd hn_gt1 hn_sq hn_card2 fun r hr hrd ↦ by have := hn_rough r hr hrd; omega
    have hauri_rough : auriRough b (oddQuarterOrder q) := fun r hr hrd ↦ by
      have hb_le : 2 * b ≤ z₀ := hblog
      have := hn_rough r hr hrd; omega
    have hq_le : q ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hqI).2
    have hn_le_q4 : oddQuarterOrder q ≤ (q - 1) / 4 := Nat.le_of_dvd (by omega) hn_dvd
    have hhc : (oddQuarterOrder q).Prime → oddQuarterOrder q % 8 ≠ 1 → oddQuarterOrder q + 2 ≤ Npow := fun _ hne1 ↦ by
      have hne_full : oddQuarterOrder q ≠ (q - 1) / 4 := by intro heq; rw [heq] at hne1; omega
      obtain ⟨k, hk⟩ := hn_dvd
      have hk_gt1 : 1 < k := by
        by_contra h; have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> simp at hk <;> omega
      obtain ⟨r, hrP, hrk⟩ := Nat.exists_prime_and_dvd hk_gt1.ne'
      have hr_gt : z₀ < r := hrough r hrP (hk ▸ dvd_mul_of_dvd_right hrk _)
      have hk_ge : z₀ < k := lt_of_lt_of_le hr_gt (Nat.le_of_dvd (by omega) hrk)
      have hmul : oddQuarterOrder q * (4 * z₀) ≤ ⌊X⌋₊ := by
        have h1 : oddQuarterOrder q * z₀ ≤ (q - 1) / 4 := by rw [hk]; exact Nat.mul_le_mul_left _ hk_ge.le
        calc oddQuarterOrder q * (4 * z₀) = 4 * (oddQuarterOrder q * z₀) := by ring
          _ ≤ 4 * ((q - 1) / 4) := Nat.mul_le_mul_left 4 h1
          _ ≤ ⌊X⌋₊ := by omega
      have hdiv := (Nat.le_div_iff_mul_le (by omega)).mpr hmul
      dsimp only [Npow]; omega
    have h3fac : 3 ≤ (Nat.cyclotomicEval (4 * oddQuarterOrder q) 2).primeFactors.card :=
      auri_three_factors hn_odd hn_gt1 hn_sq hht hauri_rough hb_ge3 (by omega) hqP hq8 hq3
        hzsig.dvd_cyclotomicEval (by omega) hhc hnot_pow
    -- Prove `X ^ (5001 / 10000) < factorOrder q`:
    have hord_gt5001 : X ^ (5001 / 10000 : ℝ) < (factorOrder q : ℝ) :=
      chen_mod32_order_gt_5001 hlogX hX_pos hX1 hlog4 hq_le hq32 hsq hcard2 hord_eq hn_dvd
        hn_pos hn_gt1 hn_sq hq_big hord_gtU hnot_hi hnot_lo
    exact ⟨hqI, hqP, hq32, hsq, hcard2, hrough, hord_eq, hn_dvd, hord_gt5001, hnot_int, hord_eq ▸ h3fac⟩

/-- **Full order alternative (`chen_full_artin_or_auri_composite_5001`)**:
unconditionally (standard Lean axioms only), there exists `c > 0` such that for EVERY
sufficiently large `X`:
- **Either** at least `c * X / (Real.log X) ^ 2` primes `q ≤ X` (`q ≡ 5 (mod 32)`) have **`2` as
  a FULL Artin primitive root** (`factorOrder q = q - 1`, and `3 ≤ ω(Φ_{q - 1}(2))`),
- **Or** at least `c * X ^ (5001 / 10000) / (Real.log X) ^ 2` distinct **prime** exponents
  `X ^ (5001 / 10000) / 4 < p ≤ X` satisfy `3 ≤ (Nat.cyclotomicEval (4 * p) 2).primeFactors.card`. -/
theorem chen_full_artin_or_auri_composite_5001 :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in Filter.atTop,
      c * X / (Real.log X) ^ 2 ≤
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
          q.Prime ∧ q % 32 = 5 ∧ factorOrder q = q - 1 ∧
            3 ≤ (Nat.cyclotomicEval (q - 1) 2).primeFactors.card).card : ℝ) ∨
      c * X ^ (5001 / 10000 : ℝ) / (Real.log X) ^ 2 ≤
        (((Finset.Icc 1 ⌊X⌋₊).filter fun p : ℕ ↦
          p.Prime ∧ X ^ (5001 / 10000 : ℝ) / 4 < (p : ℝ) ∧
            3 ≤ (Nat.cyclotomicEval (4 * p) 2).primeFactors.card).card : ℝ) := by
  obtain ⟨c, hc, hHi⟩ := chen_high_order_mod32_supply
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [hHi, eventually_ge_atTop (Real.exp 64)] with X hG hXexp
  obtain ⟨Qhi, hQcard, hQprop⟩ := hG
  have hX_pos : 0 < X := (Real.exp_pos 64).trans_le hXexp
  let Qfull := Qhi.filter fun q ↦ factorOrder q = q - 1
  let Qprop := Qhi.filter fun q ↦ factorOrder q ≠ q - 1
  have hpart : (Qhi.card : ℝ) = (Qfull.card : ℝ) + (Qprop.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Qhi)
      (p := fun q ↦ factorOrder q = q - 1)).symm
  by_cases hbranch : (c / 2) * X / (Real.log X) ^ 2 ≤ (Qfull.card : ℝ)
  · left
    have hsub : Qfull ⊆ (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
        q.Prime ∧ q % 32 = 5 ∧ factorOrder q = q - 1 ∧
          3 ≤ (Nat.cyclotomicEval (q - 1) 2).primeFactors.card := fun q hq ↦ by
      have ⟨hqI, hqP, hq32, _, _, _, _, _, _, _, h3fac⟩ := hQprop q (Finset.mem_filter.mp hq).1
      have hfeq := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨hqI, hqP, hq32, hfeq, hfeq ▸ h3fac⟩
    exact hbranch.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
  · right
    have hQprop_lb : (c / 2) * X / (Real.log X) ^ 2 ≤ (Qprop.card : ℝ) := by
      linarith [show (c / 2) * X / (Real.log X) ^ 2 + (c / 2) * X / (Real.log X) ^ 2 =
        c * X / (Real.log X) ^ 2 by ring]
    let Mprop := Qprop.image oddQuarterOrder
    have hMprop_lb : (c / 2) * X ^ (5001 / 10000 : ℝ) / (Real.log X) ^ 2 ≤ (Mprop.card : ℝ) := by
      have hpartM : (Qprop.card : ℝ) = ∑ p ∈ Mprop, ((Qprop.filter fun q ↦ oddQuarterOrder q = p).card : ℝ) := by
        exact_mod_cast Finset.card_eq_sum_card_image oddQuarterOrder Qprop
      have hfib : ∀ p ∈ Mprop, ((Qprop.filter fun q ↦ oddQuarterOrder q = p).card : ℝ) ≤ X ^ (4999 / 10000 : ℝ) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨q₀, hq₀, rfl⟩
        have ⟨_, hq₀P, hq₀32, _, _, _, hord₀, hn₀, hgt₀, _, _⟩ := hQprop q₀ (Finset.mem_filter.mp hq₀).1
        have hm_pos : 1 ≤ factorOrder q₀ := by
          have := Nat.pos_of_dvd_of_pos hn₀ (by omega); omega
        have hsub : Qprop.filter (fun q ↦ oddQuarterOrder q = oddQuarterOrder q₀) ⊆
            (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦ 2 ≤ q ∧ factorOrder q₀ ∣ q - 1 := fun q hq ↦ by
          have ⟨hqI, hqP, hq32, _, _, _, hord_q, _, _, _, _⟩ := hQprop q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
          have hfeq := (Finset.mem_filter.mp hq).2
          have hord_eq' : factorOrder q = factorOrder q₀ := by rw [hord_q, hord₀, hfeq]
          exact Finset.mem_filter.mpr ⟨hqI, hqP.two_le, hord_eq' ▸ factorOrder_dvd_predecessor hqP (Nat.odd_iff.mpr (by omega))⟩
        calc ((Qprop.filter fun q ↦ oddQuarterOrder q = oddQuarterOrder q₀).card : ℝ)
            ≤ ((⌊X⌋₊ / factorOrder q₀ : ℕ) : ℝ) :=
              Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (card_dvd_sub_one_le hm_pos ⌊X⌋₊))
          _ ≤ X / (factorOrder q₀ : ℝ) := Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hX_pos.le) (by positivity))
          _ ≤ X / X ^ (5001 / 10000 : ℝ) := div_le_div_of_nonneg_left hX_pos.le (by positivity) hgt₀.le
          _ = X ^ (4999 / 10000 : ℝ) := by rw [div_eq_iff (by positivity), ← Real.rpow_add hX_pos]; norm_num
      have hsum : (Qprop.card : ℝ) ≤ (Mprop.card : ℝ) * X ^ (4999 / 10000 : ℝ) := by
        rw [hpartM]; exact (Finset.sum_le_sum hfib).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      have hdiv : (Qprop.card : ℝ) / X ^ (4999 / 10000 : ℝ) ≤ (Mprop.card : ℝ) :=
        (div_le_iff₀ (by positivity)).mpr hsum
      have hpow_eq : ((c / 2) * X / (Real.log X) ^ 2) / X ^ (4999 / 10000 : ℝ) =
          (c / 2) * X ^ (5001 / 10000 : ℝ) / (Real.log X) ^ 2 := by
        have hXsplit : X = X ^ (5001 / 10000 : ℝ) * X ^ (4999 / 10000 : ℝ) := by
          rw [← Real.rpow_add hX_pos]; norm_num
        have hlogX : 64 ≤ Real.log X := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 64) hXexp
        have hlog_ne : (Real.log X) ^ 2 ≠ 0 := by positivity
        have h4999_ne : X ^ (4999 / 10000 : ℝ) ≠ 0 := by positivity
        field_simp [hlog_ne, h4999_ne]
        rw [mul_comm, ← hXsplit]
      exact hpow_eq ▸ (div_le_div_of_nonneg_right hQprop_lb (by positivity)).trans hdiv
    have hsub_P : Mprop ⊆ (Finset.Icc 1 ⌊X⌋₊).filter fun p : ℕ ↦
        p.Prime ∧ X ^ (5001 / 10000 : ℝ) / 4 < (p : ℝ) ∧
          3 ≤ (Nat.cyclotomicEval (4 * p) 2).primeFactors.card := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      rcases Finset.mem_filter.mp hq with ⟨hqG, hne_full⟩
      have ⟨hqI, hqP, hq32, hsq, hcard2, _, hord_eq, hn_dvd, hgt, _, h3fac⟩ := hQprop q hqG
      have hn_pos : 0 < oddQuarterOrder q := Nat.pos_of_dvd_of_pos hn_dvd (by omega)
      have hgt4 : X ^ (5001 / 10000 : ℝ) / 4 < (oddQuarterOrder q : ℝ) := by
        have : (4 : ℝ) * (oddQuarterOrder q : ℝ) = (factorOrder q : ℝ) := by exact_mod_cast hord_eq.symm
        linarith
      have hn_gt1 : 1 < oddQuarterOrder q := by
        have : (1 : ℝ) < X ^ (5001 / 10000 : ℝ) / 4 := by
          rw [Real.rpow_def_of_pos hX_pos]
          have hlogX : 64 ≤ Real.log X := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 64) hXexp
          have h23 : (8 : ℝ) ≤ Real.exp 3 := by
            have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 3
            rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
          linarith [Real.exp_le_exp.mpr (by linarith : (3 : ℝ) ≤ Real.log X * (5001 / 10000))]
        exact_mod_cast (lt_trans this hgt4)
      have hn_ne_full : oddQuarterOrder q ≠ (q - 1) / 4 := fun heq ↦ hne_full (by rw [hord_eq, heq]; omega)
      have hp_prime : (oddQuarterOrder q).Prime := by
        obtain ⟨k, hk⟩ := hn_dvd
        have hk_gt1 : 1 < k := by
          by_contra h; have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl <;> simp at hk <;> omega
        obtain ⟨r, hrP, hrk⟩ := Nat.exists_prime_and_dvd hk_gt1.ne'
        have hr_ndvd : ¬ r ∣ oddQuarterOrder q := fun hrd ↦ hrP.not_isUnit (hsq r (hk ▸ mul_dvd_mul hrd hrk))
        have hssub : (oddQuarterOrder q).primeFactors ⊂ ((q - 1) / 4).primeFactors :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Nat.primeFactors_mono (hk ▸ dvd_mul_right _ _) (by omega), fun heq ↦ by
            have hrm : r ∈ ((q - 1) / 4).primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hrP, hk ▸ dvd_mul_of_dvd_right hrk _, by omega⟩
            rw [← heq] at hrm; exact hr_ndvd (Nat.dvd_of_mem_primeFactors hrm)⟩
        have hlt2 := Finset.card_lt_card hssub
        have hcard1 : (oddQuarterOrder q).primeFactors.card = 1 := by
          have hge1 : 1 ≤ (oddQuarterOrder q).primeFactors.card :=
            Finset.card_pos.mpr ⟨Nat.minFac (oddQuarterOrder q),
              Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn_gt1.ne', Nat.minFac_dvd _, hn_pos.ne'⟩⟩
          omega
        obtain ⟨r0, hr0_eq⟩ := Finset.card_eq_one.mp hcard1
        have hr0P := Nat.prime_of_mem_primeFactors (hr0_eq ▸ Finset.mem_singleton_self r0)
        have hn_sq := hsq.squarefree_of_dvd (hk ▸ dvd_mul_right _ _)
        have heq_r0 : oddQuarterOrder q = r0 := by
          have := Nat.prod_primeFactors_of_squarefree hn_sq
          rw [hr0_eq, Finset.prod_singleton] at this; exact this.symm
        exact heq_r0 ▸ hr0P
      have hle_X : oddQuarterOrder q ≤ ⌊X⌋₊ :=
        (Nat.le_of_dvd (by omega) hn_dvd).trans ((by omega : (q - 1) / 4 ≤ q).trans (Finset.mem_Icc.mp hqI).2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_pos, hle_X⟩, hp_prime, hgt4, hord_eq ▸ h3fac⟩
    exact hMprop_lb.trans (Nat.cast_le.mpr (Finset.card_le_card hsub_P))

/-- **Theorem 2, indices congruent to four modulo eight (`chen_aurifeuillean_p2_gt_sqrt`)**:
unconditionally (standard Lean axioms only), there exists `c > 0` such that eventually for
large `X`, at least `c * X ^ (5001 / 10000) / (Real.log X) ^ 2` distinct normalized cyclotomic
values `primitiveValue m` with `0 < m < X`, `m % 8 = 4`, `m.primeFactors.card ≤ 3`, and
`X ^ (5001 / 10000) < m` satisfy `3 ≤ (primitiveValue m).primeFactors.card`. -/
theorem chen_aurifeuillean_p2_gt_sqrt :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in Filter.atTop,
      c * X ^ (5001 / 10000 : ℝ) / (Real.log X) ^ 2 ≤
        (((((Finset.range ⌈X⌉₊).filter fun m : ℕ ↦
          0 < m ∧ m % 8 = 4 ∧ m.primeFactors.card ≤ 3 ∧
            X ^ (5001 / 10000 : ℝ) < (m : ℝ)).image
          primitiveValue).filter fun v : ℕ ↦ 3 ≤ v.primeFactors.card).card : ℝ) := by
  obtain ⟨c, hc, hHi⟩ := chen_high_order_mod32_supply
  refine ⟨c, hc, ?_⟩
  filter_upwards [hHi, eventually_ge_atTop (Real.exp 64)] with X hG hXexp
  obtain ⟨Qhi, hQcard, hQprop⟩ := hG
  have hX_pos : 0 < X := (Real.exp_pos 64).trans_le hXexp
  let Mhi := Qhi.image factorOrder
  have hMhi_lb : c * X ^ (5001 / 10000 : ℝ) / (Real.log X) ^ 2 ≤ (Mhi.card : ℝ) := by
    have hpart : (Qhi.card : ℝ) = ∑ m ∈ Mhi, ((Qhi.filter fun q ↦ factorOrder q = m).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_image factorOrder Qhi
    have hfib : ∀ m ∈ Mhi, ((Qhi.filter fun q ↦ factorOrder q = m).card : ℝ) ≤ X ^ (4999 / 10000 : ℝ) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨q₀, hq₀, rfl⟩
      have ⟨_, _, hq₀32, _, _, _, hord₀, hn₀, hgt₀, _, _⟩ := hQprop q₀ hq₀
      have hm_pos : 1 ≤ factorOrder q₀ := by have := Nat.pos_of_dvd_of_pos hn₀ (by omega); omega
      have hsub : Qhi.filter (fun q ↦ factorOrder q = factorOrder q₀) ⊆
          (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦ 2 ≤ q ∧ factorOrder q₀ ∣ q - 1 := fun q hq ↦ by
        have ⟨hqI, hqP, hq32, _, _, _, _, _, _, _, _⟩ := hQprop q (Finset.mem_filter.mp hq).1
        have hfeq := (Finset.mem_filter.mp hq).2
        exact Finset.mem_filter.mpr ⟨hqI, hqP.two_le, hfeq ▸ factorOrder_dvd_predecessor hqP (Nat.odd_iff.mpr (by omega))⟩
      calc ((Qhi.filter fun q ↦ factorOrder q = factorOrder q₀).card : ℝ)
          ≤ ((⌊X⌋₊ / factorOrder q₀ : ℕ) : ℝ) :=
            Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (card_dvd_sub_one_le hm_pos ⌊X⌋₊))
        _ ≤ X / (factorOrder q₀ : ℝ) := Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hX_pos.le) (by positivity))
        _ ≤ X / X ^ (5001 / 10000 : ℝ) := div_le_div_of_nonneg_left hX_pos.le (by positivity) hgt₀.le
        _ = X ^ (4999 / 10000 : ℝ) := by rw [div_eq_iff (by positivity), ← Real.rpow_add hX_pos]; norm_num
    have hsum : (Qhi.card : ℝ) ≤ (Mhi.card : ℝ) * X ^ (4999 / 10000 : ℝ) := by
      rw [hpart]; exact (Finset.sum_le_sum hfib).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hdiv : (Qhi.card : ℝ) / X ^ (4999 / 10000 : ℝ) ≤ (Mhi.card : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr hsum
    have hpow_eq : (c * X / (Real.log X) ^ 2) / X ^ (4999 / 10000 : ℝ) =
        c * X ^ (5001 / 10000 : ℝ) / (Real.log X) ^ 2 := by
      have hXsplit : X = X ^ (5001 / 10000 : ℝ) * X ^ (4999 / 10000 : ℝ) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      have hlogX : 64 ≤ Real.log X := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 64) hXexp
      have hlog_ne : (Real.log X) ^ 2 ≠ 0 := by positivity
      have h4999_ne : X ^ (4999 / 10000 : ℝ) ≠ 0 := by positivity
      field_simp [hlog_ne, h4999_ne]
      rw [mul_comm, ← hXsplit]
    exact hpow_eq ▸ (div_le_div_of_nonneg_right hQcard (by positivity)).trans hdiv
  have hinj_pv : Set.InjOn primitiveValue (Mhi : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hm₁) with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hm₂) with ⟨q₂, hq₂, rfl⟩
    have ⟨_, hq₁P, hq₁32, _, _, _, hord₁, hn₁, _, hi₁, _⟩ := hQprop q₁ hq₁
    have ⟨_, hq₂P, hq₂32, _, _, _, hord₂, hn₂, _, hi₂, _⟩ := hQprop q₂ hq₂
    have h1pos : 0 < factorOrder q₁ := by have := Nat.pos_of_dvd_of_pos hn₁ (by omega); omega
    have h2pos : 0 < factorOrder q₂ := by have := Nat.pos_of_dvd_of_pos hn₂ (by omega); omega
    exact order_eq_of_primitiveValue_eq h1pos h2pos hq₁P hq₂P rfl rfl hi₁ hi₂ heq
  have hmaps_pv : Mhi.image primitiveValue ⊆
      (((Finset.range ⌈X⌉₊).filter fun m : ℕ ↦
        0 < m ∧ m % 8 = 4 ∧ m.primeFactors.card ≤ 3 ∧
          X ^ (5001 / 10000 : ℝ) < (m : ℝ)).image primitiveValue).filter
        fun v : ℕ ↦ 3 ≤ v.primeFactors.card := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
    rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
    have ⟨hqI, _, hq32, _, hcard2, _, hord_eq, hn_dvd, hgt, hnot_int, h3fac⟩ := hQprop q hq
    have hn_pos : 0 < oddQuarterOrder q := Nat.pos_of_dvd_of_pos hn_dvd (by omega)
    have hn_le : oddQuarterOrder q ≤ (q - 1) / 4 := Nat.le_of_dvd (by omega) hn_dvd
    have hm_lt_ceil : factorOrder q < ⌈X⌉₊ := by
      have hq_le : (q : ℝ) ≤ X := (Nat.cast_le.mpr (Finset.mem_Icc.mp hqI).2).trans (Nat.floor_le hX_pos.le)
      have : (factorOrder q : ℝ) < (q : ℝ) := Nat.cast_lt.mpr (by omega)
      exact Nat.lt_ceil.mpr (by linarith)
    have hm_mod8 : factorOrder q % 8 = 4 := by
      have hn_odd : Odd (oddQuarterOrder q) :=
        (Nat.odd_iff.mpr (by omega : ((q - 1) / 4) % 2 = 1)).of_dvd_nat hn_dvd
      rcases hn_odd with ⟨t, ht⟩; omega
    have hm_card3 : (factorOrder q).primeFactors.card ≤ 3 := by
      have hn_card2 : (oddQuarterOrder q).primeFactors.card ≤ 2 :=
        (Finset.card_le_card (Nat.primeFactors_mono hn_dvd (by omega))).trans hcard2
      rw [hord_eq, Nat.primeFactors_mul (by decide : (4 : ℕ) ≠ 0) hn_pos.ne']
      have h4f : (4 : ℕ).primeFactors = {2} := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.primeFactors_pow _ (by decide), Nat.prime_two.primeFactors]
      rw [h4f]
      exact (Finset.card_union_le _ _).trans (by simp; omega)
    have hpf_pv : 3 ≤ (primitiveValue (factorOrder q)).primeFactors.card := by
      rw [primitiveValue_eq_cyclotomicEval_of_not_intrinsic hnot_int]; exact h3fac
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨factorOrder q, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hm_lt_ceil, by omega, hm_mod8, hm_card3, hgt⟩, rfl⟩, hpf_pv⟩
  exact hMhi_lb.trans (by exact_mod_cast (Finset.card_image_of_injOn hinj_pv).symm.le.trans (Finset.card_le_card hmaps_pv))

end MersennePrimes.ChenArtinDichotomy5001
