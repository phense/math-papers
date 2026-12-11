import EulerIdonealNumbers.PrimePowers
import Weinberger.Character
import Weinberger.GRH
import Erdos985.Analytic.Principal
import PaperLib.NumberTheory.RiemannHypothesis.Generalized

/-!
# Lower bounds for the weight of small split primes

Use the two smoothed estimates for Dirichlet characters, without importing
the large-discriminant theorem or a finite exclusion certificate.
-/

open ArithmeticFunction Finset Erdos985

namespace MathPapers.EulerIdonealNumbers

theorem nonvanishing_of_grh (h : GeneralizedRiemannHypothesis) :
    DirichletLNonvanishingRightOfHalf := by
  intro N _ χ s hs hχ
  rcases hχ with hχ | hs'
  · exact h.LFunction_ne_zero_of_half_lt_re_of_ne_one hχ hs
  · exact h.LFunction_ne_zero_of_half_lt_re χ hs hs'

open scoped Classical in
/-- Riesz weight of the odd unramified primes below x at which -n is a square. -/
noncomputable def splitWeight (n x : ℕ) : ℝ :=
  ∑ p ∈ range x, if p.Prime ∧ ¬ p ∣ 2 * n ∧ IsSquare (-(n : ZMod p))
    then weight x p else 0

private theorem ramified {n : ℕ} (hn : 0 < n) (x : ℕ) :
    (∑ p ∈ range x, if p.Prime ∧ p ∣ 2 * n then Real.log p else 0) ≤
      Real.log (2 * (n : ℝ)) := by
  rw [← sum_filter]
  have hs : ((range x).filter fun p ↦ p.Prime ∧ p ∣ 2 * n) ⊆ (2 * n).primeFactors :=
    fun p hp ↦ Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2, by omega⟩
  calc
    _ ≤ ∑ p ∈ (2 * n).primeFactors, Real.log p :=
      sum_le_sum_of_subset_of_nonneg hs fun p hp _ ↦
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    _ = Real.log ((∏ p ∈ (2 * n).primeFactors, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      exact fun p hp ↦ by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    _ ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log (by exact_mod_cast prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos)
        (by exact_mod_cast Nat.le_of_dvd (by omega : 0 < 2 * n) (Nat.prod_primeFactors_dvd _))

private theorem inert {n p : ℕ} [NeZero n] (hp : p.Prime) (hd : ¬ p ∣ 2 * n)
    (hs : ¬ IsSquare (-(n : ZMod p))) :
    (Weinberger.kroneckerChar n).primitiveCharacter p = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; exact hd (by omega)
  have hpn : ¬ p ∣ n := fun h ↦ hd (h.mul_left 2)
  have hc : p.Coprime (4 * n) :=
    ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_right 2 |>.mul_right
      (hp.coprime_iff_not_dvd.mpr hpn)
  have he := DirichletCharacter.primitiveCharacter_apply_of_isCoprime
    (Weinberger.kroneckerChar n) (a := (p : ℤ))
    (by exact_mod_cast Nat.isCoprime_iff_coprime.mpr hc)
  have hl : legendreSym p (-(n : ℤ)) = -1 := by
    rw [legendreSym.eq_neg_one_iff]
    push_cast
    exact hs
  rw [Int.cast_natCast, Int.cast_natCast, Weinberger.kroneckerChar_prime n hp2 hpn, hl] at he
  simpa using he

private theorem re_bach {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℕ) :
    (bachSum χ x).re = ∑ m ∈ range x, weight x m * (χ m).re := by
  rw [bachSum, Complex.re_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  have he : (↑(Λ m : ℝ) : ℂ) * (1 - (m : ℂ) / x) = (weight x m : ℂ) := by
    unfold weight
    push_cast
    rfl
  rw [mul_right_comm, he, Complex.re_ofReal_mul]

private theorem upper {n : ℕ} [NeZero n] (t : ℕ) :
    mean (t * t) + (bachSum (Weinberger.kroneckerChar n).primitiveCharacter (t * t)).re ≤
      2 * (splitWeight n (t * t) + Real.log (2 * (n : ℝ)) + 8 / 3 * mean t) := by
  classical
  let ψ := (Weinberger.kroneckerChar n).primitiveCharacter
  let x := t * t
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add le_rfl (ramified (NeZero.pos n) x)) (prime_power_bound t)) (by norm_num : (0 : ℝ) ≤ 2))
  rw [re_bach, mean, splitWeight, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
    Finset.mul_sum]
  apply sum_le_sum
  intro p hpx
  have hw := weight_nonneg (mem_range.mp hpx)
  have hc : (ψ p).re ≤ 1 := (Complex.re_le_norm _).trans (ψ.norm_le_one _)
  have hu : weight x p + weight x p * (ψ p).re ≤ 2 * weight x p :=
    by nlinarith [mul_le_mul_of_nonneg_left hc hw]
  by_cases hp : p.Prime
  · by_cases hd : p ∣ 2 * n
    · simp only [hp, hd, not_true_eq_false, false_and, and_false, true_and,
        ite_true, ite_false, zero_add, add_zero]
      apply hu.trans
      have hl := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp.one_le)
      unfold weight
      rw [vonMangoldt_apply_prime hp]
      gcongr
      exact mul_le_of_le_one_right hl (sub_le_self _ (by positivity))
    · by_cases hs : IsSquare (-(n : ZMod p))
      · simpa only [hp, hd, hs, not_false_eq_true, true_and, ite_true, ite_false, add_zero] using hu
      · simp [hp, hd, hs, inert hp hd hs]
  · simpa only [hp, false_and, ite_false, zero_add] using hu

private theorem lower (h : DirichletLNonvanishingRightOfHalf)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    {x : ℕ} (hx : 1 ≤ x) :
    -((Real.sqrt x + 2 + 3 / x) * ((2 / 3) * (Real.log q + 5 / 3)) +
      (Real.log x + 1) + 0.6) ≤ (bachSum χ x).re := by
  by_cases he : χ = 1
  · rw [re_bach, he]
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
    apply le_trans (neg_nonpos.mpr (by have := Real.log_nonneg hq; have := Real.log_nonneg hx'; positivity))
    refine sum_nonneg fun m hm ↦ mul_nonneg (weight_nonneg (mem_range.mp hm)) ?_
    by_cases hm' : IsUnit (m : ZMod q)
    · rw [MulChar.one_apply hm']; simp
    · rw [MulChar.map_nonunit _ hm']; simp
  · exact (neg_le_neg (Weinberger.bach_primitive_of_GRH h hp he x hx)).trans
      ((neg_le_neg (Complex.abs_re_le_norm _)).trans (neg_abs_le _))

/-- Uniform inequality before any numerical cutoff. The modulus of the inducing
character may be strictly smaller than 4n. -/
theorem splitWeight_inequality (h : GeneralizedRiemannHypothesis)
    {n t : ℕ} (hn : 0 < n) (ht : 1 ≤ t) :
    (t : ℝ) ^ 2 / 2 - t / 20 - 3 -
      ((t + 2 + 3 / (t : ℝ) ^ 2) * (2 / 3 * (Real.log (4 * (n : ℝ)) + 5 / 3)) +
       Real.log ((t : ℝ) ^ 2) + 1.6) ≤
      2 * (splitWeight n (t * t) + Real.log (2 * (n : ℝ)) +
        8 / 3 * (t / 2 + Real.sqrt t / 20 + 3)) := by
  have : NeZero n := ⟨hn.ne'⟩
  let χ := Weinberger.kroneckerChar n
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hx : 1 ≤ t * t := Nat.mul_pos ht ht
  have hg := nonvanishing_of_grh h
  have hmean (x : ℕ) (hx : 1 ≤ x) :
      |mean x - (x : ℝ) / 2| ≤ Real.sqrt x / 20 + 3 :=
    Analytic.bach_principal_of_GRH hg x hx
  have h1 := (abs_le.mp (hmean (t * t) hx)).1
  have h2 := (abs_le.mp (hmean t ht)).2
  have h3 := lower hg _ χ.primitiveCharacter_isPrimitive hx
  have h4 := upper (n := n) t
  rw [Nat.cast_mul, ← sq, Real.sqrt_sq (by positivity)] at h1 h3
  have hl : Real.log χ.conductor ≤ Real.log (4 * (n : ℝ)) :=
    Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero)
      (by exact_mod_cast Nat.le_of_dvd (by omega : 0 < 4 * n) χ.conductor_dvd_level)
  have he := mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ (t : ℝ) + 2 + 3 / (t : ℝ) ^ 2)
  change mean (t * t) + (bachSum χ.primitiveCharacter (t * t)).re ≤ _ at h4
  linarith only [h1, h2, h3, h4, he]

private theorem tangent {y : ℝ} (hy : 0 < y) : Real.log y ≤ y / 32 + 2.47 := by
  have hh := Real.log_le_sub_one_of_pos (show 0 < y / 2 ^ 5 by positivity)
  rw [Real.log_div hy.ne' (by positivity), Real.log_pow] at hh
  norm_num at hh
  linarith [Real.log_two_lt_d9]

private theorem numeric {t n : ℝ} (ht : 34 ≤ t) (hn : 0 < n) (hu : n < (t + 1) ^ 4) :
    2 * (t ^ 2 / 256 + Real.log (2 * n) + 8 / 3 * (t / 2 + Real.sqrt t / 20 + 3)) ≤
      t ^ 2 / 2 - t / 20 - 3 -
      ((t + 2 + 3 / t ^ 2) * (2 / 3 * (Real.log (4 * n) + 5 / 3)) +
       Real.log (t ^ 2) + 1.6) := by
  have ht0 : 0 < t := by linarith
  have hlog : Real.log n ≤ t / 8 + 10.01 := by
    have hh := Real.log_le_log hn hu.le
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith [tangent (show 0 < t + 1 by positivity)]
  have h4 : Real.log (4 * n) ≤ t / 8 + 11.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_mul (by norm_num) hn.ne', Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have h2 : Real.log (2 * n) ≤ t / 8 + 11 := by
    rw [Real.log_mul (by norm_num) hn.ne']
    linarith [Real.log_two_lt_d9]
  have hs : Real.sqrt t ≤ t / 5 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  have hdiv : 3 / t ^ 2 ≤ 0.01 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hprod : (t + 2 + 3 / t ^ 2) * (2 / 3 * (Real.log (4 * n) + 5 / 3)) ≤
      (t + 2 + 0.01) * (2 / 3 * (t / 8 + 11.4 + 5 / 3)) := by
    apply le_trans (b := (t + 2 + 3 / t ^ 2) * (2 / 3 * (t / 8 + 11.4 + 5 / 3)))
    · gcongr
    · gcongr
  rw [Real.log_pow]
  norm_num
  nlinarith only [ht, hprod, h2, hs, tangent ht0, sq_nonneg (t - 34)]

/-- A positive proportion of the weight at scale t² comes from split primes. -/
theorem splitWeight_lower (h : GeneralizedRiemannHypothesis)
    {n t : ℕ} (hn : 0 < n) (ht : 34 ≤ t) (hu : n < (t + 1) ^ 4) :
    (t : ℝ) ^ 2 / 256 ≤ splitWeight n (t * t) := by
  have hb := numeric (t := t) (n := n) (by exact_mod_cast ht) (by positivity)
    (by exact_mod_cast hu)
  linarith only [hb.trans (splitWeight_inequality h hn (by omega : 1 ≤ t))]

theorem exists_split_of_grh (h : GeneralizedRiemannHypothesis)
    {n : ℕ} (hn : 34 ^ 4 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 2 * n ∧ p * p < n ∧ IsSquare (-(n : ZMod p)) := by
  classical
  let t := n.sqrt.sqrt
  have ht : 34 ≤ t := by
    rw [show t = n.sqrt.sqrt from rfl, Nat.le_sqrt, Nat.le_sqrt]
    exact hn
  have hl : (t * t) * (t * t) ≤ n := Nat.le_sqrt.mp (Nat.sqrt_le _)
  have hu : n < (t + 1) ^ 4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, sq, sq, ← Nat.sqrt_lt, ← Nat.sqrt_lt]
    exact Nat.lt_succ_self _
  have ht0 : 0 < t := by omega
  have hw : 0 < splitWeight n (t * t) :=
    lt_of_lt_of_le (by positivity)
      (splitWeight_lower h (by omega) ht hu)
  by_contra! hno
  apply hw.ne'
  unfold splitWeight
  apply sum_eq_zero
  intro p hp
  have hl' := lt_of_lt_of_le (Nat.mul_self_lt_mul_self (mem_range.mp hp)) hl
  split
  next he => exact (hno p he.1 he.2.1 hl' he.2.2).elim
  next => rfl

end MathPapers.EulerIdonealNumbers
