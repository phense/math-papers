module

public import checks.focused.LinearSieveElementary
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
public import TauCeti.Analysis.SpecialFunctions.LogIntegral
import PaperLib.NumberTheory.Sieve.CompositeConductorBV
import PaperLib.NumberTheory.Sieve.FullBombieriVinogradov
import PaperLib.NumberTheory.Sieve.ProgressionAsymptotic
import PaperLib.NumberTheory.Sieve.LogIntegralEquidistribution
import PaperLib.NumberTheory.Sieve.TypeIIPerron
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

/-!
# Chen Switching Bilinear Bombieri–Vinogradov and Term-3 Upper Bound

Establishes the unconditional switching upper bound for Chen's Term-3 prime triples
$q = 2 p_1 p_2 p_3 + 1 \le X$ with $q \equiv 7 \pmod 8$ and
$X^{1/8} < p_1 \le X^{1/3} < p_2 < p_3$, strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. Exact bilinear factorization $m = p_1 \cdot (p_2 p_3)$ on `chenTripleSet z₀ y₀ N` (with
   no coupling between $p_1$ and $p_2 p_3$ other than $p_1 (p_2 p_3) \le N$).
2. Full-moduli Bombieri–Vinogradov theorem `exists_chenTriple_bombieri_vinogradov` up to level
   $Q = \lfloor X^{1/2 - \varepsilon} \rfloor_+$, combining small-conductor Siegel–Walfisz,
   `LargeSieve.compositeModulus_globalBilinear_le` at $M_{\min} = z_0$, $M_* = N / z_0$, and a
   depth-2 inclusion-exclusion + `LargeSieve.largeSieve_Ioc_four_mul_le` bound for imprimitive
   conductors.
3. Elementary zero-`MeasureTheory` upper bound `chenTripleSet_card_upper` using Mertens'
   reciprocal-prime bound, a telescoping exact antiderivative for the $p_2$-sum, and a 100-step
   integer-certified Padé upper bound (`< 3684 / 10000`) for $\int_{1/8}^{1/3}
   \frac{\log(2 - 3\alpha)}{\alpha(1 - \alpha)}\,d\alpha$.
4. Main switching upper bound `chen_term3_upper` applying
   `LinearSieve.exists_linear_sieve_upper` at $R = \lfloor X^{1/4} \rfloor_+$,
   $D = X^{1/2 - \delta}$.
-/

public section
noncomputable section

namespace MersennePrimes.ChenSwitching

open Real Finset Filter MersennePrimes.LinearSieve MersennePrimes.Goldfeld
open scoped Classical Topology DirichletCharacter

/-! ### 1. Chen Triple Set, Unique Bilinear Factorization, and Character Orthogonality -/

/-- A positive integer `n` is a Chen `(z₀, y₀)`-triple if `n = p₁ * p₂ * p₃` for primes
`z₀ < p₁ ≤ y₀ < p₂ < p₃`. -/
@[expose] def IsChenTriple (z₀ y₀ n : ℕ) : Prop :=
  ∃ p₁ p₂ p₃ : ℕ,
    p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ z₀ < p₁ ∧ p₁ ≤ y₀ ∧ y₀ < p₂ ∧ p₂ < p₃ ∧
    n = p₁ * p₂ * p₃

/-- The finite set of Chen triples `n ≤ N` with cutoffs `z₀, y₀`. -/
@[expose] def chenTripleSet (z₀ y₀ N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (IsChenTriple z₀ y₀)

/-- Count of Chen triples `n ∈ chenTripleSet z₀ y₀ N` congruent to `a` modulo `q`. -/
@[expose] def chenTripleModCount (z₀ y₀ N q a : ℕ) : ℕ :=
  ((chenTripleSet z₀ y₀ N).filter fun n ↦ n % q = a % q).card

/-- Maximum coprime residue discrepancy for `chenTripleSet z₀ y₀ N` modulo `q`. -/
@[expose] def chenTripleDiscrepancy (z₀ y₀ N q : ℕ) : ℝ :=
  ((((Finset.range q).filter (·.Coprime q)).sup fun a : ℕ ↦
    Real.toNNReal |(chenTripleModCount z₀ y₀ N q a : ℝ) -
      ((chenTripleSet z₀ y₀ N).card : ℝ) / (q.totient : ℝ)| : NNReal) : ℝ)

lemma chenTripleDiscrepancy_nonneg (z₀ y₀ N q : ℕ) :
    0 ≤ chenTripleDiscrepancy z₀ y₀ N q := NNReal.coe_nonneg _

private lemma sum_Ioc_inv_sq_le {a b : ℕ} (ha : 1 ≤ a) :
    ∑ p ∈ Finset.Ioc a b, ((p : ℝ) ^ 2)⁻¹ ≤ 2 / (a : ℝ) := by
  by_cases hlt : a < b
  · have hsum_le : ∑ p ∈ Finset.Ioc a b, ((p : ℝ) ^ 2)⁻¹ ≤
        ∑ p ∈ Finset.Ioc a b, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp2 : 2 ≤ p := by have := (Finset.mem_Ioc.mp hp).1; omega
      have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hrew : 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / (((p : ℝ) - 1) * (p : ℝ)) := by
        field_simp [hp1_pos.ne', hp_pos.ne']; ring
      rw [hrew, ← one_div]
      exact one_div_le_one_div_of_le (mul_pos hp1_pos hp_pos) (by nlinarith)
    have htel : ∀ n : ℕ, a + 1 ≤ n →
        ∑ p ∈ Finset.Ioc a n, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) =
          1 / (a : ℝ) - 1 / (n : ℝ) := fun n hn ↦ by
      induction n, hn using Nat.le_induction with
      | base =>
        rw [show Finset.Ioc a (a + 1) = {a + 1} by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega, Finset.sum_singleton]
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      | succ k hk ih =>
        have hsp : Finset.Ioc a (k + 1) = Finset.Ioc a k ∪ {k + 1} := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_singleton]; omega
        rw [hsp, Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp)),
          Finset.sum_singleton, ih]
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; ring
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have hb_nn : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    have h12 : 1 / (a : ℝ) ≤ 2 / (a : ℝ) := div_le_div_of_nonneg_right (by norm_num) ha_pos.le
    linarith [hsum_le, htel b hlt]
  · rw [Finset.Ioc_eq_empty hlt, Finset.sum_empty]; positivity

lemma sum_Icc_inv_le_log_add_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ ≤ Real.log (n : ℝ) + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hstep : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : (k : ℝ) / ((k : ℝ) + 1) - 1 = -((k : ℝ) + 1)⁻¹ := by
        field_simp [hk1_pos.ne']; ring
      rw [Nat.cast_add, Nat.cast_one]; linarith
    linarith

lemma abs_chenTripleModCount_sub_le_discrepancy {z₀ y₀ N q a : ℕ} (hq : 1 ≤ q)
    (hcop : a.Coprime q) :
    |(chenTripleModCount z₀ y₀ N q a : ℝ) -
      ((chenTripleSet z₀ y₀ N).card : ℝ) / (q.totient : ℝ)| ≤
      chenTripleDiscrepancy z₀ y₀ N q := by
  have hmod_lt : a % q < q := Nat.mod_lt a (by omega)
  have hmod_cop : (a % q).Coprime q := by
    rw [Nat.Coprime]
    exact (Nat.gcd_rec q a).symm.trans (Nat.gcd_comm q a ▸ hcop)
  have hmem : a % q ∈ (Finset.range q).filter (·.Coprime q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmod_lt, hmod_cop⟩
  have hcnt : chenTripleModCount z₀ y₀ N q a = chenTripleModCount z₀ y₀ N q (a % q) := by
    simp [chenTripleModCount]
  rw [hcnt, chenTripleDiscrepancy]
  have hle := Finset.le_sup (f := fun b : ℕ ↦ Real.toNNReal |(chenTripleModCount z₀ y₀ N q b : ℝ) -
    ((chenTripleSet z₀ y₀ N).card : ℝ) / (q.totient : ℝ)|) hmem
  exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr hle)

private lemma isChenTriple_unique {y₀ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₃ : q₃.Prime)
    (h12 : p₁ ≤ y₀) (_h2 : y₀ < p₂) (h23 : p₂ < p₃)
    (h12' : q₁ ≤ y₀) (h2' : y₀ < q₂) (h23' : q₂ < q₃)
    (heq : p₁ * p₂ * p₃ = q₁ * q₂ * q₃) :
    p₁ = q₁ ∧ p₂ = q₂ ∧ p₃ = q₃ := by
  have hp₁_dvd : p₁ ∣ q₁ * q₂ * q₃ := heq ▸ ⟨p₂ * p₃, by ring⟩
  have hp₁_eq : p₁ = q₁ := by
    rcases hp₁.dvd_mul.mp hp₁_dvd with h12q | h3q
    · rcases hp₁.dvd_mul.mp h12q with h1q | h2q
      · exact ((Nat.dvd_prime hq₁).mp h1q).resolve_left hp₁.ne_one
      · have := ((Nat.dvd_prime hq₂).mp h2q).resolve_left hp₁.ne_one; omega
    · have := ((Nat.dvd_prime hq₃).mp h3q).resolve_left hp₁.ne_one; omega
  subst hp₁_eq
  have hmul : p₂ * p₃ = q₂ * q₃ := by
    have : p₁ * (p₂ * p₃) = p₁ * (q₂ * q₃) := by linarith
    exact Nat.mul_left_cancel hp₁.pos this
  have hp₂_dvd : p₂ ∣ q₂ * q₃ := hmul ▸ dvd_mul_right p₂ p₃
  rcases hp₂.dvd_mul.mp hp₂_dvd with h2q | h3q
  · have e2 : p₂ = q₂ := ((Nat.dvd_prime hq₂).mp h2q).resolve_left hp₂.ne_one
    subst e2; exact ⟨rfl, rfl, Nat.mul_left_cancel hp₂.pos hmul⟩
  · have e23 : p₂ = q₃ := ((Nat.dvd_prime hq₃).mp h3q).resolve_left hp₂.ne_one
    have hq₂_dvd : q₂ ∣ p₂ * p₃ := hmul.symm ▸ dvd_mul_right q₂ q₃
    rcases hq₂.dvd_mul.mp hq₂_dvd with hq2p2 | hq2p3
    · have := ((Nat.dvd_prime hp₂).mp hq2p2).resolve_left hq₂.ne_one; omega
    · have := ((Nat.dvd_prime hp₃).mp hq2p3).resolve_left hq₂.ne_one; omega

private lemma isChenTriple_prime_dvd_iff {p₁ p₂ p₃ p : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp : p.Prime) :
    p ∣ p₁ * p₂ * p₃ ↔ p = p₁ ∨ p = p₂ ∨ p = p₃ := by
  constructor
  · intro h
    rcases hp.dvd_mul.mp h with h12 | h3
    · rcases hp.dvd_mul.mp h12 with h1 | h2
      · exact Or.inl (((Nat.dvd_prime hp₁).mp h1).resolve_left hp.ne_one)
      · exact Or.inr (Or.inl (((Nat.dvd_prime hp₂).mp h2).resolve_left hp.ne_one))
    · exact Or.inr (Or.inr (((Nat.dvd_prime hp₃).mp h3).resolve_left hp.ne_one))
  · rintro (rfl | rfl | rfl)
    · exact ⟨p₂ * p₃, by ring⟩
    · exact ⟨p₁ * p₃, by ring⟩
    · exact ⟨p₁ * p₂, by ring⟩

/-- Left bilinear coefficient for Chen triples: indicator of primes `p₁ ∈ (z₀, y₀]`. -/
private def chenAlpha (z₀ y₀ : ℕ) (m : ℕ) : ℂ :=
  if m.Prime ∧ z₀ < m ∧ m ≤ y₀ then 1 else 0

/-- Right bilinear coefficient for Chen triples: indicator of `r = p₂ * p₃ ≤ M_star`
with primes `y₀ < p₂ < p₃`. -/
private def chenBeta (y₀ M_star : ℕ) (r : ℕ) : ℂ :=
  if r ≤ M_star ∧ ∃ p₂ p₃ : ℕ, p₂.Prime ∧ p₃.Prime ∧ y₀ < p₂ ∧ p₂ < p₃ ∧ r = p₂ * p₃
  then 1 else 0

/-- Bilinear character sum matching `chenTripleSet z₀ y₀ N`. -/
private def chenBilinearSum (z₀ y₀ N M_star : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ m ∈ Finset.Icc 1 N, ∑ r ∈ (Finset.Icc 1 N).filter (fun r ↦ m * r ≤ N),
    chenAlpha z₀ y₀ m * chenBeta y₀ M_star r * χ ((m * r : ℕ) : ZMod d)

private lemma chenAlpha_norm_le_one (z₀ y₀ m : ℕ) : ‖chenAlpha z₀ y₀ m‖ ≤ 1 := by
  dsimp only [chenAlpha]; split_ifs <;> simp

private lemma chenBeta_norm_le_one (y₀ M_star r : ℕ) : ‖chenBeta y₀ M_star r‖ ≤ 1 := by
  dsimp only [chenBeta]; split_ifs <;> simp

private lemma sum_chenTripleSet_eq_bilinear {z₀ y₀ N M_star d : ℕ}
    (hz₀ : 1 ≤ z₀) (hMstar : N / z₀ ≤ M_star) (χ : DirichletCharacter ℂ d) :
    ∑ n ∈ chenTripleSet z₀ y₀ N, χ (n : ZMod d) = chenBilinearSum z₀ y₀ N M_star χ := by
  let S : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun p : ℕ × ℕ ↦
      p.1 * p.2 ≤ N ∧ (p.1.Prime ∧ z₀ < p.1 ∧ p.1 ≤ y₀) ∧
        (p.2 ≤ M_star ∧ ∃ p₂ p₃ : ℕ, p₂.Prime ∧ p₃.Prime ∧ y₀ < p₂ ∧ p₂ < p₃ ∧ p.2 = p₂ * p₃)
  have hbil : chenBilinearSum z₀ y₀ N M_star χ = ∑ p ∈ S, χ ((p.1 * p.2 : ℕ) : ZMod d) := by
    dsimp only [chenBilinearSum]
    simp_rw [Finset.sum_filter]
    rw [← Finset.sum_product', ← Finset.sum_filter]
    refine (Finset.sum_subset ?_ ?_).symm.trans (Finset.sum_congr rfl fun p hp ↦ ?_)
    · intro p hp; simp only [S, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
    · intro p hp hnot
      simp only [Finset.mem_filter] at hp
      simp only [S, Finset.mem_filter, hp.1, hp.2, true_and] at hnot
      have hz : chenAlpha z₀ y₀ p.1 * chenBeta y₀ M_star p.2 = 0 := by
        dsimp only [chenAlpha, chenBeta]
        by_cases h1 : p.1.Prime ∧ z₀ < p.1 ∧ p.1 ≤ y₀
        · have h2 : ¬ (p.2 ≤ M_star ∧ ∃ p₂ p₃ : ℕ,
              p₂.Prime ∧ p₃.Prime ∧ y₀ < p₂ ∧ p₂ < p₃ ∧ p.2 = p₂ * p₃) := fun h2 ↦ hnot ⟨h1, h2⟩
          simp only [h1, h2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
      simp [hz]
    · simp only [S, Finset.mem_filter] at hp
      have h1 : chenAlpha z₀ y₀ p.1 = 1 := by
        dsimp only [chenAlpha]; split_ifs with h
        · rfl
        · exact absurd hp.2.2.1 h
      have h2 : chenBeta y₀ M_star p.2 = 1 := by
        dsimp only [chenBeta]; split_ifs with h
        · rfl
        · exact absurd hp.2.2.2 h
      rw [h1, h2, one_mul, one_mul]
  rw [hbil]
  symm
  refine Finset.sum_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rcases hp.2.2.2.2 with ⟨p₂, p₃, hp₂, hp₃, hy₂, h23, hr⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2.1⟩, ?_⟩
    exact ⟨p.1, p₂, p₃, hp.2.2.1.1, hp₂, hp₃, hp.2.2.1.2.1, hp.2.2.1.2.2, hy₂, h23,
      by rw [hr, mul_assoc]⟩
  · intro p hp q hq heq
    simp only [S, Finset.mem_filter] at hp hq
    rcases hp.2.2.2.2 with ⟨p₂, p₃, hp₂, hp₃, hy₂, h23, hrp⟩
    rcases hq.2.2.2.2 with ⟨q₂, q₃, hq₂, hq₃, hy₂', h23', hrq⟩
    have hmul : p.1 * p₂ * p₃ = q.1 * q₂ * q₃ := by
      have : p.1 * (p₂ * p₃) = q.1 * (q₂ * q₃) := by rw [← hrp, ← hrq]; exact heq
      linarith
    have ⟨e1, e2, e3⟩ := isChenTriple_unique hp.2.2.1.1 hp₂ hp₃ hq.2.2.1.1 hq₂ hq₃
      hp.2.2.1.2.2 hy₂ h23 hq.2.2.1.2.2 hy₂' h23' hmul
    exact Prod.ext e1 (by rw [hrp, hrq, e2, e3])
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h1, h2, h3, h4, rfl⟩⟩
    have hleN : p₁ * (p₂ * p₃) ≤ N := by
      have := (Finset.mem_Icc.mp hnI).2; linarith
    have hr1 : 1 ≤ p₂ * p₃ := Nat.mul_pos hp₂.pos hp₃.pos
    have hp₁_le : p₁ ≤ N := (Nat.le_mul_of_pos_right p₁ hr1).trans hleN
    have hr_le : p₂ * p₃ ≤ N := (Nat.le_mul_of_pos_left (p₂ * p₃) hp₁.pos).trans hleN
    have hr_Mstar : p₂ * p₃ ≤ M_star := by
      have hdiv : p₂ * p₃ ≤ N / z₀ :=
        (Nat.le_div_iff_mul_le hz₀).mpr
          ((Nat.mul_le_mul_left (p₂ * p₃) h1.le).trans (by linarith))
      exact hdiv.trans hMstar
    refine ⟨(p₁, p₂ * p₃), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp₁.one_le, hp₁_le⟩, Finset.mem_Icc.mpr ⟨hr1, hr_le⟩⟩,
      hleN, ⟨hp₁, h1, h2⟩, hr_Mstar, p₂, p₃, hp₂, hp₃, h3, h4, rfl⟩, by ring⟩

private lemma chenTripleModCount_orthogonality {z₀ y₀ N q a : ℕ} (hq : 1 ≤ q)
    (hcop : a.Coprime q) :
    Complex.ofReal ((chenTripleModCount z₀ y₀ N q a : ℝ) -
        (((chenTripleSet z₀ y₀ N).filter (·.Coprime q)).card : ℝ) / (q.totient : ℝ)) =
      ((q.totient : ℂ)⁻¹) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          star (χ (a : ZMod q)) * ∑ n ∈ chenTripleSet z₀ y₀ N, χ (n : ZMod q) := by
  have : NeZero q := ⟨by omega⟩
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have htot_ne : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  have ha_unit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
  have h1 : ∀ n ∈ chenTripleSet z₀ y₀ N,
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
        star (χ (a : ZMod q)) * ∑ n ∈ chenTripleSet z₀ y₀ N, χ (n : ZMod q)) =
      (q.totient : ℂ) * (chenTripleModCount z₀ y₀ N q a : ℂ) := by
    calc _ = ∑ χ : DirichletCharacter ℂ q, ∑ n ∈ chenTripleSet z₀ y₀ N,
            star (χ (a : ZMod q)) * χ (n : ZMod q) := by
          refine Finset.sum_congr rfl fun χ _ ↦ Finset.mul_sum _ _ _
      _ = ∑ n ∈ chenTripleSet z₀ y₀ N, ∑ χ : DirichletCharacter ℂ q,
            star (χ (a : ZMod q)) * χ (n : ZMod q) := Finset.sum_comm
      _ = ∑ n ∈ chenTripleSet z₀ y₀ N, (if n % q = a % q then (q.totient : ℂ) else 0) :=
          Finset.sum_congr rfl h1
      _ = (q.totient : ℂ) * (chenTripleModCount z₀ y₀ N q a : ℂ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
  have htriv : star ((1 : DirichletCharacter ℂ q) (a : ZMod q)) *
        ∑ n ∈ chenTripleSet z₀ y₀ N, (1 : DirichletCharacter ℂ q) (n : ZMod q) =
      (((chenTripleSet z₀ y₀ N).filter (·.Coprime q)).card : ℂ) := by
    have h1a : (1 : DirichletCharacter ℂ q) (a : ZMod q) = 1 :=
      MulChar.one_apply ha_unit
    rw [h1a, star_one, one_mul, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hc : n.Coprime q
    · simp [hc, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hc)]
    · simp [hc, MulChar.map_nonunit 1 (mt (ZMod.isUnit_iff_coprime n q).mp hc)]
  have hsplit : (∑ χ : DirichletCharacter ℂ q,
        star (χ (a : ZMod q)) * ∑ n ∈ chenTripleSet z₀ y₀ N, χ (n : ZMod q)) =
      (((chenTripleSet z₀ y₀ N).filter (·.Coprime q)).card : ℂ) +
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        star (χ (a : ZMod q)) * ∑ n ∈ chenTripleSet z₀ y₀ N, χ (n : ZMod q) := by
    rw [← htriv, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q))]
    congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext χ; simp
  rw [hsplit] at hsum_all
  have hdiff : (q.totient : ℂ) * (chenTripleModCount z₀ y₀ N q a : ℂ) -
      (((chenTripleSet z₀ y₀ N).filter (·.Coprime q)).card : ℂ) =
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        star (χ (a : ZMod q)) * ∑ n ∈ chenTripleSet z₀ y₀ N, χ (n : ZMod q) := by
    linear_combination -hsum_all
  simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast]
  rw [← hdiff]
  field_simp [htot_ne]

private lemma chenTripleSet_noncoprime_card_le {z₀ y₀ N q : ℕ} (hz₀ : 1 ≤ z₀) (hq : 1 ≤ q) :
    (((chenTripleSet z₀ y₀ N).filter (fun n ↦ ¬ n.Coprime q)).card : ℝ) ≤
      ((Nat.log 2 q + 1 : ℕ) : ℝ) * ((N : ℝ) / (z₀ : ℝ)) := by
  let Pq := q.primeFactors.filter (fun p ↦ z₀ < p)
  have hsub : (chenTripleSet z₀ y₀ N).filter (fun n ↦ ¬ n.Coprime q) ⊆
      Pq.biUnion fun p ↦ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnB, hncop⟩
    rcases Finset.mem_filter.mp hnB with ⟨hnI, ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h1, h2, h3, h4, rfl⟩⟩
    have hne : Nat.gcd (p₁ * p₂ * p₃) q ≠ 1 := hncop
    let p := (Nat.gcd (p₁ * p₂ * p₃) q).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpdvd_n : p ∣ p₁ * p₂ * p₃ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hpdvd_q : p ∣ q := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    have hp_gt : z₀ < p := by
      rcases (isChenTriple_prime_dvd_iff hp₁ hp₂ hp₃ hp).mp hpdvd_n with heq | heq | heq <;>
        (rw [heq]; omega)
    exact Finset.mem_biUnion.mpr ⟨p,
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpdvd_q, by omega⟩, hp_gt⟩,
      Finset.mem_filter.mpr ⟨hnI, hpdvd_n⟩⟩
  have hdiv_cnt : ∀ p ∈ Pq, (((Finset.Icc 1 N).filter (fun n ↦ p ∣ n)).card : ℝ) ≤
      (N : ℝ) / (z₀ : ℝ) := fun p hp ↦ by
    have hp_gt : z₀ < p := (Finset.mem_filter.mp hp).2
    have hp_pos : 0 < p := by omega
    have hinj : Set.InjOn (fun n ↦ n / p) (((Finset.Icc 1 N).filter (fun n ↦ p ∣ n)) : Set ℕ) :=
      fun a ha b hb hab ↦ by
        have hda := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hdb := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        dsimp only at hab
        rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, hab]
    have himg : ((Finset.Icc 1 N).filter (fun n ↦ p ∣ n)).image (fun n ↦ n / p) ⊆
        Finset.Icc 1 (N / p) := fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
      rcases Finset.mem_filter.mp hn with ⟨hnI, hdn⟩
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hnI).1 hdn) hp_pos,
        Nat.div_le_div_right (Finset.mem_Icc.mp hnI).2⟩
    have hc : ((Finset.Icc 1 N).filter (fun n ↦ p ∣ n)).card ≤ N / p := by
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card himg).trans (by simp)
    calc (((Finset.Icc 1 N).filter (fun n ↦ p ∣ n)).card : ℝ)
        ≤ ((N / p : ℕ) : ℝ) := Nat.cast_le.mpr hc
      _ ≤ (N : ℝ) / (p : ℝ) := Nat.cast_div_le
      _ ≤ (N : ℝ) / (z₀ : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Nat.cast_pos.mpr hz₀)
            (Nat.cast_le.mpr hp_gt.le)
  have hcardPq : Pq.card ≤ Nat.log 2 q + 1 := by
    have h1 : Pq.card ≤ q.primeFactors.card := Finset.card_filter_le _ _
    have h2 : 2 ^ q.primeFactors.card ≤ q := by
      calc 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ q.primeFactors, p :=
            Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
    have h3 : q.primeFactors.card ≤ Nat.log 2 q := Nat.le_log_of_pow_le one_lt_two h2
    omega
  calc (((chenTripleSet z₀ y₀ N).filter (fun n ↦ ¬ n.Coprime q)).card : ℝ)
      ≤ ((Pq.biUnion fun p ↦ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ ∑ p ∈ Pq, (((Finset.Icc 1 N).filter (fun n ↦ p ∣ n)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ Pq, ((N : ℝ) / (z₀ : ℝ)) := Finset.sum_le_sum hdiv_cnt
    _ = (Pq.card : ℝ) * ((N : ℝ) / (z₀ : ℝ)) := by simp
    _ ≤ ((Nat.log 2 q + 1 : ℕ) : ℝ) * ((N : ℝ) / (z₀ : ℝ)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcardPq) (by positivity)

/-! ### 2. Multiplicative Large Sieve Cauchy–Schwarz Bound and Imprimitive Correction -/

/-- General Cauchy–Schwarz + multiplicative Large Sieve bound: for any modulus bound `D ≥ 1`,
length `M ≥ 1`, and sequence `c : ℕ → ℂ` with `‖c k‖ ≤ 1`,
`∑_{d=1}^D φ(d)⁻¹ ∑_{χ* mod d} ‖∑_{k=1}^M c k * χ* k‖ ≤ 2 √(log D + 1) * (D √M + M)`. -/
private lemma sum_Icc_inv_totient_primitive_le_largeSieve {D M : ℕ} (hD : 1 ≤ D)
    (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1) :
    (∑ d ∈ Finset.Icc 1 D, (d.totient : ℝ)⁻¹ *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
        ‖∑ k ∈ Finset.Ioc 0 M, c k * χ (k : ZMod d)‖) ≤
      2 * Real.sqrt (Real.log (D : ℝ) + 1) * ((D : ℝ) * Real.sqrt (M : ℝ) + (M : ℝ)) := by
  let prim (d : ℕ) :=
    (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive
  let S := (Finset.Icc 1 D).sigma prim
  let u : (Σ d : ℕ, DirichletCharacter ℂ d) → ℝ :=
    fun p ↦ Real.sqrt (((p.1 : ℝ) * (p.1.totient : ℝ))⁻¹)
  let v : (Σ d : ℕ, DirichletCharacter ℂ d) → ℝ :=
    fun p ↦ Real.sqrt ((p.1 : ℝ) / (p.1.totient : ℝ)) *
      ‖∑ k ∈ Finset.Ioc 0 M, c k * p.2 (k : ZMod p.1)‖
  have hterm : ∀ p ∈ S, (p.1.totient : ℝ)⁻¹ * ‖∑ k ∈ Finset.Ioc 0 M, c k * p.2 (k : ZMod p.1)‖ =
      u p * v p := fun p hp ↦ by
    have hd1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).1
    have hd_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr hd1
    have ht_pos : (0 : ℝ) < p.1.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1)
    dsimp only [u, v]
    rw [← mul_assoc, ← Real.sqrt_mul (by positivity),
      show ((p.1 : ℝ) * (p.1.totient : ℝ))⁻¹ * ((p.1 : ℝ) / (p.1.totient : ℝ)) =
        ((p.1.totient : ℝ)⁻¹) ^ 2 by field_simp [hd_pos.ne', ht_pos.ne'],
      Real.sqrt_sq (inv_nonneg.mpr ht_pos.le)]
  have hLHS : (∑ d ∈ Finset.Icc 1 D, (d.totient : ℝ)⁻¹ *
      ∑ χ ∈ prim d, ‖∑ k ∈ Finset.Ioc 0 M, c k * χ (k : ZMod d)‖) = ∑ p ∈ S, u p * v p := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun χ hχ ↦ hterm ⟨d, χ⟩ (Finset.mem_sigma.mpr ⟨hd, hχ⟩)
  have hu_sq : ∑ p ∈ S, u p ^ 2 ≤ Real.log (D : ℝ) + 1 := by
    rw [Finset.sum_sigma]
    have hper : ∀ d ∈ Finset.Icc 1 D, ∑ χ ∈ prim d, u ⟨d, χ⟩ ^ 2 ≤ (d : ℝ)⁻¹ := fun d hd ↦ by
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have h1 : ∀ χ ∈ prim d, u ⟨d, χ⟩ ^ 2 = ((d : ℝ) * (d.totient : ℝ))⁻¹ := fun _ _ ↦ by
        dsimp only [u]; exact Real.sq_sqrt (by positivity)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_inv,
        show ((prim d).card : ℝ) * ((d : ℝ)⁻¹ * (d.totient : ℝ)⁻¹) =
          (d : ℝ)⁻¹ * ((d.totient : ℝ)⁻¹ * ((prim d).card : ℝ)) by ring]
      exact mul_le_of_le_one_right (by positivity) (Chebyshev.inv_totient_mul_card_primitive_le_one hd1)
    exact (Finset.sum_le_sum hper).trans (sum_Icc_inv_le_log_add_one hD)
  have hv_sq : ∑ p ∈ S, v p ^ 2 ≤ 4 * ((D : ℝ) ^ 2 + (M : ℝ)) * (M : ℝ) := by
    rw [Finset.sum_sigma]
    have hrew : ∑ d ∈ Finset.Icc 1 D, ∑ χ ∈ prim d, v ⟨d, χ⟩ ^ 2 =
        ∑ d ∈ Finset.Icc 1 D, ((d : ℝ) / (d.totient : ℝ)) *
          ∑ χ ∈ prim d, ‖∑ k ∈ Finset.Ioc 0 M, c k * χ (k : ZMod d)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      dsimp only [v]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hrew]
    have hls := LargeSieve.largeSieve_Ioc_four_mul_le hD 0 M c
    simp only [Nat.sub_zero] at hls
    have hc_sum : ∑ k ∈ Finset.Ioc 0 M, ‖c k‖ ^ 2 ≤ (M : ℝ) := by
      calc ∑ k ∈ Finset.Ioc 0 M, ‖c k‖ ^ 2
          ≤ ∑ _k ∈ Finset.Ioc 0 M, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
            have := hc k; nlinarith [norm_nonneg (c k)]
        _ = (M : ℝ) := by simp
    exact hls.trans (mul_le_mul_of_nonneg_left hc_sum (by positivity))
  have hcs : ∑ p ∈ S, u p * v p ≤ Real.sqrt (∑ p ∈ S, u p ^ 2) * Real.sqrt (∑ p ∈ S, v p ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq S u v)
  have hsqrt_v : Real.sqrt (∑ p ∈ S, v p ^ 2) ≤ 2 * ((D : ℝ) * Real.sqrt (M : ℝ) + (M : ℝ)) := by
    calc Real.sqrt (∑ p ∈ S, v p ^ 2)
        ≤ Real.sqrt (4 * ((D : ℝ) ^ 2 + (M : ℝ)) * (M : ℝ)) := Real.sqrt_le_sqrt hv_sq
      _ = 2 * Real.sqrt ((D : ℝ) ^ 2 * (M : ℝ) + (M : ℝ) ^ 2) := by
          rw [show 4 * ((D : ℝ) ^ 2 + (M : ℝ)) * (M : ℝ) =
            2 ^ 2 * ((D : ℝ) ^ 2 * (M : ℝ) + (M : ℝ) ^ 2) by ring,
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      _ ≤ 2 * (Real.sqrt ((D : ℝ) ^ 2 * (M : ℝ)) + Real.sqrt ((M : ℝ) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
          exact Real.rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num) (by norm_num)
      _ = 2 * ((D : ℝ) * Real.sqrt (M : ℝ) + (M : ℝ)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg D),
            Real.sqrt_sq (Nat.cast_nonneg M)]
  rw [hLHS]
  calc ∑ p ∈ S, u p * v p
      ≤ Real.sqrt (Real.log (D : ℝ) + 1) * (2 * ((D : ℝ) * Real.sqrt (M : ℝ) + (M : ℝ))) :=
        hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hu_sq) hsqrt_v (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = 2 * Real.sqrt (Real.log (D : ℝ) + 1) * ((D : ℝ) * Real.sqrt (M : ℝ) + (M : ℝ)) := by ring

/-- Imprimitive depth-2 correction term for a primitive character `χ` of conductor `d`. -/
private def chenImprimCorr (z₀ y₀ N q d : ℕ) (χ : DirichletCharacter ℂ d) : ℝ :=
  (∑ p₁ ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ d ∧ z₀ < p ∧ p ≤ y₀),
    ‖∑ m ∈ Finset.Ioc 0 (N / p₁),
      (if IsChenTriple z₀ y₀ (p₁ * m) then (1 : ℂ) else 0) * χ (m : ZMod d)‖) +
  (∑ p ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ d ∧ y₀ < p),
    ‖∑ m ∈ Finset.Ioc 0 (N / p),
      (if IsChenTriple z₀ y₀ (p * m) then (1 : ℂ) else 0) * χ (m : ZMod d)‖) +
  (∑ p₁ ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ d ∧ z₀ < p ∧ p ≤ y₀),
    ∑ p ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ d ∧ y₀ < p), ((N / (p₁ * p) : ℕ) : ℝ))

private lemma chenImprimCorr_nonneg (z₀ y₀ N q d : ℕ) (χ : DirichletCharacter ℂ d) :
    0 ≤ chenImprimCorr z₀ y₀ N q d χ := by
  dsimp only [chenImprimCorr]
  refine add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Exact depth-2 inclusion-exclusion for `∑_{n ∈ chenTripleSet, ¬ n.Coprime q} χs n`
when `q ≤ y₀ ^ 2` (so no `n = p₁ p₂ p₃` can have both `p₂ ∣ q` and `p₃ ∣ q`). -/
private lemma norm_sum_chenTripleSet_noncoprime_le {z₀ y₀ N q d : ℕ}
    (hq : 1 ≤ q) (hq_lt : q ≤ y₀ ^ 2) (hd : 1 ≤ d) (χs : DirichletCharacter ℂ d) :
    ‖∑ n ∈ (chenTripleSet z₀ y₀ N).filter (fun n ↦ ¬ n.Coprime q), χs (n : ZMod d)‖ ≤
      chenImprimCorr z₀ y₀ N q d χs := by
  have : NeZero d := ⟨by omega⟩
  let P₁ := q.primeFactors.filter (fun p ↦ ¬ p ∣ d ∧ z₀ < p ∧ p ≤ y₀)
  let P₂ := q.primeFactors.filter (fun p ↦ ¬ p ∣ d ∧ y₀ < p)
  have h_pt : ∀ n ∈ chenTripleSet z₀ y₀ N,
      (if ¬ n.Coprime q then χs (n : ZMod d) else 0) =
        (∑ p₁ ∈ P₁, if p₁ ∣ n then χs (n : ZMod d) else 0) +
        (∑ p ∈ P₂, if p ∣ n then χs (n : ZMod d) else 0) -
        (∑ p₁ ∈ P₁, ∑ p ∈ P₂, if p₁ * p ∣ n then χs (n : ZMod d) else 0) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨_, ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h1, h2, h3, h4, rfl⟩⟩
    by_cases hcop_d : (p₁ * p₂ * p₃).Coprime d
    · have hd1 : p₁ ∣ p₁ * p₂ * p₃ := ⟨p₂ * p₃, by ring⟩
      have hd2 : p₂ ∣ p₁ * p₂ * p₃ := ⟨p₁ * p₃, by ring⟩
      have hd3 : p₃ ∣ p₁ * p₂ * p₃ := ⟨p₁ * p₂, by ring⟩
      have hnd1 : ¬ p₁ ∣ d := fun h ↦ hp₁.not_dvd_one
        ((hcop_d.coprime_dvd_left hd1).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h)
      have hnd2 : ¬ p₂ ∣ d := fun h ↦ hp₂.not_dvd_one
        ((hcop_d.coprime_dvd_left hd2).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h)
      have hnd3 : ¬ p₃ ∣ d := fun h ↦ hp₃.not_dvd_one
        ((hcop_d.coprime_dvd_left hd3).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h)
      have hnot23 : ¬ (p₂ ∣ q ∧ p₃ ∣ q) := fun ⟨h2q, h3q⟩ ↦ by
        have hcop23 : p₂.Coprime p₃ := (Nat.coprime_primes hp₂ hp₃).mpr (by omega)
        have hmul : p₂ * p₃ ∣ q := hcop23.mul_dvd_of_dvd_of_dvd h2q h3q
        have hle : p₂ * p₃ ≤ q := Nat.le_of_dvd hq hmul
        nlinarith
      have hS1 : (∑ p ∈ P₁, if p ∣ p₁ * p₂ * p₃ then χs ((p₁ * p₂ * p₃ : ℕ) : ZMod d) else 0) =
          if p₁ ∣ q then χs ((p₁ * p₂ * p₃ : ℕ) : ZMod d) else 0 := by
        by_cases h1q : p₁ ∣ q
        · simp only [h1q, ↓reduceIte]
          rw [Finset.sum_eq_single p₁]
          · simp [show p₁ ∣ p₁ * p₂ * p₃ from ⟨p₂ * p₃, by ring⟩]
          · intro p hp hne
            have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
            have hp_le := (Finset.mem_filter.mp hp).2.2.2
            rw [ite_eq_right]; intro hdvd
            rcases (isChenTriple_prime_dvd_iff hp₁ hp₂ hp₃ hpP).mp hdvd with rfl | rfl | rfl <;> omega
          · intro hnot; exfalso; apply hnot
            exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp₁, h1q, by omega⟩, hnd1, h1, h2⟩
        · simp only [h1q, ↓reduceIte]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have hp_q := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have hp_le := (Finset.mem_filter.mp hp).2.2.2
          rw [ite_eq_right]; intro hdvd
          rcases (isChenTriple_prime_dvd_iff hp₁ hp₂ hp₃ hpP).mp hdvd with rfl | rfl | rfl
          · exact h1q hp_q
          · omega
          · omega
      have hS2 : (∑ p ∈ P₂, if p ∣ p₁ * p₂ * p₃ then χs ((p₁ * p₂ * p₃ : ℕ) : ZMod d) else 0) =
          (if p₂ ∣ q then χs ((p₁ * p₂ * p₃ : ℕ) : ZMod d) else 0) +
          (if p₃ ∣ q then χs ((p₁ * p₂ * p₃ : ℕ) : ZMod d) else 0) := by
        by_cases h2q : p₂ ∣ q
        · have h3q : ¬ p₃ ∣ q := fun h3q ↦ hnot23 ⟨h2q, h3q⟩
          simp only [h2q, h3q, ↓reduceIte, add_zero]
          rw [Finset.sum_eq_single p₂]
          · simp [show p₂ ∣ p₁ * p₂ * p₃ from ⟨p₁ * p₃, by ring⟩]
          · intro p hp hne
            have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
            have hp_q := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
            have hp_gt := (Finset.mem_filter.mp hp).2.2
            rw [ite_eq_right]; intro hdvd
            rcases (isChenTriple_prime_dvd_iff hp₁ hp₂ hp₃ hpP).mp hdvd with rfl | rfl | rfl
            · omega
            · exact hne rfl
            · exact h3q hp_q
          · intro hnot; exfalso; apply hnot
            exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp₂, h2q, by omega⟩, hnd2, h3⟩
        · by_cases h3q : p₃ ∣ q
          · simp only [h2q, h3q, ↓reduceIte, zero_add]
            rw [Finset.sum_eq_single p₃]
            · simp [show p₃ ∣ p₁ * p₂ * p₃ from ⟨p₁ * p₂, by ring⟩]
            · intro p hp hne
              have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
              have hp_q := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
              have hp_gt := (Finset.mem_filter.mp hp).2.2
              rw [ite_eq_right]; intro hdvd
              rcases (isChenTriple_prime_dvd_iff hp₁ hp₂ hp₃ hpP).mp hdvd with rfl | rfl | rfl
              · omega
              · exact h2q hp_q
              · exact hne rfl
            · intro hnot; exfalso; apply hnot
              exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp₃, h3q, by omega⟩, hnd3, by omega⟩
          · simp only [h2q, h3q, ↓reduceIte, add_zero]
            refine Finset.sum_eq_zero fun p hp ↦ ?_
            have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
            have hp_q := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
            have hp_gt := (Finset.mem_filter.mp hp).2.2
            rw [ite_eq_right]; intro hdvd
            rcases (isChenTriple_prime_dvd_iff hp₁ hp₂ hp₃ hpP).mp hdvd with rfl | rfl | rfl
            · omega
            · exact h2q hp_q
            · exact h3q hp_q
      have hS3 : (∑ p ∈ P₁, ∑ r ∈ P₂,
            if p * r ∣ p₁ * p₂ * p₃ then χs ((p₁ * p₂ * p₃ : ℕ) : ZMod d) else 0) =
          if p₁ ∣ q ∧ (p₂ ∣ q ∨ p₃ ∣ q) then χs ((p₁ * p₂ * p₃ : ℕ) : ZMod d) else 0 := by
        have hstep : ∀ p ∈ P₁, (∑ r ∈ P₂,
              if p * r ∣ p₁ * p₂ * p₃ then χs ((p₁ * p₂ * p₃ : ℕ) : ZMod d) else 0) =
            if p = p₁ then
              ∑ r ∈ P₂, if r ∣ p₁ * p₂ * p₃ then χs ((p₁ * p₂ * p₃ : ℕ) : ZMod d) else 0
            else 0 := fun p hp ↦ by
          have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have hp_le := (Finset.mem_filter.mp hp).2.2.2
          by_cases hpeq : p = p₁
          · simp only [hpeq, ↓reduceIte]; subst hpeq
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hrP := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
            have hr_gt := (Finset.mem_filter.mp hr).2.2
            have hcop_pr : p.Coprime r := (Nat.coprime_primes hp₁ hrP).mpr (by omega)
            have hiff : p * r ∣ p * p₂ * p₃ ↔ r ∣ p * p₂ * p₃ :=
              ⟨fun h ↦ (dvd_mul_left r p).trans h,
               fun h ↦ hcop_pr.mul_dvd_of_dvd_of_dvd ⟨p₂ * p₃, by ring⟩ h⟩
            simp only [hiff]
          · simp only [hpeq, ↓reduceIte]
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            rw [ite_eq_right]; intro hdvd
            have hp_dvd : p ∣ p₁ * p₂ * p₃ := (dvd_mul_right p r).trans hdvd
            rcases (isChenTriple_prime_dvd_iff hp₁ hp₂ hp₃ hpP).mp hp_dvd with rfl | rfl | rfl
            · exact hpeq rfl
            · omega
            · omega
        rw [Finset.sum_congr rfl hstep]
        by_cases h1q : p₁ ∣ q
        · rw [Finset.sum_eq_single p₁]
          · simp only [↓reduceIte, hS2]
            by_cases h2q : p₂ ∣ q
            · have h3q : ¬ p₃ ∣ q := fun h3q ↦ hnot23 ⟨h2q, h3q⟩
              simp [h1q, h2q, h3q]
            · by_cases h3q : p₃ ∣ q <;> simp [h1q, h2q, h3q]
          · intro p _ hne; simp only [hne, ↓reduceIte]
          · intro hnot; exfalso; apply hnot
            exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp₁, h1q, by omega⟩, hnd1, h1, h2⟩
        · simp only [h1q, false_and, ↓reduceIte]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hp_q := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          rw [ite_eq_right]; rintro rfl; exact h1q hp_q
      have hncop_iff : ¬ (p₁ * p₂ * p₃).Coprime q ↔ p₁ ∣ q ∨ p₂ ∣ q ∨ p₃ ∣ q := by
        rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left, not_and_or, not_and_or,
          hp₁.coprime_iff_not_dvd, hp₂.coprime_iff_not_dvd, hp₃.coprime_iff_not_dvd,
          not_not, not_not, not_not]
        tauto
      rw [hS1, hS2, hS3]; simp only [hncop_iff]
      by_cases h1q : p₁ ∣ q <;> by_cases h2q : p₂ ∣ q <;> by_cases h3q : p₃ ∣ q
      · exact absurd ⟨h2q, h3q⟩ hnot23
      · simp [h1q, h2q, h3q]
      · simp [h1q, h2q, h3q]
      · simp [h1q, h2q, h3q]
      · exact absurd ⟨h2q, h3q⟩ hnot23
      · simp [h1q, h2q, h3q]
      · simp [h1q, h2q, h3q]
      · simp [h1q, h2q, h3q]
    · have h0 : χs ((p₁ * p₂ * p₃ : ℕ) : ZMod d) = 0 :=
        MulChar.map_nonunit χs (mt (ZMod.isUnit_iff_coprime _ d).mp hcop_d)
      simp only [h0, ite_self, Finset.sum_const_zero, add_zero, sub_self]
  have hsum_eq : ∑ n ∈ (chenTripleSet z₀ y₀ N).filter (fun n ↦ ¬ n.Coprime q), χs (n : ZMod d) =
      (∑ p₁ ∈ P₁, ∑ n ∈ (chenTripleSet z₀ y₀ N).filter (fun n ↦ p₁ ∣ n), χs (n : ZMod d)) +
      (∑ p ∈ P₂, ∑ n ∈ (chenTripleSet z₀ y₀ N).filter (fun n ↦ p ∣ n), χs (n : ZMod d)) -
      (∑ p₁ ∈ P₁, ∑ p ∈ P₂,
        ∑ n ∈ (chenTripleSet z₀ y₀ N).filter (fun n ↦ p₁ * p ∣ n), χs (n : ZMod d)) := by
    rw [Finset.sum_filter, Finset.sum_congr rfl h_pt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
  have hdiv_rew : ∀ {g : ℕ}, 1 ≤ g →
      ‖∑ n ∈ (chenTripleSet z₀ y₀ N).filter (fun n ↦ g ∣ n), χs (n : ZMod d)‖ ≤
        ‖∑ m ∈ Finset.Ioc 0 (N / g),
          (if IsChenTriple z₀ y₀ (g * m) then (1 : ℂ) else 0) * χs (m : ZMod d)‖ := fun {g} hg ↦ by
    have hbij : (∑ n ∈ (chenTripleSet z₀ y₀ N).filter (fun n ↦ g ∣ n), χs (n : ZMod d)) =
        χs (g : ZMod d) * ∑ m ∈ Finset.Ioc 0 (N / g),
          (if IsChenTriple z₀ y₀ (g * m) then (1 : ℂ) else 0) * χs (m : ZMod d) := by
      rw [Finset.mul_sum]
      have hite : ∀ m, χs (g : ZMod d) * ((if IsChenTriple z₀ y₀ (g * m) then (1 : ℂ) else 0) * χs (m : ZMod d)) =
          if IsChenTriple z₀ y₀ (g * m) then χs (g : ZMod d) * χs (m : ZMod d) else 0 := fun m ↦ by
        split_ifs <;> simp
      simp_rw [hite]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun n _ ↦ n / g) ?_ ?_ ?_ ?_
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnB, hgn⟩
        rcases Finset.mem_filter.mp hnB with ⟨hnI, htr⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hnI).1 hgn) hg,
           Nat.div_le_div_right (Finset.mem_Icc.mp hnI).2⟩, ?_⟩
        rwa [Nat.mul_div_cancel' hgn]
      · intro a ha b hb hab
        have hda := (Finset.mem_filter.mp ha).2
        have hdb := (Finset.mem_filter.mp hb).2
        rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, hab]
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmI, htr⟩
        rcases Finset.mem_Ioc.mp hmI with ⟨hm0, hmle⟩
        have hgm : g * m ≤ N := (mul_comm m g) ▸ (Nat.le_div_iff_mul_le hg).mp hmle
        refine ⟨g * m, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hg hm0, hgm⟩, htr⟩, dvd_mul_right g m⟩,
          Nat.mul_div_cancel_left m hg⟩
      · intro n hn
        have hgn := (Finset.mem_filter.mp hn).2
        rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hgn]
    rw [hbij, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χs _)
  have htriv_g : ∀ {g : ℕ}, 1 ≤ g →
      ‖∑ n ∈ (chenTripleSet z₀ y₀ N).filter (fun n ↦ g ∣ n), χs (n : ZMod d)‖ ≤
        ((N / g : ℕ) : ℝ) := fun {g} hg ↦ by
    calc ‖∑ n ∈ (chenTripleSet z₀ y₀ N).filter (fun n ↦ g ∣ n), χs (n : ZMod d)‖
        ≤ ‖∑ m ∈ Finset.Ioc 0 (N / g),
            (if IsChenTriple z₀ y₀ (g * m) then (1 : ℂ) else 0) * χs (m : ZMod d)‖ := hdiv_rew hg
      _ ≤ ∑ m ∈ Finset.Ioc 0 (N / g),
            ‖(if IsChenTriple z₀ y₀ (g * m) then (1 : ℂ) else 0) * χs (m : ZMod d)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Ioc 0 (N / g), (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ by
            rw [norm_mul]
            have h1 : ‖if IsChenTriple z₀ y₀ (g * m) then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
            exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (DirichletCharacter.norm_le_one χs _)
      _ = ((N / g : ℕ) : ℝ) := by simp
  rw [hsum_eq]; dsimp only [chenImprimCorr]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₁ hp₁ ↦
      hdiv_rew (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp₁).1).pos)
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦
      hdiv_rew (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₁ hp₁ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦
        htriv_g (Nat.mul_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp₁).1).pos
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)))

/-- Conductor factorization of `chenTripleDiscrepancy z₀ y₀ N q` into the coprimality loss,
primitive `chenBilinearSum` terms, and the three depth-2 imprimitive correction sums. -/
private lemma chenTripleDiscrepancy_le_conductor {z₀ y₀ N M_star q : ℕ}
    (hz₀ : 1 ≤ z₀) (hMstar : N / z₀ ≤ M_star) (hq : 1 ≤ q) (hq_lt : q ≤ y₀ ^ 2) :
    chenTripleDiscrepancy z₀ y₀ N q ≤
      (q.totient : ℝ)⁻¹ * (((Nat.log 2 q + 1 : ℕ) : ℝ) * ((N : ℝ) / (z₀ : ℝ))) +
      (q.totient : ℝ)⁻¹ * (∑ d ∈ q.divisors.erase 1,
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
          ‖chenBilinearSum z₀ y₀ N M_star χ‖) +
      (q.totient : ℝ)⁻¹ * (∑ d ∈ q.divisors.erase 1,
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
          chenImprimCorr z₀ y₀ N q d χ) := by
  have : NeZero q := ⟨by omega⟩
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  let prim (d : ℕ) :=
    (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive
  have hRHS_nn : 0 ≤ (q.totient : ℝ)⁻¹ * (((Nat.log 2 q + 1 : ℕ) : ℝ) * ((N : ℝ) / (z₀ : ℝ))) +
      (q.totient : ℝ)⁻¹ * (∑ d ∈ q.divisors.erase 1, ∑ χ ∈ prim d, ‖chenBilinearSum z₀ y₀ N M_star χ‖) +
      (q.totient : ℝ)⁻¹ * (∑ d ∈ q.divisors.erase 1, ∑ χ ∈ prim d, chenImprimCorr z₀ y₀ N q d χ) := by
    refine add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        chenImprimCorr_nonneg _ _ _ _ _ _))
  rw [chenTripleDiscrepancy, ← Real.coe_toNNReal _ hRHS_nn, NNReal.coe_le_coe]
  refine Finset.sup_le fun a ha ↦ Real.toNNReal_le_toNNReal ?_
  have hcop : a.Coprime q := (Finset.mem_filter.mp ha).2
  have hcard_split : ((chenTripleSet z₀ y₀ N).card : ℝ) -
      (((chenTripleSet z₀ y₀ N).filter (·.Coprime q)).card : ℝ) =
      (((chenTripleSet z₀ y₀ N).filter (fun n ↦ ¬ n.Coprime q)).card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := chenTripleSet z₀ y₀ N)
      (p := fun n ↦ n.Coprime q)
    have hR : (((chenTripleSet z₀ y₀ N).filter (·.Coprime q)).card : ℝ) +
        (((chenTripleSet z₀ y₀ N).filter (fun n ↦ ¬ n.Coprime q)).card : ℝ) =
        ((chenTripleSet z₀ y₀ N).card : ℝ) := by exact_mod_cast h
    linarith
  have htri : |(chenTripleModCount z₀ y₀ N q a : ℝ) - ((chenTripleSet z₀ y₀ N).card : ℝ) / (q.totient : ℝ)| ≤
      (q.totient : ℝ)⁻¹ * (((chenTripleSet z₀ y₀ N).filter (fun n ↦ ¬ n.Coprime q)).card : ℝ) +
      |(chenTripleModCount z₀ y₀ N q a : ℝ) -
        (((chenTripleSet z₀ y₀ N).filter (·.Coprime q)).card : ℝ) / (q.totient : ℝ)| := by
    have hrew : (chenTripleModCount z₀ y₀ N q a : ℝ) - ((chenTripleSet z₀ y₀ N).card : ℝ) / (q.totient : ℝ) =
        ((chenTripleModCount z₀ y₀ N q a : ℝ) -
          (((chenTripleSet z₀ y₀ N).filter (·.Coprime q)).card : ℝ) / (q.totient : ℝ)) -
        (q.totient : ℝ)⁻¹ * (((chenTripleSet z₀ y₀ N).filter (fun n ↦ ¬ n.Coprime q)).card : ℝ) := by
      rw [← hcard_split]; ring
    rw [hrew]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr htot_pos.le) (Nat.cast_nonneg _))]; linarith
  have hterm1 : (q.totient : ℝ)⁻¹ * (((chenTripleSet z₀ y₀ N).filter (fun n ↦ ¬ n.Coprime q)).card : ℝ) ≤
      (q.totient : ℝ)⁻¹ * (((Nat.log 2 q + 1 : ℕ) : ℝ) * ((N : ℝ) / (z₀ : ℝ))) :=
    mul_le_mul_of_nonneg_left (chenTripleSet_noncoprime_card_le hz₀ hq) (by positivity)
  have horth := congr_arg norm (chenTripleModCount_orthogonality (z₀ := z₀) (y₀ := y₀) (N := N) hq hcop)
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, Complex.norm_natCast] at horth
  let Φ : DirichletCharacter ℂ q → Σ d : ℕ, DirichletCharacter ℂ d :=
    fun χ ↦ ⟨χ.conductor, χ.primitiveCharacter⟩
  let lift : (Σ d : ℕ, DirichletCharacter ℂ d) → DirichletCharacter ℂ q :=
    fun p ↦ if hd : p.1 ∣ q then DirichletCharacter.changeLevel hd p.2 else 1
  have hlift : Function.LeftInverse lift Φ := fun χ ↦ by
    simp only [lift, Φ, χ.conductor_dvd_level, ↓reduceDIte,
      DirichletCharacter.changeLevel_primitiveCharacter]
  let E₁ := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)
  let S := (q.divisors.erase 1).sigma prim
  have hmap_sub : E₁.image Φ ⊆ S := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨χ, hχ, rfl⟩
    have hne1 : χ.conductor ≠ 1 :=
      mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr (Finset.mem_filter.mp hχ).2
    exact Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨hne1,
      Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, by omega⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, χ.primitiveCharacter_isPrimitive⟩⟩
  have hpt_χ : ∀ χ ∈ E₁,
      ‖star (χ (a : ZMod q)) * ∑ n ∈ chenTripleSet z₀ y₀ N, χ (n : ZMod q)‖ ≤
        ‖chenBilinearSum z₀ y₀ N M_star χ.primitiveCharacter‖ +
          chenImprimCorr z₀ y₀ N q χ.conductor χ.primitiveCharacter := fun χ _ ↦ by
    rw [norm_mul, norm_star]
    refine (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)).trans ?_
    have hdiff : ∑ n ∈ chenTripleSet z₀ y₀ N, χ (n : ZMod q) =
        chenBilinearSum z₀ y₀ N M_star χ.primitiveCharacter -
          ∑ n ∈ (chenTripleSet z₀ y₀ N).filter (fun n ↦ ¬ n.Coprime q),
            χ.primitiveCharacter (n : ZMod χ.conductor) := by
      rw [← sum_chenTripleSet_eq_bilinear hz₀ hMstar χ.primitiveCharacter,
        Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs with hnc
      · rw [sub_zero]
        simpa using (χ.primitiveCharacter_apply_of_isCoprime
          (Nat.isCoprime_iff_coprime.mpr hnc)).symm
      · rw [sub_self]
        exact MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime n q).mp hnc)
    rw [hdiff]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl
      (norm_sum_chenTripleSet_noncoprime_le hq hq_lt (Nat.pos_of_ne_zero χ.conductor_ne_zero)
        χ.primitiveCharacter))
  have hE₁ : ‖∑ χ ∈ E₁, star (χ (a : ZMod q)) * ∑ n ∈ chenTripleSet z₀ y₀ N, χ (n : ZMod q)‖ ≤
      (∑ d ∈ q.divisors.erase 1, ∑ χ ∈ prim d, ‖chenBilinearSum z₀ y₀ N M_star χ‖) +
      (∑ d ∈ q.divisors.erase 1, ∑ χ ∈ prim d, chenImprimCorr z₀ y₀ N q d χ) := by
    calc _ ≤ ∑ χ ∈ E₁, (‖chenBilinearSum z₀ y₀ N M_star χ.primitiveCharacter‖ +
            chenImprimCorr z₀ y₀ N q χ.conductor χ.primitiveCharacter) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hpt_χ)
      _ = ∑ p ∈ E₁.image Φ, (‖chenBilinearSum z₀ y₀ N M_star p.2‖ + chenImprimCorr z₀ y₀ N q p.1 p.2) :=
          (Finset.sum_image (f := fun p : Σ d : ℕ, DirichletCharacter ℂ d ↦
            ‖chenBilinearSum z₀ y₀ N M_star p.2‖ + chenImprimCorr z₀ y₀ N q p.1 p.2)
            fun _ _ _ _ h ↦ hlift.injective h).symm
      _ ≤ ∑ p ∈ S, (‖chenBilinearSum z₀ y₀ N M_star p.2‖ + chenImprimCorr z₀ y₀ N q p.1 p.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun p _ _ ↦
            add_nonneg (norm_nonneg _) (chenImprimCorr_nonneg _ _ _ _ p.1 p.2)
      _ = _ := by dsimp only [S]; rw [Finset.sum_sigma]; simp only [Finset.sum_add_distrib]
  have hterm2 := mul_le_mul_of_nonneg_left hE₁ (inv_nonneg.mpr htot_pos.le)
  rw [horth] at htri
  linarith [show (q.totient : ℝ)⁻¹ * ((∑ d ∈ q.divisors.erase 1, ∑ χ ∈ prim d,
      ‖chenBilinearSum z₀ y₀ N M_star χ‖) +
      ∑ d ∈ q.divisors.erase 1, ∑ χ ∈ prim d, chenImprimCorr z₀ y₀ N q d χ) =
      (q.totient : ℝ)⁻¹ * (∑ d ∈ q.divisors.erase 1, ∑ χ ∈ prim d,
        ‖chenBilinearSum z₀ y₀ N M_star χ‖) +
      (q.totient : ℝ)⁻¹ * (∑ d ∈ q.divisors.erase 1, ∑ χ ∈ prim d, chenImprimCorr z₀ y₀ N q d χ) by ring]

/-- Helper bounding `∑_{q ≤ Q} φ(q)⁻¹ ∑_{d ∣ q, d > 1} ∑_{p ∣ q, p ∤ d, lo < p ≤ hi} ∑_{χ* mod d} ...`
via reindexing `(q, d, p) ↦ (p, d, q / (p * d))` and `sum_Icc_inv_totient_primitive_le_largeSieve`. -/
private lemma sum_Icc_imprimitive_prime_le {z₀ y₀ N Q lo hi : ℕ}
    (hQ : 1 ≤ Q) (hlo : 1 ≤ lo) (hQ_sq : (Q : ℝ) ≤ Real.sqrt (N : ℝ)) :
    (∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ)⁻¹ *
      ∑ d ∈ q.divisors.erase 1,
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
          ∑ p ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ d ∧ lo < p ∧ p ≤ hi),
            ‖∑ m ∈ Finset.Ioc 0 (N / p),
              (if IsChenTriple z₀ y₀ (p * m) then (1 : ℂ) else 0) * χ (m : ZMod d)‖) ≤
      192 * (Real.log (Q : ℝ) + 1) ^ 2 * ((N : ℝ) / (lo : ℝ)) := by
  let prim (d : ℕ) :=
    (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive
  let H (p d : ℕ) : ℝ :=
    ∑ χ ∈ prim d, ‖∑ m ∈ Finset.Ioc 0 (N / p),
      (if IsChenTriple z₀ y₀ (p * m) then (1 : ℂ) else 0) * χ (m : ZMod d)‖
  let Pq (q d : ℕ) := q.primeFactors.filter (fun p ↦ ¬ p ∣ d ∧ lo < p ∧ p ≤ hi)
  have hH_nn : ∀ p d, 0 ≤ H p d := fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hrew : (∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ)⁻¹ *
      ∑ d ∈ q.divisors.erase 1, ∑ χ ∈ prim d, ∑ p ∈ Pq q d,
        ‖∑ m ∈ Finset.Ioc 0 (N / p),
          (if IsChenTriple z₀ y₀ (p * m) then (1 : ℂ) else 0) * χ (m : ZMod d)‖) =
      ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors.erase 1, ∑ p ∈ Pq q d,
        (q.totient : ℝ)⁻¹ * H p d := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [Finset.sum_comm, Finset.mul_sum]
  rw [hrew]
  let S_L := (Finset.Icc 1 Q).sigma fun q ↦ (q.divisors.erase 1).sigma fun d ↦ Pq q d
  let S_R := (Finset.Ioc lo Q).sigma fun p ↦ (Finset.Icc 1 (Q / p)).sigma fun d ↦ Finset.Icc 1 Q
  let φ : (Σ _q : ℕ, Σ _d : ℕ, ℕ) → (Σ _p : ℕ, Σ _d : ℕ, ℕ) :=
    fun x ↦ ⟨x.2.2, ⟨x.2.1, x.1 / (x.2.2 * x.2.1)⟩⟩
  have hmaps : ∀ x ∈ S_L, φ x ∈ S_R := fun x hx ↦ by
    rcases Finset.mem_sigma.mp hx with ⟨hqI, hdp⟩
    rcases Finset.mem_sigma.mp hdp with ⟨hd_mem, hp_mem⟩
    rcases Finset.mem_Icc.mp hqI with ⟨hq1, hqQ⟩
    have hd_div := (Finset.mem_erase.mp hd_mem).2
    have hp_m := Finset.mem_filter.mp hp_mem
    have hp_pr := Nat.prime_of_mem_primeFactors hp_m.1
    have hmul_dvd : x.2.2 * x.2.1 ∣ x.1 :=
      (hp_pr.coprime_iff_not_dvd.mpr hp_m.2.1).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors hp_m.1) (Nat.dvd_of_mem_divisors hd_div)
    have hdm : x.2.2 * x.2.1 ≤ Q := (Nat.le_of_dvd hq1 hmul_dvd).trans hqQ
    have hp_le_Q : x.2.2 ≤ Q := (Nat.le_of_dvd hq1 (Nat.dvd_of_mem_primeFactors hp_m.1)).trans hqQ
    simp only [φ, S_R, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc]
    exact ⟨⟨hp_m.2.2.1, hp_le_Q⟩,
      ⟨Nat.pos_of_mem_divisors hd_div, (Nat.le_div_iff_mul_le hp_pr.pos).mpr (mul_comm x.2.1 x.2.2 ▸ hdm)⟩,
      Nat.div_pos (Nat.le_of_dvd hq1 hmul_dvd) (mul_pos hp_pr.pos (Nat.pos_of_mem_divisors hd_div)),
      (Nat.div_le_self _ _).trans hqQ⟩
  have hinj : Set.InjOn φ (S_L : Set (Σ _q : ℕ, Σ _d : ℕ, ℕ)) := by
    rintro ⟨q₁, d₁, p₁⟩ hx₁ ⟨q₂, d₂, p₂⟩ hx₂ heq
    have hd₁ := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx₁).2).1).2
    have hd₂ := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx₂).2).1).2
    have hp₁ := Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx₁).2).2
    have hp₂ := Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx₂).2).2
    have hm₁ : p₁ * d₁ ∣ q₁ := ((Nat.prime_of_mem_primeFactors hp₁.1).coprime_iff_not_dvd.mpr
      hp₁.2.1).mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp₁.1) hd₁
    have hm₂ : p₂ * d₂ ∣ q₂ := ((Nat.prime_of_mem_primeFactors hp₂.1).coprime_iff_not_dvd.mpr
      hp₂.2.1).mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp₂.1) hd₂
    have ep : p₁ = p₂ := congrArg Sigma.fst heq; subst ep
    have heq2 : (⟨d₁, q₁ / (p₁ * d₁)⟩ : Σ _ : ℕ, ℕ) = ⟨d₂, q₂ / (p₁ * d₂)⟩ :=
      eq_of_heq (Sigma.ext_iff.mp heq).2
    have ed : d₁ = d₂ := congrArg Sigma.fst heq2; subst ed
    have em : q₁ / (p₁ * d₁) = q₂ / (p₁ * d₁) := eq_of_heq (Sigma.ext_iff.mp heq2).2
    have eq_q : q₁ = q₂ := by rw [← Nat.mul_div_cancel' hm₁, em, Nat.mul_div_cancel' hm₂]
    subst eq_q; rfl
  have hpt : ∀ x ∈ S_L, (x.1.totient : ℝ)⁻¹ * H x.2.2 x.2.1 ≤
      2 * ((φ x).1 : ℝ)⁻¹ * ((φ x).2.1.totient : ℝ)⁻¹ * ((φ x).2.2.totient : ℝ)⁻¹ *
        H (φ x).1 (φ x).2.1 := fun x hx ↦ by
    rcases Finset.mem_sigma.mp hx with ⟨hqI, hdp⟩
    rcases Finset.mem_sigma.mp hdp with ⟨hd_mem, hp_mem⟩
    have hq1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hqI).1
    have hd_div := (Finset.mem_erase.mp hd_mem).2
    have hp_m := Finset.mem_filter.mp hp_mem
    have hp_pr := Nat.prime_of_mem_primeFactors hp_m.1
    have hmul_dvd : x.2.2 * x.2.1 ∣ x.1 :=
      (hp_pr.coprime_iff_not_dvd.mpr hp_m.2.1).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors hp_m.1) (Nat.dvd_of_mem_divisors hd_div)
    let m := x.1 / (x.2.2 * x.2.1)
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hq1 hmul_dvd)
      (mul_pos hp_pr.pos (Nat.pos_of_mem_divisors hd_div))
    have htot_lb : x.2.2.totient * x.2.1.totient * m.totient ≤ x.1.totient := by
      rw [show x.1 = x.2.2 * (x.2.1 * m) from by rw [← mul_assoc]; exact (Nat.mul_div_cancel' hmul_dvd).symm,
        mul_assoc]
      exact (Nat.mul_le_mul_left _ (Nat.totient_super_multiplicative x.2.1 m)).trans
        (Nat.totient_super_multiplicative _ _)
    have hp_tot : x.2.2 ≤ 2 * x.2.2.totient := by
      rw [Nat.totient_prime hp_pr]; have := hp_pr.two_le; omega
    have htot_pos : (0 : ℝ) < (x.2.2.totient : ℝ) * x.2.1.totient * m.totient := by
      have := Nat.totient_pos.mpr hp_pr.pos
      have := Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hd_div)
      have := Nat.totient_pos.mpr hm1; positivity
    have h1 : (x.1.totient : ℝ)⁻¹ ≤
        (x.2.2.totient : ℝ)⁻¹ * (x.2.1.totient : ℝ)⁻¹ * (m.totient : ℝ)⁻¹ := by
      rw [← mul_inv, ← mul_inv]; exact inv_anti₀ htot_pos (by exact_mod_cast htot_lb)
    have h2 : (x.2.2.totient : ℝ)⁻¹ ≤ 2 * (x.2.2 : ℝ)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hp_pr.pos)),
        mul_assoc, mul_comm _ (x.2.2.totient : ℝ), ← mul_assoc,
        le_mul_inv_iff₀ (Nat.cast_pos.mpr hp_pr.pos), one_mul]
      exact_mod_cast hp_tot
    dsimp [φ]; exact mul_le_mul_of_nonneg_right (h1.trans (by gcongr)) (hH_nn _ _)
  have hstep1 : (∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors.erase 1, ∑ p ∈ Pq q d,
      (q.totient : ℝ)⁻¹ * H p d) ≤
      2 * (∑ m ∈ Finset.Icc 1 Q, (m.totient : ℝ)⁻¹) *
        ∑ p ∈ Finset.Ioc lo Q, (p : ℝ)⁻¹ * ∑ d ∈ Finset.Icc 1 (Q / p), (d.totient : ℝ)⁻¹ * H p d := by
    have hRHS_eq : (∑ y ∈ S_R, 2 * (y.1 : ℝ)⁻¹ * (y.2.1.totient : ℝ)⁻¹ * (y.2.2.totient : ℝ)⁻¹ * H y.1 y.2.1) =
        2 * (∑ m ∈ Finset.Icc 1 Q, (m.totient : ℝ)⁻¹) *
          ∑ p ∈ Finset.Ioc lo Q, (p : ℝ)⁻¹ * ∑ d ∈ Finset.Icc 1 (Q / p), (d.totient : ℝ)⁻¹ * H p d := by
      dsimp only [S_R]; rw [Finset.sum_sigma]; simp_rw [Finset.sum_sigma]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    calc _ = ∑ x ∈ S_L, (x.1.totient : ℝ)⁻¹ * H x.2.2 x.2.1 := by
          dsimp only [S_L]; symm; rw [Finset.sum_sigma]
          exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_sigma _ _ _
      _ ≤ ∑ x ∈ S_L, 2 * ((φ x).1 : ℝ)⁻¹ * ((φ x).2.1.totient : ℝ)⁻¹ *
            ((φ x).2.2.totient : ℝ)⁻¹ * H (φ x).1 (φ x).2.1 := Finset.sum_le_sum hpt
      _ = ∑ y ∈ S_L.image φ, 2 * (y.1 : ℝ)⁻¹ * (y.2.1.totient : ℝ)⁻¹ *
            (y.2.2.totient : ℝ)⁻¹ * H y.1 y.2.1 :=
          (Finset.sum_image (f := fun y : Σ _ : ℕ, Σ _ : ℕ, ℕ ↦
            2 * (y.1 : ℝ)⁻¹ * (y.2.1.totient : ℝ)⁻¹ * (y.2.2.totient : ℝ)⁻¹ * H y.1 y.2.1)
            (fun x hx y hy h ↦ hinj hx hy h)).symm
      _ ≤ ∑ y ∈ S_R, 2 * (y.1 : ℝ)⁻¹ * (y.2.1.totient : ℝ)⁻¹ *
            (y.2.2.totient : ℝ)⁻¹ * H y.1 y.2.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ by
            rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact hmaps x hx)
            fun _ _ _ ↦ by positivity
      _ = _ := hRHS_eq
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  have hinner : ∀ p ∈ Finset.Ioc lo Q,
      ∑ d ∈ Finset.Icc 1 (Q / p), (d.totient : ℝ)⁻¹ * H p d ≤
        4 * (Real.log (Q : ℝ) + 1) * ((N : ℝ) / (p : ℝ)) := fun p hp ↦ by
    rcases Finset.mem_Ioc.mp hp with ⟨hp_lo, hp_Q⟩
    have hp_pos : 0 < p := by omega
    have hD1 : 1 ≤ Q / p := Nat.div_pos hp_Q hp_pos
    have hls := sum_Icc_inv_totient_primitive_le_largeSieve hD1 (M := N / p)
      (fun m ↦ if IsChenTriple z₀ y₀ (p * m) then (1 : ℂ) else 0) (fun _ ↦ by split_ifs <;> simp)
    have hlogD : Real.log ((Q / p : ℕ) : ℝ) + 1 ≤ Real.log (Q : ℝ) + 1 := by
      have := Real.log_le_log (Nat.cast_pos.mpr hD1) (Nat.cast_le.mpr (Nat.div_le_self Q p))
      linarith
    have hsq_log : Real.sqrt (Real.log ((Q / p : ℕ) : ℝ) + 1) ≤ Real.log (Q : ℝ) + 1 := by
      refine (Real.sqrt_le_sqrt hlogD).trans ?_
      rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
    have hMp : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := Nat.cast_div_le
    have hQp : ((Q / p : ℕ) : ℝ) ≤ (Q : ℝ) / (p : ℝ) := Nat.cast_div_le
    have hDsqrt : ((Q / p : ℕ) : ℝ) * Real.sqrt ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := by
      have h1 : (Q : ℝ) / (p : ℝ) * Real.sqrt ((N : ℝ) / (p : ℝ)) ≤ (N : ℝ) / (p : ℝ) := by
        have hsqrt_le : Real.sqrt ((N : ℝ) / (p : ℝ)) ≤ Real.sqrt (N : ℝ) :=
          Real.sqrt_le_sqrt (div_le_self (Nat.cast_nonneg N) (by exact_mod_cast hp_pos))
        calc (Q : ℝ) / (p : ℝ) * Real.sqrt ((N : ℝ) / (p : ℝ))
            ≤ (Q : ℝ) / (p : ℝ) * Real.sqrt (N : ℝ) :=
              mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
          _ = ((Q : ℝ) * Real.sqrt (N : ℝ)) / (p : ℝ) := by ring
          _ ≤ (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) / (p : ℝ) := by gcongr
          _ = (N : ℝ) / (p : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]
      exact (mul_le_mul hQp (Real.sqrt_le_sqrt hMp) (Real.sqrt_nonneg _) (by positivity)).trans h1
    refine hls.trans ?_
    calc 2 * Real.sqrt (Real.log ((Q / p : ℕ) : ℝ) + 1) *
          (((Q / p : ℕ) : ℝ) * Real.sqrt ((N / p : ℕ) : ℝ) + ((N / p : ℕ) : ℝ))
        ≤ 2 * (Real.log (Q : ℝ) + 1) * ((N : ℝ) / (p : ℝ) + (N : ℝ) / (p : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq_log (by norm_num)) (add_le_add hDsqrt hMp)
            (by positivity) (by positivity)
      _ = 4 * (Real.log (Q : ℝ) + 1) * ((N : ℝ) / (p : ℝ)) := by ring
  have hinv_sq : ∑ p ∈ Finset.Ioc lo Q, ((p : ℝ) ^ 2)⁻¹ ≤ 2 / (lo : ℝ) :=
    sum_Ioc_inv_sq_le hlo
  have hpsum : ∑ p ∈ Finset.Ioc lo Q, (p : ℝ)⁻¹ * ∑ d ∈ Finset.Icc 1 (Q / p), (d.totient : ℝ)⁻¹ * H p d ≤
      8 * (Real.log (Q : ℝ) + 1) * ((N : ℝ) / (lo : ℝ)) := by
    calc _ ≤ ∑ p ∈ Finset.Ioc lo Q, (p : ℝ)⁻¹ * (4 * (Real.log (Q : ℝ) + 1) * ((N : ℝ) / (p : ℝ))) :=
          Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (hinner p hp) (by positivity)
      _ = 4 * (Real.log (Q : ℝ) + 1) * (N : ℝ) * ∑ p ∈ Finset.Ioc lo Q, ((p : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ ≤ 4 * (Real.log (Q : ℝ) + 1) * (N : ℝ) * (2 / (lo : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_sq (by positivity)
      _ = 8 * (Real.log (Q : ℝ) + 1) * ((N : ℝ) / (lo : ℝ)) := by ring
  have htot := Nat.sum_Icc_inv_totient_le Q
  calc _ ≤ 2 * (12 * (Real.log (Q : ℝ) + 1)) * (8 * (Real.log (Q : ℝ) + 1) * ((N : ℝ) / (lo : ℝ))) :=
        hstep1.trans (mul_le_mul (mul_le_mul_of_nonneg_left htot (by norm_num)) hpsum
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (hH_nn _ _))) (by positivity))
    _ = 192 * (Real.log (Q : ℝ) + 1) ^ 2 * ((N : ℝ) / (lo : ℝ)) := by ring

/-- Trivial bound for the depth-2 double-prime imprimitive correction `g = p₁ * p > z₀ * y₀`. -/
private lemma sum_Icc_imprimitive_pair_le {z₀ y₀ N Q : ℕ} (hQ : 1 ≤ Q) (hz₀ : 1 ≤ z₀) (hy₀ : 1 ≤ y₀) :
    (∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ)⁻¹ *
      ∑ d ∈ q.divisors.erase 1,
        ∑ _χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
          ∑ p₁ ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ d ∧ z₀ < p ∧ p ≤ y₀),
            ∑ p ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ d ∧ y₀ < p),
              ((N / (p₁ * p) : ℕ) : ℝ)) ≤
      96 * (Real.log (Q : ℝ) + 1) * (N : ℝ) * (Q : ℝ) / ((z₀ : ℝ) * (y₀ : ℝ)) ^ 2 := by
  let prim (d : ℕ) :=
    (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive
  let P₁ (q d : ℕ) := q.primeFactors.filter (fun p ↦ ¬ p ∣ d ∧ z₀ < p ∧ p ≤ y₀)
  let P₂ (q d : ℕ) := q.primeFactors.filter (fun p ↦ ¬ p ∣ d ∧ y₀ < p)
  have h1 : ∀ q ∈ Finset.Icc 1 Q,
      (q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors.erase 1, ∑ _χ ∈ prim d,
        ∑ p₁ ∈ P₁ q d, ∑ p ∈ P₂ q d, ((N / (p₁ * p) : ℕ) : ℝ) ≤
      ∑ d ∈ q.divisors.erase 1, ∑ p₁ ∈ P₁ q d, ∑ p ∈ P₂ q d,
        (q.totient : ℝ)⁻¹ * (d.totient : ℝ) * ((N : ℝ) / ((p₁ * p : ℕ) : ℝ)) := fun q _ ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hd).2
    rw [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hcard : ((prim d).card : ℝ) ≤ (d.totient : ℝ) := by
      have h := Chebyshev.inv_totient_mul_card_primitive_le_one hd1
      rwa [inv_mul_le_one₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1))] at h
    have hdiv : ((N / (p₁ * p) : ℕ) : ℝ) ≤ (N : ℝ) / ((p₁ * p : ℕ) : ℝ) := Nat.cast_div_le
    calc (q.totient : ℝ)⁻¹ * (((prim d).card : ℝ) * ((N / (p₁ * p) : ℕ) : ℝ))
        ≤ (q.totient : ℝ)⁻¹ * ((d.totient : ℝ) * ((N : ℝ) / ((p₁ * p : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hcard hdiv (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (by positivity)
      _ = (q.totient : ℝ)⁻¹ * (d.totient : ℝ) * ((N : ℝ) / ((p₁ * p : ℕ) : ℝ)) := by ring
  let S_L := (Finset.Icc 1 Q).sigma fun q ↦ (q.divisors.erase 1).sigma fun d ↦
    (P₁ q d).sigma fun p₁ ↦ P₂ q d
  let S_R := (Finset.Ioc (z₀ * y₀) Q).sigma fun g ↦ (Finset.Icc 1 (Q / g)).sigma fun _d ↦ Finset.Icc 1 Q
  let φ : (Σ _q : ℕ, Σ _d : ℕ, Σ _p₁ : ℕ, ℕ) → (Σ _g : ℕ, Σ _d : ℕ, ℕ) :=
    fun x ↦ ⟨x.2.2.1 * x.2.2.2, ⟨x.2.1, x.1 / (x.2.2.1 * x.2.2.2 * x.2.1)⟩⟩
  have hmaps : ∀ x ∈ S_L, φ x ∈ S_R := fun x hx ↦ by
    rcases Finset.mem_sigma.mp hx with ⟨hqI, hrest1⟩
    rcases Finset.mem_sigma.mp hrest1 with ⟨hd_mem, hrest2⟩
    rcases Finset.mem_sigma.mp hrest2 with ⟨hp₁_mem, hp₂_mem⟩
    rcases Finset.mem_Icc.mp hqI with ⟨hq1, hqQ⟩
    have hd_div := (Finset.mem_erase.mp hd_mem).2
    have h1m := Finset.mem_filter.mp hp₁_mem
    have h2m := Finset.mem_filter.mp hp₂_mem
    have hp₁ := Nat.prime_of_mem_primeFactors h1m.1
    have hp₂ := Nat.prime_of_mem_primeFactors h2m.1
    have hcop12 : x.2.2.1.Coprime x.2.2.2 := (Nat.coprime_primes hp₁ hp₂).mpr (by omega)
    have hg_dvd : x.2.2.1 * x.2.2.2 ∣ x.1 :=
      hcop12.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors h1m.1) (Nat.dvd_of_mem_primeFactors h2m.1)
    have hcop_gd : (x.2.2.1 * x.2.2.2).Coprime x.2.1 :=
      (hp₁.coprime_iff_not_dvd.mpr h1m.2.1).mul_left (hp₂.coprime_iff_not_dvd.mpr h2m.2.1)
    have hmul_dvd : x.2.2.1 * x.2.2.2 * x.2.1 ∣ x.1 :=
      hcop_gd.mul_dvd_of_dvd_of_dvd hg_dvd (Nat.dvd_of_mem_divisors hd_div)
    have hg_gt : z₀ * y₀ < x.2.2.1 * x.2.2.2 :=
      Nat.mul_lt_mul'' h1m.2.2.1 h2m.2.2
    have hg_le : x.2.2.1 * x.2.2.2 ≤ Q := (Nat.le_of_dvd hq1 hg_dvd).trans hqQ
    have hgd_le : x.2.2.1 * x.2.2.2 * x.2.1 ≤ Q := (Nat.le_of_dvd hq1 hmul_dvd).trans hqQ
    simp only [φ, S_R, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc]
    exact ⟨⟨hg_gt, hg_le⟩,
      ⟨Nat.pos_of_mem_divisors hd_div,
       (Nat.le_div_iff_mul_le (Nat.mul_pos hp₁.pos hp₂.pos)).mpr (mul_comm x.2.1 _ ▸ hgd_le)⟩,
      Nat.div_pos (Nat.le_of_dvd hq1 hmul_dvd)
        (Nat.mul_pos (Nat.mul_pos hp₁.pos hp₂.pos) (Nat.pos_of_mem_divisors hd_div)),
      (Nat.div_le_self _ _).trans hqQ⟩
  have hinj : Set.InjOn φ (S_L : Set (Σ _q : ℕ, Σ _d : ℕ, Σ _p₁ : ℕ, ℕ)) := by
    rintro ⟨q₁, d₁, a₁, b₁⟩ hx₁ ⟨q₂, d₂, a₂, b₂⟩ hx₂ heq
    have h1d := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx₁).2).1).2
    have h2d := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx₂).2).1).2
    have ha₁ := Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx₁).2).2).1
    have hb₁ := Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx₁).2).2).2
    have ha₂ := Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx₂).2).2).1
    have hb₂ := Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx₂).2).2).2
    have eg : a₁ * b₁ = a₂ * b₂ := congrArg Sigma.fst heq
    have hpa₁ := Nat.prime_of_mem_primeFactors ha₁.1
    have hpb₁ := Nat.prime_of_mem_primeFactors hb₁.1
    have hpa₂ := Nat.prime_of_mem_primeFactors ha₂.1
    have hpb₂ := Nat.prime_of_mem_primeFactors hb₂.1
    have ea : a₁ = a₂ := by
      rcases hpa₁.dvd_mul.mp (eg ▸ dvd_mul_right a₁ b₁) with h | h
      · exact ((Nat.dvd_prime hpa₂).mp h).resolve_left hpa₁.ne_one
      · have := ((Nat.dvd_prime hpb₂).mp h).resolve_left hpa₁.ne_one
        have := ha₁.2.2.2; have := hb₂.2.2; omega
    subst ea
    have eb : b₁ = b₂ := Nat.mul_left_cancel hpa₁.pos eg
    subst eb
    have heq2 : (⟨d₁, q₁ / (a₁ * b₁ * d₁)⟩ : Σ _ : ℕ, ℕ) = ⟨d₂, q₂ / (a₁ * b₁ * d₂)⟩ :=
      eq_of_heq (Sigma.ext_iff.mp heq).2
    have ed : d₁ = d₂ := congrArg Sigma.fst heq2; subst ed
    have em : q₁ / (a₁ * b₁ * d₁) = q₂ / (a₁ * b₁ * d₁) := eq_of_heq (Sigma.ext_iff.mp heq2).2
    have hcop_ab : a₁.Coprime b₁ := (Nat.coprime_primes hpa₁ hpb₁).mpr (by have := ha₁.2.2.2; have := hb₁.2.2; omega)
    have hm₁ : a₁ * b₁ * d₁ ∣ q₁ :=
      ((hpa₁.coprime_iff_not_dvd.mpr ha₁.2.1).mul_left (hpb₁.coprime_iff_not_dvd.mpr hb₁.2.1)).mul_dvd_of_dvd_of_dvd
        (hcop_ab.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors ha₁.1) (Nat.dvd_of_mem_primeFactors hb₁.1)) h1d
    have hm₂ : a₁ * b₁ * d₁ ∣ q₂ :=
      ((hpa₁.coprime_iff_not_dvd.mpr ha₂.2.1).mul_left (hpb₁.coprime_iff_not_dvd.mpr hb₂.2.1)).mul_dvd_of_dvd_of_dvd
        (hcop_ab.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors ha₂.1) (Nat.dvd_of_mem_primeFactors hb₂.1)) h2d
    have eq_q : q₁ = q₂ := by rw [← Nat.mul_div_cancel' hm₁, em, Nat.mul_div_cancel' hm₂]
    subst eq_q; rfl
  have hpt : ∀ x ∈ S_L,
      (x.1.totient : ℝ)⁻¹ * (x.2.1.totient : ℝ) * ((N : ℝ) / ((x.2.2.1 * x.2.2.2 : ℕ) : ℝ)) ≤
        4 * (N : ℝ) * (((φ x).1 : ℝ) ^ 2)⁻¹ * ((φ x).2.2.totient : ℝ)⁻¹ := fun x hx ↦ by
    rcases Finset.mem_sigma.mp hx with ⟨hqI, hrest1⟩
    rcases Finset.mem_sigma.mp hrest1 with ⟨hd_mem, hrest2⟩
    rcases Finset.mem_sigma.mp hrest2 with ⟨hp₁_mem, hp₂_mem⟩
    have hq1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hqI).1
    have hd_div := (Finset.mem_erase.mp hd_mem).2
    have h1m := Finset.mem_filter.mp hp₁_mem
    have h2m := Finset.mem_filter.mp hp₂_mem
    have hp₁ := Nat.prime_of_mem_primeFactors h1m.1
    have hp₂ := Nat.prime_of_mem_primeFactors h2m.1
    have hcop12 : x.2.2.1.Coprime x.2.2.2 := (Nat.coprime_primes hp₁ hp₂).mpr (by omega)
    have hg_dvd : x.2.2.1 * x.2.2.2 ∣ x.1 :=
      hcop12.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors h1m.1) (Nat.dvd_of_mem_primeFactors h2m.1)
    have hcop_gd : (x.2.2.1 * x.2.2.2).Coprime x.2.1 :=
      (hp₁.coprime_iff_not_dvd.mpr h1m.2.1).mul_left (hp₂.coprime_iff_not_dvd.mpr h2m.2.1)
    have hmul_dvd : x.2.2.1 * x.2.2.2 * x.2.1 ∣ x.1 :=
      hcop_gd.mul_dvd_of_dvd_of_dvd hg_dvd (Nat.dvd_of_mem_divisors hd_div)
    let g := x.2.2.1 * x.2.2.2
    let m := x.1 / (g * x.2.1)
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hq1 hmul_dvd)
      (Nat.mul_pos (Nat.mul_pos hp₁.pos hp₂.pos) (Nat.pos_of_mem_divisors hd_div))
    have htot_lb : g.totient * x.2.1.totient * m.totient ≤ x.1.totient := by
      rw [show x.1 = g * (x.2.1 * m) from by rw [← mul_assoc]; exact (Nat.mul_div_cancel' hmul_dvd).symm,
        mul_assoc]
      exact (Nat.mul_le_mul_left _ (Nat.totient_super_multiplicative x.2.1 m)).trans
        (Nat.totient_super_multiplicative _ _)
    have hg_tot : g ≤ 4 * g.totient := by
      dsimp only [g]; rw [Nat.totient_mul hcop12, Nat.totient_prime hp₁, Nat.totient_prime hp₂]
      have h1 := hp₁.two_le; have h2 := hp₂.two_le
      calc x.2.2.1 * x.2.2.2 ≤ (2 * (x.2.2.1 - 1)) * (2 * (x.2.2.2 - 1)) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * ((x.2.2.1 - 1) * (x.2.2.2 - 1)) := by ring
    have htot_pos : (0 : ℝ) < (g.totient : ℝ) * x.2.1.totient * m.totient := by
      have := Nat.totient_pos.mpr (Nat.mul_pos hp₁.pos hp₂.pos)
      have := Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hd_div)
      have := Nat.totient_pos.mpr hm1; positivity
    have hinv_q : (x.1.totient : ℝ)⁻¹ ≤ (g.totient : ℝ)⁻¹ * (x.2.1.totient : ℝ)⁻¹ * (m.totient : ℝ)⁻¹ := by
      rw [← mul_inv, ← mul_inv]; exact inv_anti₀ htot_pos (by exact_mod_cast htot_lb)
    have hinv_g : (g.totient : ℝ)⁻¹ ≤ 4 * (g : ℝ)⁻¹ := by
      rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀
        (Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos hp₁.pos hp₂.pos)))
        (Nat.cast_pos.mpr (Nat.mul_pos hp₁.pos hp₂.pos))]
      have : (g : ℝ) ≤ 4 * (g.totient : ℝ) := by exact_mod_cast hg_tot
      linarith
    have hdt_ne : (x.2.1.totient : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hd_div))).ne'
    calc (x.1.totient : ℝ)⁻¹ * (x.2.1.totient : ℝ) * ((N : ℝ) / (g : ℝ))
        ≤ ((g.totient : ℝ)⁻¹ * (x.2.1.totient : ℝ)⁻¹ * (m.totient : ℝ)⁻¹) *
            (x.2.1.totient : ℝ) * ((N : ℝ) / (g : ℝ)) := by gcongr
      _ = (g.totient : ℝ)⁻¹ * (m.totient : ℝ)⁻¹ * ((N : ℝ) / (g : ℝ)) := by
          field_simp [hdt_ne]
      _ ≤ (4 * (g : ℝ)⁻¹) * (m.totient : ℝ)⁻¹ * ((N : ℝ) / (g : ℝ)) := by gcongr
      _ = 4 * (N : ℝ) * ((g : ℝ) ^ 2)⁻¹ * (m.totient : ℝ)⁻¹ := by ring
  have hRHS_eq : ∑ y ∈ S_R, 4 * (N : ℝ) * ((y.1 : ℝ) ^ 2)⁻¹ * (y.2.2.totient : ℝ)⁻¹ =
      4 * (N : ℝ) * (∑ m ∈ Finset.Icc 1 Q, (m.totient : ℝ)⁻¹) *
        ∑ g ∈ Finset.Ioc (z₀ * y₀) Q, ((Q / g : ℕ) : ℝ) * ((g : ℝ) ^ 2)⁻¹ := by
    dsimp only [S_R]; rw [Finset.sum_sigma]; simp_rw [Finset.sum_sigma]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp_rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    rw [← Finset.mul_sum]; ring
  have hg_sum : ∑ g ∈ Finset.Ioc (z₀ * y₀) Q, ((Q / g : ℕ) : ℝ) * ((g : ℝ) ^ 2)⁻¹ ≤
      2 * (Q : ℝ) / ((z₀ : ℝ) * (y₀ : ℝ)) ^ 2 := by
    have hstep : ∀ g ∈ Finset.Ioc (z₀ * y₀) Q,
        ((Q / g : ℕ) : ℝ) * ((g : ℝ) ^ 2)⁻¹ ≤ (Q : ℝ) / ((z₀ : ℝ) * (y₀ : ℝ)) * ((g : ℝ) ^ 2)⁻¹ := fun g hg ↦ by
      have hg_gt : z₀ * y₀ < g := (Finset.mem_Ioc.mp hg).1
      have hdiv : ((Q / g : ℕ) : ℝ) ≤ (Q : ℝ) / (g : ℝ) := Nat.cast_div_le
      have hle : (Q : ℝ) / (g : ℝ) ≤ (Q : ℝ) / ((z₀ : ℝ) * (y₀ : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg Q) (by positivity)
          (by exact_mod_cast hg_gt.le)
      exact mul_le_mul_of_nonneg_right (hdiv.trans hle) (by positivity)
    have hinv2 : ∑ g ∈ Finset.Ioc (z₀ * y₀) Q, ((g : ℝ) ^ 2)⁻¹ ≤ 2 / ((z₀ : ℝ) * (y₀ : ℝ)) := by
      simpa only [Nat.cast_mul] using sum_Ioc_inv_sq_le (b := Q) (Nat.mul_pos hz₀ hy₀)
    calc _ ≤ (Q : ℝ) / ((z₀ : ℝ) * (y₀ : ℝ)) * ∑ g ∈ Finset.Ioc (z₀ * y₀) Q, ((g : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hstep
      _ ≤ (Q : ℝ) / ((z₀ : ℝ) * (y₀ : ℝ)) * (2 / ((z₀ : ℝ) * (y₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv2 (by positivity)
      _ = 2 * (Q : ℝ) / ((z₀ : ℝ) * (y₀ : ℝ)) ^ 2 := by ring
  calc _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors.erase 1, ∑ p₁ ∈ P₁ q d, ∑ p ∈ P₂ q d,
          (q.totient : ℝ)⁻¹ * (d.totient : ℝ) * ((N : ℝ) / ((p₁ * p : ℕ) : ℝ)) := Finset.sum_le_sum h1
    _ = ∑ x ∈ S_L, (x.1.totient : ℝ)⁻¹ * (x.2.1.totient : ℝ) * ((N : ℝ) / ((x.2.2.1 * x.2.2.2 : ℕ) : ℝ)) := by
        dsimp only [S_L]; symm; rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_sigma _ _ _
    _ ≤ ∑ x ∈ S_L, 4 * (N : ℝ) * (((φ x).1 : ℝ) ^ 2)⁻¹ * ((φ x).2.2.totient : ℝ)⁻¹ :=
        Finset.sum_le_sum hpt
    _ = ∑ y ∈ S_L.image φ, 4 * (N : ℝ) * ((y.1 : ℝ) ^ 2)⁻¹ * (y.2.2.totient : ℝ)⁻¹ :=
        (Finset.sum_image (f := fun y : Σ _ : ℕ, Σ _ : ℕ, ℕ ↦
          4 * (N : ℝ) * ((y.1 : ℝ) ^ 2)⁻¹ * (y.2.2.totient : ℝ)⁻¹)
          (fun x hx y hy h ↦ hinj hx hy h)).symm
    _ ≤ ∑ y ∈ S_R, 4 * (N : ℝ) * ((y.1 : ℝ) ^ 2)⁻¹ * (y.2.2.totient : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ by
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact hmaps x hx)
          fun _ _ _ ↦ by positivity
    _ = 4 * (N : ℝ) * (∑ m ∈ Finset.Icc 1 Q, (m.totient : ℝ)⁻¹) *
          ∑ g ∈ Finset.Ioc (z₀ * y₀) Q, ((Q / g : ℕ) : ℝ) * ((g : ℝ) ^ 2)⁻¹ := hRHS_eq
    _ ≤ 4 * (N : ℝ) * (12 * (Real.log (Q : ℝ) + 1)) * (2 * (Q : ℝ) / ((z₀ : ℝ) * (y₀ : ℝ)) ^ 2) := by
        have htot := Nat.sum_Icc_inv_totient_le Q
        have hnn1 : 0 ≤ ∑ g ∈ Finset.Ioc (z₀ * y₀) Q, ((Q / g : ℕ) : ℝ) * ((g : ℝ) ^ 2)⁻¹ :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left htot (by positivity)) hg_sum hnn1 (by positivity)
    _ = 96 * (Real.log (Q : ℝ) + 1) * (N : ℝ) * (Q : ℝ) / ((z₀ : ℝ) * (y₀ : ℝ)) ^ 2 := by ring

/-! ### 3. Small-Conductor Siegel–Walfisz, Large-Conductor Bilinear Large Sieve, and Full BV -/

lemma norm_sum_Ioc_prime_char_le_sw {d : ℕ} (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) {B_sw C_sw c₃ : ℝ}
    (hB_sw : 0 < B_sw) (hC_sw : 0 < C_sw) (hc₃ : 0 < c₃)
    (hSW : ∀ (x : ℝ), 2 ≤ x → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ B_sw →
      ∀ (b : ℤ), IsCoprime b (q : ℤ) →
        |(Nat.primeCountingMod x q b : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ)| ≤
          C_sw * x * Real.exp (-c₃ * Real.sqrt (Real.log x)))
    {L U : ℕ} (hL2 : 2 ≤ L) (hLU : L ≤ U) (hdL : (d : ℝ) ≤ (Real.log (L : ℝ)) ^ B_sw) :
    ‖∑ p ∈ (Finset.Ioc L U).filter Nat.Prime, χ (p : ZMod d)‖ ≤
      2 * (d : ℝ) * C_sw * (U : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (L : ℝ))) := by
  have : NeZero d := ⟨by omega⟩
  have hd1 : 1 ≤ d := by omega
  have hL_r : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
  have hU_r : (2 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hL2.trans hLU
  have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
  have hlog_le : Real.log (L : ℝ) ≤ Real.log (U : ℝ) :=
    Real.log_le_log (by linarith) (Nat.cast_le.mpr hLU)
  have hdU : (d : ℝ) ≤ (Real.log (U : ℝ)) ^ B_sw :=
    hdL.trans (Real.rpow_le_rpow hlogL_pos.le hlog_le hB_sw.le)
  let R := (Finset.range d).filter (·.Coprime d)
  have hcop_eq : ∑ p ∈ (Finset.Ioc L U).filter Nat.Prime, χ (p : ZMod d) =
      ∑ p ∈ (Finset.Ioc L U).filter (fun p ↦ p.Prime ∧ p.Coprime d), χ (p : ZMod d) := by
    symm; refine Finset.sum_subset (fun p hp ↦ by simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩)
      fun p hp hnot ↦ ?_
    simp only [Finset.mem_filter] at hp
    exact MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime p d).mp
      fun hc ↦ hnot (Finset.mem_filter.mpr ⟨hp.1, hp.2, hc⟩))
  have hgroup : ∑ p ∈ (Finset.Ioc L U).filter (fun p ↦ p.Prime ∧ p.Coprime d), χ (p : ZMod d) =
      ∑ b ∈ R, χ (b : ZMod d) *
        (((Nat.primeCountingMod (U : ℝ) d b : ℝ) - (Nat.primeCountingMod (L : ℝ) d b : ℝ) : ℝ) : ℂ) := by
    have hpart : ∑ p ∈ (Finset.Ioc L U).filter (fun p ↦ p.Prime ∧ p.Coprime d), χ (p : ZMod d) =
        ∑ b ∈ R, ∑ _p ∈ (Finset.Ioc L U).filter (fun p ↦ p.Prime ∧ p % d = b), χ (b : ZMod d) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p ↦ p % d) (f := fun p ↦ χ (p : ZMod d))
        (s := (Finset.Ioc L U).filter (fun p ↦ p.Prime ∧ p.Coprime d)) (t := R)]
      · refine Finset.sum_congr rfl fun b hb ↦ ?_
        refine Finset.sum_bij (fun p _ ↦ p) ?_ (fun _ _ _ _ h ↦ h) ?_ ?_
        · intro p hp; simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1.1, hp.1.2.1, hp.2⟩
        · intro p hp; simp only [Finset.mem_filter] at hp
          have hp_cop : p.Coprime d := by
            rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hp.2.2]; exact (Finset.mem_filter.mp hb).2
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp.1, hp.2.1, hp_cop⟩, hp.2.2⟩, rfl⟩
        · intro p hp; simp only [Finset.mem_filter] at hp; congr 1; rw [← hp.2]; simp
      · intro p hp; simp only [Finset.mem_filter] at hp
        have hm : (p % d).Coprime d := by have h := hp.2.2; rwa [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec] at h
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p (by omega)), hm⟩
    rw [hpart]; refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; congr 1
    have hb_lt : b < d := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hsub : (Finset.Icc 1 L).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (b : ℤ) [ZMOD d]) ⊆
        (Finset.Icc 1 U).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (b : ℤ) [ZMOD d]) :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hLU)
    have hsdiff : (Finset.Ioc L U).filter (fun p : ℕ ↦ p.Prime ∧ p % d = b) =
        (Finset.Icc 1 U).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (b : ℤ) [ZMOD d]) \
          (Finset.Icc 1 L).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (b : ℤ) [ZMOD d]) := by
      ext p
      have hmod_iff : ((p : ℤ) ≡ (b : ℤ) [ZMOD d]) ↔ p % d = b := by
        rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast,
          ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hb_lt]
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_Icc, hmod_iff]
      constructor
      · rintro ⟨⟨hpL, hpU⟩, hp, hmod⟩
        exact ⟨⟨⟨by omega, hpU⟩, hp, hmod⟩, fun ⟨⟨_, hle⟩, _⟩ ↦ by omega⟩
      · rintro ⟨⟨⟨hp1, hpU⟩, hp, hmod⟩, hnot⟩
        exact ⟨⟨by by_contra hle; exact hnot ⟨⟨hp1, by omega⟩, hp, hmod⟩, hpU⟩, hp, hmod⟩
    have hcard_eq : ((Finset.Ioc L U).filter (fun p : ℕ ↦ p.Prime ∧ p % d = b)).card =
        Nat.primeCountingMod (U : ℝ) d b - Nat.primeCountingMod (L : ℝ) d b := by
      rw [Nat.primeCountingMod_def, Nat.primeCountingMod_def, Nat.floor_natCast, Nat.floor_natCast,
        hsdiff, Finset.card_sdiff_of_subset hsub]
    have hle_cnt : Nat.primeCountingMod (L : ℝ) d b ≤ Nat.primeCountingMod (U : ℝ) d b := by
      rw [Nat.primeCountingMod_def, Nat.primeCountingMod_def, Nat.floor_natCast, Nat.floor_natCast]
      exact Finset.card_le_card hsub
    rw [hcard_eq, Nat.cast_sub hle_cnt]; norm_cast
  have hzero : ∑ b ∈ R, χ (b : ZMod d) = 0 := by
    have h1 : ∑ b ∈ R, χ (b : ZMod d) = ∑ x : ZMod d, χ x := by
      symm
      rw [← Finset.sum_subset (s₁ := R.image (fun b : ℕ ↦ (b : ZMod d))) (Finset.subset_univ _)]
      · rw [Finset.sum_image]
        intro a ha b hb hab
        have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at this
      · intro x _ hx
        by_cases hxu : IsUnit x
        · exfalso; apply hx
          refine Finset.mem_image.mpr ⟨x.val, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (ZMod.val_lt x),
             (ZMod.isUnit_iff_coprime x.val d).mp (by simpa using hxu)⟩, by simp⟩
        · exact MulChar.map_nonunit χ hxu
    rw [h1]; exact MulChar.sum_eq_zero_of_ne_one hχ
  let li_diff : ℂ := ((TauCeti.Real.logIntegral (U : ℝ) / (d.totient : ℝ) -
    TauCeti.Real.logIntegral (L : ℝ) / (d.totient : ℝ) : ℝ) : ℂ)
  have hshift : (∑ b ∈ R, χ (b : ZMod d) *
        (((Nat.primeCountingMod (U : ℝ) d b : ℝ) - (Nat.primeCountingMod (L : ℝ) d b : ℝ) : ℝ) : ℂ)) =
      ∑ b ∈ R, χ (b : ZMod d) *
        ((((Nat.primeCountingMod (U : ℝ) d b : ℝ) - TauCeti.Real.logIntegral (U : ℝ) / (d.totient : ℝ)) -
          ((Nat.primeCountingMod (L : ℝ) d b : ℝ) - TauCeti.Real.logIntegral (L : ℝ) / (d.totient : ℝ)) : ℝ) : ℂ) := by
    have hz : ∑ b ∈ R, χ (b : ZMod d) * li_diff = 0 := by rw [← Finset.sum_mul, hzero, zero_mul]
    rw [← sub_zero (∑ b ∈ R, _), ← hz, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [li_diff, Complex.ofReal_sub]; ring
  rw [hcop_eq, hgroup, hshift]
  have hterm : ∀ b ∈ R, ‖χ (b : ZMod d) *
        ((((Nat.primeCountingMod (U : ℝ) d b : ℝ) - TauCeti.Real.logIntegral (U : ℝ) / (d.totient : ℝ)) -
          ((Nat.primeCountingMod (L : ℝ) d b : ℝ) - TauCeti.Real.logIntegral (L : ℝ) / (d.totient : ℝ)) : ℝ) : ℂ)‖ ≤
      2 * C_sw * (U : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (L : ℝ))) := fun b hb ↦ by
    have hb_cop : IsCoprime (b : ℤ) (d : ℤ) := (Finset.mem_filter.mp hb).2.isCoprime
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (abs_nonneg _) (DirichletCharacter.norm_le_one χ _)).trans
      ((abs_sub _ _).trans ?_)
    have hEU := hSW (U : ℝ) hU_r d hd1 hdU b hb_cop
    have hEL := hSW (L : ℝ) hL_r d hd1 hdL b hb_cop
    have hexp : Real.exp (-c₃ * Real.sqrt (Real.log (U : ℝ))) ≤
        Real.exp (-c₃ * Real.sqrt (Real.log (L : ℝ))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hlog_le) (by linarith))
    have hEU' : C_sw * (U : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (U : ℝ))) ≤
        C_sw * (U : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (L : ℝ))) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    have hEL' : C_sw * (L : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (L : ℝ))) ≤
        C_sw * (U : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (L : ℝ))) := by gcongr
    linarith
  have hcardR : (R.card : ℝ) ≤ (d : ℝ) :=
    Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq (Finset.card_range d))
  calc ‖∑ b ∈ R, _‖ ≤ ∑ b ∈ R, _ := norm_sum_le _ _
    _ ≤ ∑ _b ∈ R, (2 * C_sw * (U : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (L : ℝ)))) :=
        Finset.sum_le_sum hterm
    _ = (R.card : ℝ) * (2 * C_sw * (U : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (L : ℝ)))) := by simp
    _ ≤ (d : ℝ) * (2 * C_sw * (U : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (L : ℝ)))) :=
        mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = 2 * (d : ℝ) * C_sw * (U : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (L : ℝ))) := by ring

/-- Small-conductor Siegel–Walfisz bound for `chenBilinearSum`: summing over `r = p₂ * p₃` first
and applying Siegel–Walfisz to the prime inner sum `p₁ ∈ (z₀, min y₀ (N / r)]`. -/
private lemma norm_chenBilinearSum_le_sw {z₀ y₀ N M_star d : ℕ}
    (hz₀ : 2 ≤ z₀) (hN : 1 ≤ N) (_hMstar : N / z₀ ≤ M_star) (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) {B_sw C_sw c₃ : ℝ}
    (hB_sw : 0 < B_sw) (hC_sw : 0 < C_sw) (hc₃ : 0 < c₃)
    (hSW : ∀ (x : ℝ), 2 ≤ x → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ B_sw →
      ∀ (b : ℤ), IsCoprime b (q : ℤ) →
        |(Nat.primeCountingMod x q b : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ)| ≤
          C_sw * x * Real.exp (-c₃ * Real.sqrt (Real.log x)))
    (hdz₀ : (d : ℝ) ≤ (Real.log (z₀ : ℝ)) ^ B_sw) :
    ‖chenBilinearSum z₀ y₀ N M_star χ‖ ≤
      2 * (d : ℝ) * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
        Real.exp (-c₃ * Real.sqrt (Real.log (z₀ : ℝ))) := by
  have hrew : chenBilinearSum z₀ y₀ N M_star χ =
      ∑ r ∈ Finset.Icc 1 N, chenBeta y₀ M_star r * χ (r : ZMod d) *
        ∑ p₁ ∈ (Finset.Ioc z₀ (min y₀ (N / r))).filter Nat.Prime, χ (p₁ : ZMod d) := by
    dsimp only [chenBilinearSum]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [Finset.mul_sum]
    have hsub : (Finset.Ioc z₀ (min y₀ (N / r))) ⊆ Finset.Icc 1 N := fun m hm ↦ by
      rcases Finset.mem_Ioc.mp hm with ⟨hm1, hm2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, (hm2.trans (min_le_right _ _)).trans (Nat.div_le_self N r)⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rcases Finset.mem_Ioc.mp hm with ⟨hm1, hm2⟩
      have hmy : m ≤ y₀ := hm2.trans (min_le_left _ _)
      have hmr : m * r ≤ N := (Nat.le_div_iff_mul_le hr1).mp (hm2.trans (min_le_right _ _))
      dsimp only [chenAlpha]
      by_cases hp : m.Prime
      · simp only [hmr, ↓reduceIte, hp, hm1, hmy, and_self, one_mul, Nat.cast_mul, map_mul]; ring
      · simp [hp]
    · intro m hm hnot
      rw [Finset.mem_Ioc] at hnot
      by_cases hmr : m * r ≤ N
      · simp only [hmr, ↓reduceIte]
        have hα0 : chenAlpha z₀ y₀ m = 0 := by
          dsimp only [chenAlpha]; rw [ite_eq_right]
          rintro ⟨_, h1, h2⟩
          exact hnot ⟨h1, le_min h2 ((Nat.le_div_iff_mul_le hr1).mpr hmr)⟩
        simp [hα0]
      · simp only [hmr, ↓reduceIte]
  rw [hrew]
  have hterm : ∀ r ∈ Finset.Icc 1 N,
      ‖chenBeta y₀ M_star r * χ (r : ZMod d) *
        ∑ p₁ ∈ (Finset.Ioc z₀ (min y₀ (N / r))).filter Nat.Prime, χ (p₁ : ZMod d)‖ ≤
      2 * (d : ℝ) * C_sw * ((N : ℝ) * (r : ℝ)⁻¹) * Real.exp (-c₃ * Real.sqrt (Real.log (z₀ : ℝ))) :=
    fun r hr ↦ by
      rw [norm_mul, norm_mul]
      have h1 : ‖chenBeta y₀ M_star r‖ * ‖χ (r : ZMod d)‖ ≤ 1 :=
        (mul_le_of_le_one_left (norm_nonneg _) (chenBeta_norm_le_one y₀ M_star r)).trans
          (DirichletCharacter.norm_le_one χ _)
      refine (mul_le_of_le_one_left (norm_nonneg _) h1).trans ?_
      by_cases hle : z₀ ≤ min y₀ (N / r)
      · have hsw := norm_sum_Ioc_prime_char_le_sw hd hχ hB_sw hC_sw hc₃ hSW hz₀ hle hdz₀
        have hU : ((min y₀ (N / r) : ℕ) : ℝ) ≤ (N : ℝ) * (r : ℝ)⁻¹ := by
          rw [← div_eq_mul_inv]
          exact (Nat.cast_le.mpr (min_le_right _ _)).trans Nat.cast_div_le
        exact hsw.trans (by gcongr)
      · rw [Finset.Ioc_eq_empty_of_le (le_of_not_ge hle), Finset.filter_empty, Finset.sum_empty, norm_zero]
        positivity
  calc ‖∑ r ∈ Finset.Icc 1 N, _‖ ≤ ∑ r ∈ Finset.Icc 1 N, _ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.Icc 1 N,
          (2 * (d : ℝ) * C_sw * (N : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (z₀ : ℝ)))) * (r : ℝ)⁻¹ :=
        Finset.sum_le_sum fun r hr ↦ (hterm r hr).trans_eq (by ring)
    _ = (2 * (d : ℝ) * C_sw * (N : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (z₀ : ℝ)))) *
          ∑ r ∈ Finset.Icc 1 N, (r : ℝ)⁻¹ := by rw [← Finset.mul_sum]
    _ ≤ (2 * (d : ℝ) * C_sw * (N : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (z₀ : ℝ)))) *
          (Real.log (N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_le_log_add_one hN) (by positivity)
    _ = 2 * (d : ℝ) * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
          Real.exp (-c₃ * Real.sqrt (Real.log (z₀ : ℝ))) := by ring

lemma rpow_log_mul_exp_neg_sqrt_eventually_le {c A C : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, C * (Real.log x) ^ A * Real.exp (-c * Real.sqrt (Real.log x)) ≤ 1 := by
  have h0 : Tendsto (fun t : ℝ ↦ t ^ (2 * A) * Real.exp (-c * t)) atTop (𝓝 0) := by
    simpa [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * A) c hc
  have hlim : Tendsto (fun t : ℝ ↦ C * (t ^ (2 * A) * Real.exp (-c * t))) atTop (𝓝 (C * 0)) :=
    h0.const_mul C
  rw [mul_zero] at hlim
  have hcomp : Tendsto (fun x : ℝ ↦ C * ((Real.sqrt (Real.log x)) ^ (2 * A) *
      Real.exp (-c * Real.sqrt (Real.log x)))) atTop (𝓝 0) :=
    hlim.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [hcomp.eventually (Iio_mem_nhds zero_lt_one), eventually_gt_atTop (1 : ℝ)] with x hx h1
  have hlog : 0 < Real.log x := Real.log_pos h1
  have hpow : (Real.sqrt (Real.log x)) ^ (2 * A) = (Real.log x) ^ A := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlog.le]; congr 1; ring
  rw [hpow, ← mul_assoc] at hx; exact hx.le

lemma log_rpow_eventually_le_rpow {A δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ A ≤ x ^ δ := by
  have h := isLittleO_log_rpow_rpow_atTop A hδ
  filter_upwards [(h.tendsto_div_nhds_zero).eventually (Iio_mem_nhds zero_lt_one),
    eventually_gt_atTop (1 : ℝ)] with x hx h1
  have hpow : 0 < x ^ δ := Real.rpow_pos_of_pos (by linarith) δ
  exact (div_le_one hpow).mp hx.le

lemma nat_log_two_add_two_le_five_log {X n : ℕ} (hX16 : 16 ≤ X) (hn : n ≤ X) :
    ((Nat.log 2 n + 2 : ℕ) : ℝ) ≤ 5 * Real.log (X : ℝ) := by
  have hlogX2 : 2 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp 2 ≤ (X : ℝ) := by
      have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 : (Real.exp 1) ^ 2 ≤ (3 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 2
      have hX16r : (16 : ℝ) ≤ X := by exact_mod_cast hX16
      linarith
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) h1
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.log_zero_right, zero_add, Nat.cast_ofNat]; linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (X : ℝ) :=
    by exact_mod_cast (Nat.pow_log_le_self 2 hn_pos.ne').trans hn
  have hmul : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h1
  push_cast; nlinarith only [hmul, hlog2, hlogX2]

/-- Large-conductor primitive bilinear bound via `LargeSieve.compositeModulus_globalBilinear_le`. -/
private lemma chenTriple_bv_large_conductors {X B ε δ B_sw : ℝ}
    {z₀ y₀ N Q P₀ M_star : ℕ}
    (hX_ge : 1000 ≤ X) (hlogX : 64 ≤ Real.log X) (_hB : 0 < B)
    (hB_sw : B_sw = B + 8) (hδ : 0 < δ) (hδ_eps : δ ≤ ε) (hδ_32 : δ ≤ 1 / 32)
    (hz₀_1 : 1 ≤ z₀) (hz₀_r : X ^ (1 / 8 : ℝ) / 2 ≤ (z₀ : ℝ))
    (hMstar_ge : y₀ ≤ M_star) (hMstar_def : M_star = N / z₀)
    (hN_le : (N : ℝ) ≤ X / 2) (hN_16 : 16 ≤ N)
    (hQ_le : (Q : ℝ) ≤ X ^ (1 / 2 - ε)) (hQ_le_N : Q ≤ N)
    (hP₀_ge1 : 1 ≤ P₀) (hP₀_ge : (1 / (2 * (9 : ℝ) ^ B_sw)) * (Real.log X) ^ B_sw ≤ (P₀ : ℝ))
    (hlog_pow : (Real.log X) ^ (B + 12) ≤ X ^ (δ / 2))
    (hlog_const : 10 ^ 8 * (9 : ℝ) ^ B_sw ≤ (Real.log X) ^ (3 : ℝ)) :
    (8 * Real.log X) *
      (∑ d ∈ Finset.Ioc P₀ Q, (d.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
          ‖chenBilinearSum z₀ y₀ N M_star χ‖) ≤
      X / (4 * (Real.log X) ^ B) := by
  have hX_pos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  have hls := LargeSieve.compositeModulus_globalBilinear_le (N := N) (P₀ := P₀) (Q₀ := Q)
    (M_min := z₀) (M_star := M_star) hP₀_ge1 hz₀_1 (chenAlpha z₀ y₀) (chenBeta y₀ M_star)
    (B_α := 1) (B_β := 1) zero_le_one zero_le_one
    (fun m hm ↦ by
      dsimp only [chenAlpha]; rw [ite_eq_right]
      rintro ⟨_, h1, h2⟩; rcases hm with hle | hgt <;> omega)
    (fun r hr ↦ by dsimp only [chenBeta]; rw [ite_eq_right]; rintro ⟨h1, _⟩; omega)
    (fun M _ ↦ by
      calc ∑ m ∈ Finset.Icc 1 M, ‖chenAlpha z₀ y₀ m‖ ^ 2
          ≤ ∑ _m ∈ Finset.Icc 1 M, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ by
            have := chenAlpha_norm_le_one z₀ y₀ m; nlinarith [norm_nonneg (chenAlpha z₀ y₀ m)]
        _ = 1 * (M : ℝ) := by simp)
    (fun K _ ↦ by
      calc ∑ k ∈ Finset.Icc 1 K, ‖chenBeta y₀ M_star k‖ ^ 2
          ≤ ∑ _k ∈ Finset.Icc 1 K, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
            have := chenBeta_norm_le_one y₀ M_star k; nlinarith [norm_nonneg (chenBeta y₀ M_star k)]
        _ = 1 * (K : ℝ) := by simp)
  rw [mul_one, Real.sqrt_one, mul_one] at hls
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log X :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (hN_le.trans (by linarith))
  have hlM : ((Nat.log 2 M_star + 2 : ℕ) : ℝ) ≤ 5 * Real.log X :=
    (nat_log_two_add_two_le_five_log hN_16 (hMstar_def ▸ Nat.div_le_self N z₀)).trans (by linarith)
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
  have hMstar_r : (M_star : ℝ) ≤ X ^ (7 / 8 : ℝ) := by
    have h1 : (M_star : ℝ) ≤ (N : ℝ) / (z₀ : ℝ) := hMstar_def ▸ Nat.cast_div_le
    have h2 : (N : ℝ) / (z₀ : ℝ) ≤ (X / 2) / (X ^ (1 / 8 : ℝ) / 2) :=
      div_le_div₀ (by positivity) hN_le (by positivity) hz₀_r
    have h3 : (X / 2) / (X ^ (1 / 8 : ℝ) / 2) = X ^ (7 / 8 : ℝ) := by
      have hXeq : X = X ^ (7 / 8 : ℝ) * X ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      calc (X / 2) / (X ^ (1 / 8 : ℝ) / 2) = X / X ^ (1 / 8 : ℝ) := by ring
        _ = (X ^ (7 / 8 : ℝ) * X ^ (1 / 8 : ℝ)) / X ^ (1 / 8 : ℝ) := by rw [← hXeq]
        _ = X ^ (7 / 8 : ℝ) := mul_div_cancel_right₀ _ (by positivity)
    linarith
  have ht1 : (N : ℝ) / (P₀ : ℝ) ≤ X * (9 : ℝ) ^ B_sw / (Real.log X) ^ B_sw := by
    have h1 : (N : ℝ) / (P₀ : ℝ) ≤ (X / 2) / ((1 / (2 * (9 : ℝ) ^ B_sw)) * (Real.log X) ^ B_sw) :=
      div_le_div₀ (by positivity) hN_le (by positivity) hP₀_ge
    linarith [show (X / 2) / ((1 / (2 * (9 : ℝ) ^ B_sw)) * (Real.log X) ^ B_sw) =
      X * (9 : ℝ) ^ B_sw / (Real.log X) ^ B_sw by field_simp [show (Real.log X) ^ B_sw ≠ 0 by positivity]]
  have ht2 : 2 * Real.sqrt ((N : ℝ) * (M_star : ℝ)) ≤ 2 * X ^ (1 - δ) := by
    have hprod : (N : ℝ) * (M_star : ℝ) ≤ X ^ (15 / 8 : ℝ) := by
      calc (N : ℝ) * (M_star : ℝ) ≤ X * X ^ (7 / 8 : ℝ) := by gcongr; linarith
        _ = X ^ (1 : ℝ) * X ^ (7 / 8 : ℝ) := by rw [Real.rpow_one]
        _ = X ^ (15 / 8 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
    have hsq : Real.sqrt ((N : ℝ) * (M_star : ℝ)) ≤ X ^ (15 / 16 : ℝ) := by
      calc _ ≤ Real.sqrt (X ^ (15 / 8 : ℝ)) := Real.sqrt_le_sqrt hprod
        _ = X ^ (15 / 16 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]; norm_num
    exact mul_le_mul_of_nonneg_left
      (hsq.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))) zero_le_two
  have ht3 : (Q : ℝ) * Real.sqrt (N : ℝ) ≤ X ^ (1 - δ) := by
    have hsqN : Real.sqrt (N : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith)
    calc (Q : ℝ) * Real.sqrt (N : ℝ) ≤ X ^ (1 / 2 - ε) * X ^ (1 / 2 : ℝ) := by gcongr
      _ = X ^ (1 - ε) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
      _ ≤ X ^ (1 - δ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hpart1 : 320000 * (Real.log X) ^ 5 * (X * (9 : ℝ) ^ B_sw / (Real.log X) ^ B_sw) ≤
      X / (8 * (Real.log X) ^ B) := by
    have h1 : 320000 * (9 : ℝ) ^ B_sw * (Real.log X) ^ 5 * (8 * (Real.log X) ^ B) ≤
        (Real.log X) ^ B_sw := by
      have hc : 2560000 * (9 : ℝ) ^ B_sw ≤ (Real.log X) ^ (3 : ℝ) := by
        have h9pos : (0 : ℝ) ≤ (9 : ℝ) ^ B_sw := by positivity
        linarith
      calc 320000 * (9 : ℝ) ^ B_sw * (Real.log X) ^ 5 * (8 * (Real.log X) ^ B)
          = (2560000 * (9 : ℝ) ^ B_sw) * (Real.log X) ^ (5 : ℝ) * (Real.log X) ^ B := by
            rw [show (Real.log X) ^ (5 : ℝ) = (Real.log X) ^ (5 : ℕ) by
              exact_mod_cast (Real.rpow_natCast (Real.log X) 5)]; ring
        _ ≤ (Real.log X) ^ (3 : ℝ) * (Real.log X) ^ (5 : ℝ) * (Real.log X) ^ B := by gcongr
        _ = (Real.log X) ^ B_sw := by
            rw [← Real.rpow_add hlogX_pos, ← Real.rpow_add hlogX_pos, hB_sw]; congr 1; ring
    have hdiv : 320000 * (9 : ℝ) ^ B_sw * (Real.log X) ^ 5 / (Real.log X) ^ B_sw ≤
        1 / (8 * (Real.log X) ^ B) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv hX_pos.le
    linarith [show 320000 * (Real.log X) ^ 5 * (X * (9 : ℝ) ^ B_sw / (Real.log X) ^ B_sw) =
        320000 * (9 : ℝ) ^ B_sw * (Real.log X) ^ 5 / (Real.log X) ^ B_sw * X by ring,
      show 1 / (8 * (Real.log X) ^ B) * X = X / (8 * (Real.log X) ^ B) by ring]
  have hpart2 : 320000 * (Real.log X) ^ 5 * (3 * X ^ (1 - δ)) ≤ X / (8 * (Real.log X) ^ B) := by
    have hc : (7680000 : ℝ) ≤ (Real.log X) ^ (7 : ℝ) := by
      have h64 : (64 : ℝ) ^ (4 : ℕ) ≤ (Real.log X) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hlogX 4
      have h64' : (7680000 : ℝ) ≤ (Real.log X) ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        linarith [h64, show (7680000 : ℝ) ≤ (64 : ℝ) ^ (4 : ℕ) by norm_num]
      exact h64'.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have hpow : 7680000 * (Real.log X) ^ 5 * (Real.log X) ^ B ≤ X ^ δ := by
      calc 7680000 * (Real.log X) ^ 5 * (Real.log X) ^ B
          ≤ (Real.log X) ^ (7 : ℝ) * (Real.log X) ^ (5 : ℝ) * (Real.log X) ^ B := by
            rw [show (Real.log X) ^ (5 : ℝ) = (Real.log X) ^ (5 : ℕ) by
              exact_mod_cast (Real.rpow_natCast (Real.log X) 5)]; gcongr
        _ = (Real.log X) ^ (B + 12) := by
            rw [← Real.rpow_add hlogX_pos, ← Real.rpow_add hlogX_pos]; congr 1; ring
        _ ≤ X ^ (δ / 2) := hlog_pow
        _ ≤ X ^ δ := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have h1 : 7680000 * (Real.log X) ^ 5 * (Real.log X) ^ B * X ^ (1 - δ) ≤ X := by
      calc _ ≤ X ^ δ * X ^ (1 - δ) := by gcongr
        _ = X := by rw [← Real.rpow_add hX_pos, add_sub_cancel, Real.rpow_one]
    have h2 : 960000 * (Real.log X) ^ 5 * X ^ (1 - δ) ≤ X / (8 * (Real.log X) ^ B) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith [show 320000 * (Real.log X) ^ 5 * (3 * X ^ (1 - δ)) =
      960000 * (Real.log X) ^ 5 * X ^ (1 - δ) by ring]
  have hsum_ls : (∑ d ∈ Finset.Ioc P₀ Q, (d.totient : ℝ)⁻¹ *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
        ‖chenBilinearSum z₀ y₀ N M_star χ‖) ≤
      40000 * (Real.log X) ^ 4 * (X * (9 : ℝ) ^ B_sw / (Real.log X) ^ B_sw + 3 * X ^ (1 - δ)) := by
    refine hls.trans ?_
    exact mul_le_mul hpref (by linarith only [ht1, ht2, ht3]) (by positivity) (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hsum_ls (by positivity : 0 ≤ 8 * Real.log X)
  linarith [hmul, hpart1, hpart2,
    show 8 * Real.log X * (40000 * (Real.log X) ^ 4 *
      (X * (9 : ℝ) ^ B_sw / (Real.log X) ^ B_sw + 3 * X ^ (1 - δ))) =
      320000 * (Real.log X) ^ 5 * (X * (9 : ℝ) ^ B_sw / (Real.log X) ^ B_sw) +
      320000 * (Real.log X) ^ 5 * (3 * X ^ (1 - δ)) by ring,
    show X / (8 * (Real.log X) ^ B) + X / (8 * (Real.log X) ^ B) = X / (4 * (Real.log X) ^ B) by ring]

/-- Imprimitive correction sum bound for `exists_chenTriple_bombieri_vinogradov`. -/
private lemma chenTriple_bv_imprimitive_le {X B ε δ : ℝ} {z₀ y₀ N Q : ℕ}
    (hX1 : 1 ≤ X) (hlogX : 64 ≤ Real.log X) (hδ : 0 < δ) (hδ_eps : δ ≤ ε) (hδ_32 : δ ≤ 1 / 32)
    (hz₀_1 : 1 ≤ z₀) (hz₀_r : X ^ (1 / 8 : ℝ) / 2 ≤ (z₀ : ℝ))
    (hy₀_1 : 1 ≤ y₀) (hy₀_r : X ^ (1 / 3 : ℝ) / 2 ≤ (y₀ : ℝ)) (hzy : z₀ ≤ y₀)
    (hN_le : (N : ℝ) ≤ X / 2)
    (hQ1 : 1 ≤ Q) (hQ_le : (Q : ℝ) ≤ X ^ (1 / 2 - ε)) (hQ_sqN : (Q : ℝ) ≤ Real.sqrt (N : ℝ))
    (hlogQ_le : Real.log (Q : ℝ) ≤ Real.log X)
    (hlog_pow : (Real.log X) ^ (B + 12) ≤ X ^ (δ / 2)) :
    ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ)⁻¹ *
      (∑ d ∈ q.divisors.erase 1,
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
          chenImprimCorr z₀ y₀ N q d χ) ≤
      X / (4 * (Real.log X) ^ B) := by
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  let prim (d : ℕ) :=
    (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive
  have hsplit_imp : ∀ q ∈ Finset.Icc 1 Q,
      (q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors.erase 1, ∑ χ ∈ prim d,
        chenImprimCorr z₀ y₀ N q d χ =
      ((q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors.erase 1, ∑ χ ∈ prim d,
          ∑ p₁ ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ d ∧ z₀ < p ∧ p ≤ y₀),
            ‖∑ m ∈ Finset.Ioc 0 (N / p₁),
              (if IsChenTriple z₀ y₀ (p₁ * m) then (1 : ℂ) else 0) * χ (m : ZMod d)‖) +
      ((q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors.erase 1, ∑ χ ∈ prim d,
          ∑ p ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ d ∧ y₀ < p ∧ p ≤ Q),
            ‖∑ m ∈ Finset.Ioc 0 (N / p),
              (if IsChenTriple z₀ y₀ (p * m) then (1 : ℂ) else 0) * χ (m : ZMod d)‖) +
      ((q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors.erase 1, ∑ _χ ∈ prim d,
          ∑ p₁ ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ d ∧ z₀ < p ∧ p ≤ y₀),
            ∑ p ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ d ∧ y₀ < p),
              ((N / (p₁ * p) : ℕ) : ℝ)) := fun q hq ↦ by
    dsimp only [chenImprimCorr]
    have hP2_eq : ∀ d, q.primeFactors.filter (fun p ↦ ¬ p ∣ d ∧ y₀ < p) =
        q.primeFactors.filter (fun p ↦ ¬ p ∣ d ∧ y₀ < p ∧ p ≤ Q) := fun d ↦ by
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hp, h1, h2⟩ ↦ ⟨hp, h1, h2,
        (Nat.le_of_dvd (Finset.mem_Icc.mp hq).1 (Nat.dvd_of_mem_primeFactors hp)).trans
          (Finset.mem_Icc.mp hq).2⟩, fun ⟨hp, h1, h2, _⟩ ↦ ⟨hp, h1, h2⟩⟩
    simp_rw [hP2_eq, Finset.sum_add_distrib, mul_add]
  rw [Finset.sum_congr rfl hsplit_imp, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hi1 := sum_Icc_imprimitive_prime_le (z₀ := z₀) (y₀ := y₀) (hi := y₀) hQ1 hz₀_1 hQ_sqN
  have hi2 := sum_Icc_imprimitive_prime_le (z₀ := z₀) (y₀ := y₀) (lo := y₀) (hi := Q) hQ1 hy₀_1 hQ_sqN
  have hi3 := sum_Icc_imprimitive_pair_le (z₀ := z₀) (y₀ := y₀) (N := N) hQ1 hz₀_1 hy₀_1
  have hlogQ1 : Real.log (Q : ℝ) + 1 ≤ 2 * Real.log X := by linarith
  have h1_le : 192 * (Real.log (Q : ℝ) + 1) ^ 2 * ((N : ℝ) / (z₀ : ℝ)) ≤
      X / (12 * (Real.log X) ^ B) := by
    have hNz : (N : ℝ) / (z₀ : ℝ) ≤ X / (X ^ (1 / 8 : ℝ)) := by
      have h1 : (N : ℝ) / (z₀ : ℝ) ≤ (X / 2) / (X ^ (1 / 8 : ℝ) / 2) :=
        div_le_div₀ (by positivity) hN_le (by positivity) hz₀_r
      linarith [show (X / 2) / (X ^ (1 / 8 : ℝ) / 2) = X / X ^ (1 / 8 : ℝ) by ring]
    have hnum : 9216 * (Real.log X) ^ 2 * (Real.log X) ^ B ≤ X ^ (1 / 8 : ℝ) := by
      have h9216 : (9216 : ℝ) ≤ (Real.log X) ^ (10 : ℝ) := by
        have h64_3 : (64 : ℝ) ^ (3 : ℕ) ≤ (Real.log X) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hlogX 3
        have h64' : (9216 : ℝ) ≤ (Real.log X) ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          linarith [h64_3, show (9216 : ℝ) ≤ (64 : ℝ) ^ (3 : ℕ) by norm_num]
        exact h64'.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      calc 9216 * (Real.log X) ^ 2 * (Real.log X) ^ B
          ≤ (Real.log X) ^ (10 : ℝ) * (Real.log X) ^ (2 : ℝ) * (Real.log X) ^ B := by
            rw [Real.rpow_two]; gcongr
        _ = (Real.log X) ^ (B + 12) := by
            rw [← Real.rpow_add hlogX_pos, ← Real.rpow_add hlogX_pos]; congr 1; ring
        _ ≤ X ^ (δ / 2) := hlog_pow
        _ ≤ X ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hdiv : 768 * (Real.log X) ^ 2 / X ^ (1 / 8 : ℝ) ≤ 1 / (12 * (Real.log X) ^ B) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    calc 192 * (Real.log (Q : ℝ) + 1) ^ 2 * ((N : ℝ) / (z₀ : ℝ))
        ≤ 192 * (2 * Real.log X) ^ 2 * (X / X ^ (1 / 8 : ℝ)) := by gcongr
      _ = (768 * (Real.log X) ^ 2 / X ^ (1 / 8 : ℝ)) * X := by ring
      _ ≤ (1 / (12 * (Real.log X) ^ B)) * X := mul_le_mul_of_nonneg_right hdiv hX_pos.le
      _ = X / (12 * (Real.log X) ^ B) := by ring
  have h2_le : 192 * (Real.log (Q : ℝ) + 1) ^ 2 * ((N : ℝ) / (y₀ : ℝ)) ≤
      X / (12 * (Real.log X) ^ B) :=
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Nat.cast_pos.mpr hz₀_1) (Nat.cast_le.mpr hzy))
      (by positivity)).trans h1_le
  have h3_le : 96 * (Real.log (Q : ℝ) + 1) * (N : ℝ) * (Q : ℝ) / ((z₀ : ℝ) * (y₀ : ℝ)) ^ 2 ≤
      X / (12 * (Real.log X) ^ B) := by
    have hden : X ^ (11 / 12 : ℝ) / 16 ≤ ((z₀ : ℝ) * (y₀ : ℝ)) ^ 2 := by
      have h1 : X ^ (11 / 24 : ℝ) / 4 ≤ (z₀ : ℝ) * (y₀ : ℝ) := by
        calc X ^ (11 / 24 : ℝ) / 4 = (X ^ (1 / 8 : ℝ) / 2) * (X ^ (1 / 3 : ℝ) / 2) := by
              rw [show (X ^ (1 / 8 : ℝ) / 2) * (X ^ (1 / 3 : ℝ) / 2) =
                (X ^ (1 / 8 : ℝ) * X ^ (1 / 3 : ℝ)) / 4 by ring, ← Real.rpow_add hX_pos]; norm_num
          _ ≤ (z₀ : ℝ) * (y₀ : ℝ) := mul_le_mul hz₀_r hy₀_r (by positivity) (by positivity)
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [div_pow, ← Real.rpow_natCast (X ^ (11 / 24 : ℝ)) 2, ← Real.rpow_mul hX_pos.le] at h2
      norm_num at h2 ⊢; linarith
    have hnum_Q : (N : ℝ) * (Q : ℝ) ≤ (X / 2) * X ^ (1 / 2 : ℝ) :=
      mul_le_mul hN_le (hQ_le.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)))
        (Nat.cast_nonneg Q) (by positivity)
    have hrat : (X / 2) * X ^ (1 / 2 : ℝ) / (X ^ (11 / 12 : ℝ) / 16) = 8 * X / X ^ (5 / 12 : ℝ) := by
      have h1 : X ^ (11 / 12 : ℝ) = X ^ (1 / 2 : ℝ) * X ^ (5 / 12 : ℝ) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      rw [h1]; field_simp [show X ^ (1 / 2 : ℝ) ≠ 0 by positivity, show X ^ (5 / 12 : ℝ) ≠ 0 by positivity]
      ring
    have h512 : 18432 * Real.log X * (Real.log X) ^ B ≤ X ^ (5 / 12 : ℝ) := by
      have hc : (18432 : ℝ) ≤ (Real.log X) ^ (11 : ℝ) := by
        have h64_3 : (64 : ℝ) ^ (3 : ℕ) ≤ (Real.log X) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hlogX 3
        have h64' : (18432 : ℝ) ≤ (Real.log X) ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          linarith [h64_3, show (18432 : ℝ) ≤ (64 : ℝ) ^ (3 : ℕ) by norm_num]
        exact h64'.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      calc 18432 * Real.log X * (Real.log X) ^ B
          ≤ (Real.log X) ^ (11 : ℝ) * (Real.log X) ^ (1 : ℝ) * (Real.log X) ^ B := by
            rw [Real.rpow_one]; gcongr
        _ = (Real.log X) ^ (B + 12) := by
            rw [← Real.rpow_add hlogX_pos, ← Real.rpow_add hlogX_pos]; congr 1; ring
        _ ≤ X ^ (δ / 2) := hlog_pow
        _ ≤ X ^ (5 / 12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hdiv : 1536 * Real.log X / X ^ (5 / 12 : ℝ) ≤ 1 / (12 * (Real.log X) ^ B) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    calc 96 * (Real.log (Q : ℝ) + 1) * (N : ℝ) * (Q : ℝ) / ((z₀ : ℝ) * (y₀ : ℝ)) ^ 2
        = (96 * (Real.log (Q : ℝ) + 1)) * ((N : ℝ) * (Q : ℝ) / ((z₀ : ℝ) * (y₀ : ℝ)) ^ 2) := by ring
      _ ≤ (96 * (2 * Real.log X)) * (((X / 2) * X ^ (1 / 2 : ℝ)) / (X ^ (11 / 12 : ℝ) / 16)) :=
          mul_le_mul (by linarith) (div_le_div₀ (by positivity) hnum_Q (by positivity) hden)
            (by positivity) (by positivity)
      _ = (1536 * Real.log X / X ^ (5 / 12 : ℝ)) * X := by rw [hrat]; ring
      _ ≤ (1 / (12 * (Real.log X) ^ B)) * X := mul_le_mul_of_nonneg_right hdiv hX_pos.le
      _ = X / (12 * (Real.log X) ^ B) := by ring
  dsimp only [prim]
  linarith [hi1, hi2, hi3, h1_le, h2_le, h3_le,
    show X / (12 * (Real.log X) ^ B) + X / (12 * (Real.log X) ^ B) +
      X / (12 * (Real.log X) ^ B) = X / (4 * (Real.log X) ^ B) by ring]

/-- **Unconditional Bombieri–Vinogradov Theorem for Chen Triples**:
for every `ε > 0` and `B > 0`, eventually for large `X`, the discrepancy of
`chenTripleSet ⌊X^(1/8)⌋₊ ⌊X^(1/3)⌋₊ ⌊(X - 1)/2⌋₊` summed over all moduli
`1 ≤ q ≤ ⌊X^(1/2 - ε)⌋₊` is at most `X / (Real.log X)^B`. -/
theorem exists_chenTriple_bombieri_vinogradov {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) :
    ∀ᶠ X : ℝ in Filter.atTop,
      let z₀ := ⌊X ^ (1 / 8 : ℝ)⌋₊
      let y₀ := ⌊X ^ (1 / 3 : ℝ)⌋₊
      let N := ⌊(X - 1) / 2⌋₊
      let Q := ⌊X ^ (1 / 2 - ε)⌋₊
      ∑ q ∈ Finset.Icc 1 Q, chenTripleDiscrepancy z₀ y₀ N q ≤ X / (Real.log X) ^ B := by
  obtain ⟨c₃, hc₃, hSW_all⟩ := Nat.exists_abs_primeCountingMod_sub_logIntegral_le
  set B_sw : ℝ := B + 8
  have hB_sw : 0 < B_sw := by positivity
  obtain ⟨C_sw, hC_sw, hSW⟩ := hSW_all B_sw hB_sw
  set δ : ℝ := min (1 / 32 : ℝ) (min ε (1 / 16 : ℝ))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min hε (by norm_num))
  have hδ_le_eps : δ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_32 : δ ≤ 1 / 32 := min_le_left _ _
  filter_upwards [eventually_ge_atTop (Real.exp (max 64 (10 ^ 8 * (9 : ℝ) ^ B_sw))),
    rpow_log_mul_exp_neg_sqrt_eventually_le (c := c₃ / 3) (A := 3 * B_sw + 4) (C := 128 * C_sw) (by positivity),
    log_rpow_eventually_le_rpow (A := B + 12) (δ := δ / 2) (by positivity)] with X hXexp hsw_decay hlog_pow
  intro z₀ y₀ N Q
  have hlogX_max : max 64 (10 ^ 8 * (9 : ℝ) ^ B_sw) ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hXexp
  have hlogX : 64 ≤ Real.log X := (le_max_left _ _).trans hlogX_max
  have hlog_const : 10 ^ 8 * (9 : ℝ) ^ B_sw ≤ (Real.log X) ^ (3 : ℝ) := by
    have h1 : 10 ^ 8 * (9 : ℝ) ^ B_sw ≤ Real.log X := (le_max_right _ _).trans hlogX_max
    have h3 : (Real.log X) ^ (1 : ℝ) ≤ (Real.log X) ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h3
    exact h1.trans h3
  have hX_ge : 1000 ≤ X := by
    have h1 : (1000 : ℝ) ≤ 2 ^ 10 := by norm_num
    have h2 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 10
    have h3 : (Real.exp 1) ^ 10 = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    have h4 : Real.exp 10 ≤ Real.exp 64 := Real.exp_le_exp.mpr (by norm_num)
    have h5 : Real.exp 64 ≤ X := (Real.exp_le_exp.mpr (le_max_left _ _)).trans hXexp
    linarith
  have hX_pos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  have hz₀_r : X ^ (1 / 8 : ℝ) / 2 ≤ (z₀ : ℝ) := by
    have hge2 : (2 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
      have h1 : (2 : ℝ) ^ (8 : ℕ) ≤ (X ^ (1 / 8 : ℝ)) ^ (8 : ℕ) := by
        rw [← Real.rpow_natCast (X ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul hX_pos.le]; norm_num; linarith
      by_contra! hlt; linarith [pow_lt_pow_left₀ hlt (by positivity) (by decide : 8 ≠ 0)]
    linarith [Nat.lt_floor_add_one (X ^ (1 / 8 : ℝ))]
  have hz₀_le : (z₀ : ℝ) ≤ X ^ (1 / 8 : ℝ) := Nat.floor_le (by positivity)
  have hz₀_2 : 2 ≤ z₀ := Nat.le_floor <| by
    have h1 : (2 : ℝ) ^ (8 : ℕ) ≤ (X ^ (1 / 8 : ℝ)) ^ (8 : ℕ) := by
      rw [← Real.rpow_natCast (X ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul hX_pos.le]; norm_num; linarith
    by_contra! hlt; linarith [pow_lt_pow_left₀ hlt (by positivity) (by decide : 8 ≠ 0)]
  have hz₀_1 : 1 ≤ z₀ := by omega
  have hy₀_r : X ^ (1 / 3 : ℝ) / 2 ≤ (y₀ : ℝ) := by
    have hge2 : (2 : ℝ) ≤ X ^ (1 / 3 : ℝ) := by
      have h1 : (2 : ℝ) ^ (3 : ℕ) ≤ (X ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast (X ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hX_pos.le]; norm_num; linarith
      by_contra! hlt; linarith [pow_lt_pow_left₀ hlt (by positivity) (by decide : 3 ≠ 0)]
    linarith [Nat.lt_floor_add_one (X ^ (1 / 3 : ℝ))]
  have hy₀_1 : 1 ≤ y₀ := Nat.le_floor (by simpa using Real.one_le_rpow hX1 (by norm_num : (0 : ℝ) ≤ 1 / 3))
  have hN_le : (N : ℝ) ≤ X / 2 := (Nat.floor_le (by linarith)).trans (by linarith)
  have hN_ge : X / 4 ≤ (N : ℝ) := by linarith [Nat.lt_floor_add_one ((X - 1) / 2)]
  have hN_16 : 16 ≤ N := by exact_mod_cast (by linarith : (16 : ℝ) ≤ N)
  have hN_1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_1
  have hQ_le : (Q : ℝ) ≤ X ^ (1 / 2 - ε) := Nat.floor_le (by positivity)
  by_cases hQ0 : Q = 0
  · rw [hQ0, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]; positivity
  have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero hQ0
  have hQ_le_N : Q ≤ N := by
    have h1 : X ^ (1 / 2 - ε) ≤ X / 4 := by
      have h12 : X ^ (1 / 2 - ε) ≤ X ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      have h4 : (4 : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hX_pos.le]; linarith
      have := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hX_pos.le (1 / 2 : ℝ))
      rw [← Real.rpow_add hX_pos, add_halves, Real.rpow_one] at this; linarith
    exact_mod_cast (hQ_le.trans (h1.trans hN_ge))
  have hQ_sqN : (Q : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg Q) hN_pos.le]
    have hQ2 : (Q : ℝ) ^ 2 ≤ X ^ (1 - 2 * ε) := by
      calc (Q : ℝ) ^ 2 ≤ (X ^ (1 / 2 - ε)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 2
        _ = X ^ (1 - 2 * ε) := by
            rw [← Real.rpow_natCast (X ^ (1 / 2 - ε)) 2, ← Real.rpow_mul hX_pos.le]; congr 1; ring
    have h4 : (4 : ℝ) ≤ X ^ (2 * δ) := by
      have h4' : (4 : ℝ) ≤ (Real.log X) ^ (B + 12) := by
        have h64 : (64 : ℝ) ≤ (Real.log X) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
        exact (by norm_num : (4 : ℝ) ≤ 64).trans
          (h64.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)))
      exact (h4'.trans hlog_pow).trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
    have hmul := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hX_pos.le (1 - 2 * ε))
    rw [← Real.rpow_add hX_pos] at hmul
    have hleX : X ^ (1 - 2 * ε + 2 * δ) ≤ X := by
      have h := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : 1 - 2 * ε + 2 * δ ≤ 1)
      rwa [Real.rpow_one] at h
    linarith
  have hQ_y₀2 : Q ≤ y₀ ^ 2 := by
    have h1 : (Q : ℝ) ≤ (y₀ : ℝ) ^ 2 := by
      have hy2 : X ^ (2 / 3 : ℝ) / 4 ≤ (y₀ : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hy₀_r 2
        rw [div_pow, ← Real.rpow_natCast (X ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hX_pos.le] at this
        norm_num at this ⊢; linarith
      have h4 : (4 : ℝ) ≤ X ^ (1 / 6 : ℝ) := by
        have h1' : (4 : ℝ) ^ (6 : ℕ) ≤ (X ^ (1 / 6 : ℝ)) ^ (6 : ℕ) := by
          rw [← Real.rpow_natCast (X ^ (1 / 6 : ℝ)) 6, ← Real.rpow_mul hX_pos.le]; norm_num
          have h4096 : (4096 : ℝ) ≤ Real.exp 64 := by
            calc (4096 : ℝ) = (2 : ℝ) ^ 12 := by norm_num
              _ ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 12
              _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
              _ ≤ Real.exp 64 := Real.exp_le_exp.mpr (by norm_num)
          have h5 : Real.exp 64 ≤ X := (Real.exp_le_exp.mpr (le_max_left _ _)).trans hXexp
          linarith
        by_contra! hlt; linarith [pow_lt_pow_left₀ hlt (by positivity) (by decide : 6 ≠ 0)]
      have hmul := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hX_pos.le (1 / 2 - ε))
      rw [← Real.rpow_add hX_pos] at hmul
      have hle : X ^ (1 / 6 + (1 / 2 - ε)) ≤ X ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      linarith
    exact_mod_cast h1
  set M_star : ℕ := N / z₀
  have hMstar_ge : y₀ ≤ M_star := by
    have h1 : (y₀ : ℝ) * (z₀ : ℝ) ≤ (N : ℝ) := by
      have hy₀_le : (y₀ : ℝ) ≤ X ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
      calc (y₀ : ℝ) * (z₀ : ℝ) ≤ X ^ (1 / 3 : ℝ) * X ^ (1 / 8 : ℝ) := by gcongr
        _ = X ^ (11 / 24 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
        _ ≤ X / 4 := by
            have h4 : (4 : ℝ) ≤ X ^ (13 / 24 : ℝ) :=
              (by rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hX_pos.le]; linarith :
                (4 : ℝ) ≤ X ^ (1 / 2 : ℝ)).trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
            have := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hX_pos.le (11 / 24 : ℝ))
            rw [← Real.rpow_add hX_pos, show (11 / 24 : ℝ) + 13 / 24 = 1 by norm_num, Real.rpow_one] at this
            linarith
        _ ≤ (N : ℝ) := hN_ge
    exact (Nat.le_div_iff_mul_le hz₀_1).mpr (by exact_mod_cast h1)
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log X :=
    Real.log_le_log hN_pos (hN_le.trans (by linarith))
  have hlogQ_le : Real.log (Q : ℝ) ≤ Real.log X :=
    Real.log_le_log (Nat.cast_pos.mpr hQ1) ((Nat.cast_le.mpr hQ_le_N).trans (hN_le.trans (by linarith)))
  have hlogz₀_ge : (1 / 9 : ℝ) * Real.log X ≤ Real.log (z₀ : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hz₀_r
    rw [Real.log_div (by positivity) two_ne_zero, Real.log_rpow hX_pos] at h1
    have hlog2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
    linarith
  have hlogz₀_le : Real.log (z₀ : ℝ) ≤ Real.log X :=
    Real.log_le_log (Nat.cast_pos.mpr hz₀_1) (hz₀_le.trans (by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 8 : ℝ) ≤ 1)))
  let prim (d : ℕ) :=
    (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive
  have hcond := Finset.sum_le_sum fun q (hq : q ∈ Finset.Icc 1 Q) ↦
    chenTripleDiscrepancy_le_conductor (y₀ := y₀) (N := N) (M_star := M_star) hz₀_1 le_rfl
      (Finset.mem_Icc.mp hq).1 ((Finset.mem_Icc.mp hq).2.trans hQ_y₀2)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hcond
  -- Part A: coprimality loss ≤ X / (8 * (log X)^B)
  have hA : ∑ q ∈ Finset.Icc 1 Q,
      (q.totient : ℝ)⁻¹ * (((Nat.log 2 q + 1 : ℕ) : ℝ) * ((N : ℝ) / (z₀ : ℝ))) ≤
      X / (8 * (Real.log X) ^ B) := by
    have hlog2Q : ∀ q ∈ Finset.Icc 1 Q, ((Nat.log 2 q + 1 : ℕ) : ℝ) ≤ 3 * Real.log X := fun q hq ↦ by
      have h1N : (2 : ℝ) ^ Nat.log 2 q ≤ (N : ℝ) := by
        exact_mod_cast (Nat.pow_log_le_self 2 (by have := (Finset.mem_Icc.mp hq).1; omega)).trans
          ((Finset.mem_Icc.mp hq).2.trans hQ_le_N)
      have h1 : (2 : ℝ) ^ Nat.log 2 q ≤ X := h1N.trans (by linarith)
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      push_cast; nlinarith only [h2, hlog2, hlogX]
    have hNz : (N : ℝ) / (z₀ : ℝ) ≤ X / (X ^ (1 / 8 : ℝ) / 2) :=
      div_le_div₀ hX_pos.le (by linarith) (by positivity) hz₀_r
    have hsum_le : ∑ q ∈ Finset.Icc 1 Q,
        (q.totient : ℝ)⁻¹ * (((Nat.log 2 q + 1 : ℕ) : ℝ) * ((N : ℝ) / (z₀ : ℝ))) ≤
        (12 * (2 * Real.log X)) * (3 * Real.log X * (X / (X ^ (1 / 8 : ℝ) / 2))) := by
      have h1 : ∑ q ∈ Finset.Icc 1 Q,
          (q.totient : ℝ)⁻¹ * (((Nat.log 2 q + 1 : ℕ) : ℝ) * ((N : ℝ) / (z₀ : ℝ))) ≤
          (∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ)⁻¹) * (3 * Real.log X * (X / (X ^ (1 / 8 : ℝ) / 2))) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left
          (mul_le_mul (hlog2Q q hq) hNz (by positivity) (by positivity)) (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((Nat.sum_Icc_inv_totient_le Q).trans (by linarith)) (by positivity))
    have h2 : 1152 * (Real.log X) ^ 2 * (Real.log X) ^ B ≤ X ^ (1 / 8 : ℝ) := by
      have h1152 : (1152 : ℝ) ≤ (Real.log X) ^ (10 : ℝ) := by
        have h64_2 : (64 : ℝ) ^ (2 : ℕ) ≤ (Real.log X) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) hlogX 2
        have h64' : (1152 : ℝ) ≤ (Real.log X) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          linarith [h64_2, show (1152 : ℝ) ≤ (64 : ℝ) ^ (2 : ℕ) by norm_num]
        exact h64'.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      calc 1152 * (Real.log X) ^ 2 * (Real.log X) ^ B
          ≤ (Real.log X) ^ (10 : ℝ) * (Real.log X) ^ (2 : ℝ) * (Real.log X) ^ B := by
            rw [Real.rpow_two]; gcongr
        _ = (Real.log X) ^ (B + 12) := by
            rw [← Real.rpow_add hlogX_pos, ← Real.rpow_add hlogX_pos]; congr 1; ring
        _ ≤ X ^ (δ / 2) := hlog_pow
        _ ≤ X ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hdiv : 144 * (Real.log X) ^ 2 / X ^ (1 / 8 : ℝ) ≤ 1 / (8 * (Real.log X) ^ B) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    calc _ ≤ (12 * (2 * Real.log X)) * (3 * Real.log X * (X / (X ^ (1 / 8 : ℝ) / 2))) := hsum_le
      _ = (144 * (Real.log X) ^ 2 / X ^ (1 / 8 : ℝ)) * X := by ring
      _ ≤ (1 / (8 * (Real.log X) ^ B)) * X := mul_le_mul_of_nonneg_right hdiv hX_pos.le
      _ = X / (8 * (Real.log X) ^ B) := by ring
  -- Part B: imprimitive correction sums ≤ X / (4 * (log X)^B)
  have hB_imp : ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ)⁻¹ *
      (∑ d ∈ q.divisors.erase 1, ∑ χ ∈ prim d, chenImprimCorr z₀ y₀ N q d χ) ≤
      X / (4 * (Real.log X) ^ B) :=
    chenTriple_bv_imprimitive_le hX1 hlogX hδ hδ_le_eps hδ_le_32 hz₀_1 hz₀_r hy₀_1 hy₀_r
      (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)))
      hN_le hQ1 hQ_le hQ_sqN hlogQ_le hlog_pow
  -- Part C: primitive bilinear sum ≤ X / (2 * (log X)^B)
  have hC_prim : ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ)⁻¹ *
      ∑ d ∈ q.divisors.erase 1, ∑ χ ∈ prim d, ‖chenBilinearSum z₀ y₀ N M_star χ‖ ≤
      X / (2 * (Real.log X) ^ B) := by
    let f (d : ℕ) : ℝ := ∑ χ ∈ prim d, ‖chenBilinearSum z₀ y₀ N M_star χ‖
    have hf_nn : ∀ d, 0 ≤ f d := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hdiv := Chebyshev.sum_Icc_inv_totient_sum_divisors_erase_one_le hQ1 hf_nn
    set P₀ : ℕ := ⌊(Real.log (z₀ : ℝ)) ^ B_sw⌋₊
    have hlogz₀_2 : 2 ≤ Real.log (z₀ : ℝ) := by linarith
    have hP₀_ge1 : 1 ≤ P₀ := Nat.le_floor <| by
      have := (Real.rpow_le_rpow_of_exponent_le one_le_two (by dsimp [B_sw]; linarith : (1 : ℝ) ≤ B_sw)).trans
        (Real.rpow_le_rpow (by positivity) hlogz₀_2 hB_sw.le)
      rw [Real.rpow_one] at this; push_cast; linarith
    have hP₀_le : (P₀ : ℝ) ≤ (Real.log (z₀ : ℝ)) ^ B_sw := Nat.floor_le (by positivity)
    have hP₀_ge : (1 / (2 * (9 : ℝ) ^ B_sw)) * (Real.log X) ^ B_sw ≤ (P₀ : ℝ) := by
      have h1 : (Real.log (z₀ : ℝ)) ^ B_sw / 2 ≤ (P₀ : ℝ) := by
        have h2 : (2 : ℝ) ≤ (Real.log (z₀ : ℝ)) ^ B_sw := by
          have := (Real.rpow_le_rpow_of_exponent_le one_le_two (by dsimp [B_sw]; linarith : (1 : ℝ) ≤ B_sw)).trans
            (Real.rpow_le_rpow (by positivity) hlogz₀_2 hB_sw.le)
          simpa using this
        linarith [Nat.lt_floor_add_one ((Real.log (z₀ : ℝ)) ^ B_sw)]
      have h2 : ((1 / 9 : ℝ) * Real.log X) ^ B_sw ≤ (Real.log (z₀ : ℝ)) ^ B_sw :=
        Real.rpow_le_rpow (by positivity) hlogz₀_ge hB_sw.le
      rw [Real.mul_rpow (by positivity) hlogX_pos.le, one_div, Real.inv_rpow (by norm_num)] at h2
      nlinarith only [h1, h2, show (1 / (2 * (9 : ℝ) ^ B_sw)) * (Real.log X) ^ B_sw =
        (((9 : ℝ) ^ B_sw)⁻¹ * (Real.log X) ^ B_sw) / 2 by ring]
    have hQ_pref : 4 * (1 + Real.log (Q : ℝ)) ≤ 8 * Real.log X := by linarith
    have hsm : (8 * Real.log X) * ∑ d ∈ Finset.Icc 2 (min Q P₀), (d.totient : ℝ)⁻¹ * f d ≤
        X / (4 * (Real.log X) ^ B) := by
      have hper : ∀ d ∈ Finset.Icc 2 (min Q P₀), (d.totient : ℝ)⁻¹ * f d ≤
          2 * (P₀ : ℝ) * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
            Real.exp (-c₃ * Real.sqrt (Real.log (z₀ : ℝ))) := fun d hd ↦ by
        have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
        have hdP₀ : d ≤ P₀ := (Finset.mem_Icc.mp hd).2.trans (min_le_right _ _)
        have hdz₀ : (d : ℝ) ≤ (Real.log (z₀ : ℝ)) ^ B_sw := (Nat.cast_le.mpr hdP₀).trans hP₀_le
        have hchi : ∀ χ ∈ prim d, ‖chenBilinearSum z₀ y₀ N M_star χ‖ ≤
            2 * (P₀ : ℝ) * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
              Real.exp (-c₃ * Real.sqrt (Real.log (z₀ : ℝ))) := fun χ hχ ↦ by
          have : NeZero d := ⟨by omega⟩
          have hχ_ne : χ ≠ 1 := fun h1 ↦ by
            have hc1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mp h1
            rw [(DirichletCharacter.isPrimitive_def χ).mp (Finset.mem_filter.mp hχ).2] at hc1; omega
          exact (norm_chenBilinearSum_le_sw hz₀_2 hN_1 le_rfl hd2 hχ_ne hB_sw hC_sw hc₃ hSW hdz₀).trans
            (by gcongr)
        calc (d.totient : ℝ)⁻¹ * f d
            ≤ ((d.totient : ℝ)⁻¹ * ((prim d).card : ℝ)) * _ := by
              dsimp [f]; rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (by simpa using Finset.sum_le_sum hchi) (by positivity)
          _ ≤ 1 * _ := mul_le_mul_of_nonneg_right
              (Chebyshev.inv_totient_mul_card_primitive_le_one (by omega : 1 ≤ d)) (by positivity)
          _ = _ := one_mul _
      have hcard : ((Finset.Icc 2 (min Q P₀)).card : ℝ) ≤ (P₀ : ℝ) :=
        Nat.cast_le.mpr (by rw [Nat.card_Icc]; omega)
      have hsum : ∑ d ∈ Finset.Icc 2 (min Q P₀), (d.totient : ℝ)⁻¹ * f d ≤
          2 * (P₀ : ℝ) ^ 2 * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
            Real.exp (-c₃ * Real.sqrt (Real.log (z₀ : ℝ))) := by
        calc _ ≤ ((Finset.Icc 2 (min Q P₀)).card : ℝ) *
              (2 * (P₀ : ℝ) * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
                Real.exp (-c₃ * Real.sqrt (Real.log (z₀ : ℝ)))) :=
            (Finset.sum_le_sum hper).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
          _ ≤ (P₀ : ℝ) * _ := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = _ := by ring
      have hP₀X : (P₀ : ℝ) ≤ (Real.log X) ^ B_sw :=
        hP₀_le.trans (Real.rpow_le_rpow (by positivity) hlogz₀_le hB_sw.le)
      have hexp : Real.exp (-c₃ * Real.sqrt (Real.log (z₀ : ℝ))) ≤
          Real.exp (-(c₃ / 3) * Real.sqrt (Real.log X)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : Real.sqrt (Real.log X) / 3 ≤ Real.sqrt (Real.log (z₀ : ℝ)) := by
          rw [show (3 : ℝ) = Real.sqrt 9 by norm_num, ← Real.sqrt_div hlogX_pos.le]
          exact Real.sqrt_le_sqrt (by linarith)
        nlinarith only [hc₃, hsq]
      have hpow_comb : 128 * C_sw * ((Real.log X) ^ B_sw) ^ 2 * (Real.log X) ^ 2 *
          (Real.log X) ^ B * Real.exp (-(c₃ / 3) * Real.sqrt (Real.log X)) ≤ 1 := by
        have hrp : ((Real.log X) ^ B_sw) ^ 2 * (Real.log X) ^ 2 * (Real.log X) ^ B ≤
            (Real.log X) ^ (3 * B_sw + 4) := by
          rw [← Real.rpow_natCast ((Real.log X) ^ B_sw) 2, ← Real.rpow_mul hlogX_pos.le,
            ← Real.rpow_natCast (Real.log X) 2, ← Real.rpow_add hlogX_pos, ← Real.rpow_add hlogX_pos]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [B_sw]; linarith)
        calc 128 * C_sw * ((Real.log X) ^ B_sw) ^ 2 * (Real.log X) ^ 2 *
              (Real.log X) ^ B * Real.exp (-(c₃ / 3) * Real.sqrt (Real.log X))
            = 128 * C_sw * (((Real.log X) ^ B_sw) ^ 2 * (Real.log X) ^ 2 * (Real.log X) ^ B) *
              Real.exp (-(c₃ / 3) * Real.sqrt (Real.log X)) := by ring
          _ ≤ 128 * C_sw * (Real.log X) ^ (3 * B_sw + 4) *
              Real.exp (-(c₃ / 3) * Real.sqrt (Real.log X)) := by gcongr
          _ ≤ 1 := hsw_decay
      have hlogN1 : Real.log (N : ℝ) + 1 ≤ 2 * Real.log X := by linarith
      have hstep : (8 * Real.log X) * (2 * (P₀ : ℝ) ^ 2 * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
          Real.exp (-c₃ * Real.sqrt (Real.log (z₀ : ℝ)))) ≤
          32 * C_sw * ((Real.log X) ^ B_sw) ^ 2 * (Real.log X) ^ 2 *
            Real.exp (-(c₃ / 3) * Real.sqrt (Real.log X)) * X := by
        have hP2 : (P₀ : ℝ) ^ 2 ≤ ((Real.log X) ^ B_sw) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg P₀) hP₀X 2
        calc _ ≤ (8 * Real.log X) * (2 * ((Real.log X) ^ B_sw) ^ 2 * C_sw * X * (2 * Real.log X) *
              Real.exp (-(c₃ / 3) * Real.sqrt (Real.log X))) := by gcongr; linarith
          _ = 32 * C_sw * ((Real.log X) ^ B_sw) ^ 2 * (Real.log X) ^ 2 *
              Real.exp (-(c₃ / 3) * Real.sqrt (Real.log X)) * X := by ring
      have hdiv : 32 * C_sw * ((Real.log X) ^ B_sw) ^ 2 * (Real.log X) ^ 2 *
          Real.exp (-(c₃ / 3) * Real.sqrt (Real.log X)) ≤ 1 / (4 * (Real.log X) ^ B) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      calc _ ≤ (8 * Real.log X) * (2 * (P₀ : ℝ) ^ 2 * C_sw * (N : ℝ) * (Real.log (N : ℝ) + 1) *
            Real.exp (-c₃ * Real.sqrt (Real.log (z₀ : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 32 * C_sw * ((Real.log X) ^ B_sw) ^ 2 * (Real.log X) ^ 2 *
            Real.exp (-(c₃ / 3) * Real.sqrt (Real.log X)) * X := hstep
        _ ≤ (1 / (4 * (Real.log X) ^ B)) * X := mul_le_mul_of_nonneg_right hdiv hX_pos.le
        _ = X / (4 * (Real.log X) ^ B) := by ring
    have hlg := chenTriple_bv_large_conductors hX_ge hlogX hB rfl hδ hδ_le_eps hδ_le_32 hz₀_1 hz₀_r
      hMstar_ge rfl hN_le hN_16 hQ_le hQ_le_N hP₀_ge1 hP₀_ge hlog_pow hlog_const
    have hsplit : ∑ d ∈ Finset.Icc 2 Q, (d.totient : ℝ)⁻¹ * f d ≤
        (∑ d ∈ Finset.Icc 2 (min Q P₀), (d.totient : ℝ)⁻¹ * f d) +
        ∑ d ∈ Finset.Ioc P₀ Q, (d.totient : ℝ)⁻¹ * f d := by
      have hsub : Finset.Icc 2 Q ⊆ Finset.Icc 2 (min Q P₀) ∪ Finset.Ioc P₀ Q := fun d hd ↦ by
        rcases Finset.mem_Icc.mp hd with ⟨hd1, hd2⟩
        rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        by_cases hle : d ≤ P₀
        · exact Or.inl ⟨hd1, le_min hd2 hle⟩
        · exact Or.inr ⟨not_le.mp hle, hd2⟩
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun d h1 h2 ↦ by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦ mul_nonneg (by positivity) (hf_nn d)
    have h1 : (4 * (1 + Real.log (Q : ℝ))) * ∑ d ∈ Finset.Icc 2 Q, (d.totient : ℝ)⁻¹ * f d ≤
        (8 * Real.log X) * ((∑ d ∈ Finset.Icc 2 (min Q P₀), (d.totient : ℝ)⁻¹ * f d) +
          ∑ d ∈ Finset.Ioc P₀ Q, (d.totient : ℝ)⁻¹ * f d) :=
      mul_le_mul hQ_pref hsplit (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (hf_nn _))
        (by positivity)
    rw [mul_add] at h1
    dsimp only [f, prim] at hdiv h1 hsm
    linarith [hdiv, h1, hsm, hlg,
      show X / (4 * (Real.log X) ^ B) + X / (4 * (Real.log X) ^ B) =
        X / (2 * (Real.log X) ^ B) by ring]
  have hcomb : X / (8 * (Real.log X) ^ B) + X / (2 * (Real.log X) ^ B) +
      X / (4 * (Real.log X) ^ B) ≤ X / (Real.log X) ^ B := by
    have hnn : 0 ≤ X / (Real.log X) ^ B := by positivity
    linarith [show X / (8 * (Real.log X) ^ B) + X / (2 * (Real.log X) ^ B) +
      X / (4 * (Real.log X) ^ B) = (7 / 8 : ℝ) * (X / (Real.log X) ^ B) by ring]
  linarith [hcond, hA, hB_imp, hC_prim, hcomb]

/-! ### 4. Elementary Zero-MeasureTheory Upper Bound on `(chenTripleSet z₀ y₀ N).card` -/

private lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {s : Finset ι} {t : ι → Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s.biUnion t, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h_union : ∑ x ∈ t a ∪ s.biUnion t, f x + ∑ x ∈ t a ∩ s.biUnion t, f x =
        ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := Finset.sum_union_inter
    have h_inter_nn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x :=
      Finset.sum_nonneg fun x hx ↦ hf x (Finset.mem_biUnion.mpr
        ⟨a, Finset.mem_insert_self a s, (Finset.mem_inter.mp hx).1⟩)
    have h_ih : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x :=
      ih fun x hx ↦ hf x (by
        rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_insert_of_mem hi, hxi⟩)
    linarith

/-- Degree-2/1 Padé upper bound on `log(1 + u)` for `u ≥ 0`:
`log(1 + u) ≤ u * (6 + u) / (6 + 4 * u)`. -/
private lemma log_one_add_le_pade {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u * (6 + u) / (6 + 4 * u) := by
  let g : ℝ → ℝ := fun t ↦ t * (6 + t) / (6 + 4 * t) - Real.log (1 + t)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ ?_
      · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ by
          have : 0 ≤ t := Set.mem_Ici.mp ht; linarith
      · exact ContinuousOn.log (by fun_prop) fun t ht ↦ by
          have : 0 ≤ t := Set.mem_Ici.mp ht; linarith
    · refine DifferentiableOn.sub ?_ ?_
      · exact DifferentiableOn.div (by fun_prop) (by fun_prop) fun t ht ↦ by
          have : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht); linarith
      · exact DifferentiableOn.log (by fun_prop) fun t ht ↦ by
          have : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht); linarith
    · intro t ht
      have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
      have ha : HasDerivAt (fun s : ℝ ↦ s * (6 + s)) (6 + 2 * t) t :=
        ((hasDerivAt_id' t).mul ((hasDerivAt_const t (6 : ℝ)).add (hasDerivAt_id' t))).congr_deriv
          (by simp only [Pi.add_apply]; ring)
      have hb : HasDerivAt (fun s : ℝ ↦ 6 + 4 * s) 4 t :=
        ((hasDerivAt_const t (6 : ℝ)).add ((hasDerivAt_id' t).const_mul 4)).congr_deriv (by ring)
      have h1 : HasDerivAt (fun s : ℝ ↦ s * (6 + s) / (6 + 4 * s))
          (((6 + 2 * t) * (6 + 4 * t) - t * (6 + t) * 4) / (6 + 4 * t) ^ 2) t :=
        ha.div hb (by linarith)
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t :=
          ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).congr_deriv (by ring)
        exact (hlin.log (by linarith)).congr_deriv (by ring)
      have hg : HasDerivAt g
          (((6 + 2 * t) * (6 + 4 * t) - t * (6 + t) * 4) / (6 + 4 * t) ^ 2 - 1 / (1 + t)) t :=
        h1.sub h2
      rw [hg.deriv]
      have h64 : 6 + 4 * t ≠ 0 := by linarith
      have h1t : 1 + t ≠ 0 := by linarith
      have hrew : ((6 + 2 * t) * (6 + 4 * t) - t * (6 + t) * 4) / (6 + 4 * t) ^ 2 -
          1 / (1 + t) = 4 * t ^ 3 / ((1 + t) * (6 + 4 * t) ^ 2) := by
        field_simp [h64, h1t]; ring
      rw [hrew]; positivity
  have h0 : g 0 ≤ g u := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  dsimp only [g] at h0; simp at h0; linarith

/-- Integer certificate for the 100-step Riemann upper sum of `∫_{1/8}^{1/3} log(2-3α)/(α(1-α)) dα`:
the `k`-th step (`0 ≤ k < 100`) has Padé upper bound `3*(100-k)*(1060-k) / (4*(340-k)*(60+k)*(420-k))`. -/
private def chenI3Cert (k : ℕ) : ℕ :=
  (3 * (100 - k) * (1060 - k) * 10 ^ 6) / (4 * (340 - k) * (60 + k) * (420 - k)) + 1

private lemma chenI3Cert_valid :
    ∀ k ∈ Finset.range 100,
      3 * (100 - k) * (1060 - k) * 10 ^ 6 ≤
        chenI3Cert k * (4 * (340 - k) * (60 + k) * (420 - k)) := by
  decide

private lemma chenI3Cert_sum_le :
    (∑ k ∈ Finset.range 100, chenI3Cert k) ≤ 368400 := by
  decide

/-- The 100-step Padé-Riemann upper sum on `[1/8, 1/3]` is at most `3684 / 10000`. -/
private lemma chen_I3_riemann_upper :
    (∑ k ∈ Finset.range 100,
      let a := (1 / 8 : ℝ) + (k : ℝ) * (1 / 480 : ℝ)
      (1 / 480 : ℝ) * (Real.log (2 - 3 * a) / (a * (1 - a)))) ≤ 3684 / 10000 := by
  have hterm : ∀ k ∈ Finset.range 100,
      let a := (1 / 8 : ℝ) + (k : ℝ) * (1 / 480 : ℝ)
      (1 / 480 : ℝ) * (Real.log (2 - 3 * a) / (a * (1 - a))) ≤
        (chenI3Cert k : ℝ) / (10 ^ 6 : ℝ) := fun k hk ↦ by
    have hk100 : k < 100 := Finset.mem_range.mp hk
    have hkR : (k : ℝ) ≤ 100 := by exact_mod_cast hk100.le
    dsimp only
    set a : ℝ := (1 / 8 : ℝ) + (k : ℝ) * (1 / 480 : ℝ)
    set u : ℝ := 1 - 3 * a
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have h1a_pos : 0 < 1 - a := by dsimp [a]; linarith
    have hu_nn : 0 ≤ u := by dsimp [u, a]; linarith
    have hlog_le : Real.log (2 - 3 * a) ≤ u * (6 + u) / (6 + 4 * u) := by
      have h23 : 2 - 3 * a = 1 + u := by dsimp [u]; ring
      rw [h23]; exact log_one_add_le_pade hu_nn
    have hnum_eq : (1 / 480 : ℝ) * ((u * (6 + u) / (6 + 4 * u)) / (a * (1 - a))) =
        (3 * ((100 - k : ℕ) : ℝ) * ((1060 - k : ℕ) : ℝ)) /
          (4 * ((340 - k : ℕ) : ℝ) * ((60 + k : ℕ) : ℝ) * ((420 - k : ℕ) : ℝ)) := by
      have hlhs : (1 / 480 : ℝ) * ((u * (6 + u) / (6 + 4 * u)) / (a * (1 - a))) =
          (u * (6 + u)) / (480 * (6 + 4 * u) * a * (1 - a)) := by
        field_simp [show 6 + 4 * u ≠ 0 by linarith, ha_pos.ne', h1a_pos.ne']
      rw [hlhs, Nat.cast_sub (by omega : k ≤ 100), Nat.cast_sub (by omega : k ≤ 1060),
        Nat.cast_sub (by omega : k ≤ 340), Nat.cast_add, Nat.cast_sub (by omega : k ≤ 420)]
      push_cast
      have h64 : 0 < 6 + 4 * u := by linarith
      have hden1 : 480 * (6 + 4 * u) * a * (1 - a) ≠ 0 := by positivity
      have hden2 : 4 * ((340 : ℝ) - k) * ((60 : ℝ) + k) * ((420 : ℝ) - k) ≠ 0 := by
        have : (0 : ℝ) < 340 - k := by linarith
        have : (0 : ℝ) < 60 + k := by linarith
        have : (0 : ℝ) < 420 - k := by linarith
        positivity
      rw [div_eq_div_iff hden1 hden2]
      dsimp only [u, a]; ring
    have hcert : (3 * ((100 - k : ℕ) : ℝ) * ((1060 - k : ℕ) : ℝ)) /
        (4 * ((340 - k : ℕ) : ℝ) * ((60 + k : ℕ) : ℝ) * ((420 - k : ℕ) : ℝ)) ≤
        (chenI3Cert k : ℝ) / (10 ^ 6 : ℝ) := by
      have hden_pos : 0 < 4 * ((340 - k : ℕ) : ℝ) * ((60 + k : ℕ) : ℝ) * ((420 - k : ℕ) : ℝ) := by
        have : 0 < 340 - k := by omega
        have : 0 < 60 + k := by omega
        have : 0 < 420 - k := by omega
        positivity
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      exact_mod_cast chenI3Cert_valid k hk
    calc (1 / 480 : ℝ) * (Real.log (2 - 3 * a) / (a * (1 - a)))
        ≤ (1 / 480 : ℝ) * ((u * (6 + u) / (6 + 4 * u)) / (a * (1 - a))) := by gcongr
      _ = _ := hnum_eq
      _ ≤ (chenI3Cert k : ℝ) / (10 ^ 6 : ℝ) := hcert
  calc _ ≤ ∑ k ∈ Finset.range 100, (chenI3Cert k : ℝ) / (10 ^ 6 : ℝ) := Finset.sum_le_sum hterm
    _ = ((∑ k ∈ Finset.range 100, chenI3Cert k : ℕ) : ℝ) / (10 ^ 6 : ℝ) := by
        rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ (368400 : ℝ) / (10 ^ 6 : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr chenI3Cert_sum_le) (by positivity)
    _ = 3684 / 10000 := by norm_num

/-- Mertens upper bound on the reciprocal-prime sum `∑_{A < p ≤ B} 1 / (p - 1)` directly from
`LinearSieve.exists_oddDensity_mertens`. Exported for reuse in `ChenCyclotomicP2`. -/
theorem exists_sum_Ioc_inv_pred_prime_mertens :
    ∃ C > 0, ∀ A B : ℕ, 3 ≤ A → A ≤ B →
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ≤
        Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) + C / Real.log (A : ℝ) := by
  obtain ⟨C_M, hCM, hMert⟩ := exists_oddDensity_mertens
  have hc := cOdd_pos
  set A₀ : ℝ := Real.exp (max 4 (2 * C_M / cOdd))
  set C₀ : ℝ := max (4 * C_M / cOdd) (2 * Real.log A₀ * (A₀ + 1))
  refine ⟨C₀, by positivity, fun A B hA hAB ↦ ?_⟩
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have hlogAB : Real.log (A : ℝ) ≤ Real.log (B : ℝ) :=
    Real.log_le_log (by positivity) (Nat.cast_le.mpr hAB)
  have hlog_rat_nn : 0 ≤ Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) :=
    Real.log_nonneg ((one_le_div hlogA_pos).mpr hlogAB)
  have hprod_le : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ≤
      Real.log (oddDensity A / oddDensity B) := by
    have hlog_step : ∀ p ∈ (Finset.Ioc A B).filter Nat.Prime,
        (1 : ℝ) / ((p : ℝ) - 1) ≤ -Real.log (1 - 1 / ((p : ℝ) - 1)) := fun p hp ↦ by
      have hp3 : (3 : ℝ) ≤ p := by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; exact_mod_cast (by omega : 3 ≤ p)
      have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) := by
        rw [sub_pos, div_lt_one (by linarith)]; linarith
      have h := Real.log_le_sub_one_of_pos hpos
      linarith
    have hratio : oddDensity A / oddDensity B =
        (∏ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1)))⁻¹ := by
      have hsub : (oddProd A).primeFactors ⊆ (oddProd B).primeFactors := fun p hp ↦ by
        rcases mem_primeFactors_oddProd.mp hp with ⟨hpP, hp3, hpA⟩
        exact mem_primeFactors_oddProd.mpr ⟨hpP, hp3, hpA.trans hAB⟩
      have hsdiff : (oddProd B).primeFactors \ (oddProd A).primeFactors =
          (Finset.Ioc A B).filter Nat.Prime := by
        ext p; simp only [Finset.mem_sdiff, mem_primeFactors_oddProd, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨hpP, hp3, hpB⟩, hnot⟩
          exact ⟨⟨by by_contra hle; exact hnot ⟨hpP, hp3, by omega⟩, hpB⟩, hpP⟩
        · rintro ⟨⟨hpA, hpB⟩, hpP⟩
          exact ⟨⟨hpP, by omega, hpB⟩, fun ⟨_, _, hle⟩ ↦ by omega⟩
      have hVB : oddDensity B = oddDensity A *
          ∏ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1)) := by
        unfold oddDensity siftDensity
        unfold oddProd at hsdiff hsub
        rw [← hsdiff, mul_comm, Finset.prod_sdiff hsub]
      have hVA_ne : oddDensity A ≠ 0 := (oddDensity_pos A).ne'
      rw [hVB, div_mul_eq_div_div, div_self hVA_ne, one_div]
    calc ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)
        ≤ ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (-Real.log (1 - 1 / ((p : ℝ) - 1))) :=
          Finset.sum_le_sum hlog_step
      _ = -Real.log (∏ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1))) := by
          rw [Finset.sum_neg_distrib, Real.log_prod]
          intro p hp
          have hp3 : (3 : ℝ) ≤ p := by
            have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
            exact_mod_cast (by omega : 3 ≤ p)
          have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
          exact hpos.ne'
      _ = Real.log (oddDensity A / oddDensity B) := by rw [hratio, Real.log_inv]
  by_cases hbig : A₀ ≤ (A : ℝ)
  · have hlogA_big : max 4 (2 * C_M / cOdd) ≤ Real.log (A : ℝ) := by
      simpa [A₀, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hbig
    have hlogB_big : max 4 (2 * C_M / cOdd) ≤ Real.log (B : ℝ) := hlogA_big.trans hlogAB
    have hMA : oddDensity A - cOdd / Real.log (A : ℝ) ≤ C_M / (Real.log (A : ℝ)) ^ 2 := by
      have h := (abs_le.mp (hMert (A : ℝ) (by exact_mod_cast hA))).2
      rwa [Nat.floor_natCast] at h
    have hMB : -(C_M / (Real.log (B : ℝ)) ^ 2) ≤ oddDensity B - cOdd / Real.log (B : ℝ) := by
      have h := (abs_le.mp (hMert (B : ℝ) (by exact_mod_cast (hA.trans hAB)))).1
      rwa [Nat.floor_natCast] at h
    have hA_ub : oddDensity A ≤ (cOdd / Real.log (A : ℝ)) * (1 + C_M / (cOdd * Real.log (A : ℝ))) := by
      have hrew : cOdd / Real.log (A : ℝ) * (1 + C_M / (cOdd * Real.log (A : ℝ))) =
          cOdd / Real.log (A : ℝ) + C_M / (Real.log (A : ℝ)) ^ 2 := by
        field_simp [hc.ne', hlogA_pos.ne']
      linarith
    have hB_lb : (cOdd / Real.log (B : ℝ)) * (1 - C_M / (cOdd * Real.log (B : ℝ))) ≤ oddDensity B := by
      have hrew : cOdd / Real.log (B : ℝ) * (1 - C_M / (cOdd * Real.log (B : ℝ))) =
          cOdd / Real.log (B : ℝ) - C_M / (Real.log (B : ℝ)) ^ 2 := by
        field_simp [hc.ne', hlogB_pos.ne']
      linarith
    have hCB_half : C_M / (cOdd * Real.log (B : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 2 * C_M / cOdd ≤ Real.log (B : ℝ) := (le_max_right _ _).trans hlogB_big
      have h2 := (div_le_iff₀ hc).mp h1
      linarith
    have hCA_half : C_M / (cOdd * Real.log (A : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 2 * C_M / cOdd ≤ Real.log (A : ℝ) := (le_max_right _ _).trans hlogA_big
      have h2 := (div_le_iff₀ hc).mp h1
      linarith
    have h1subB_pos : 0 < 1 - C_M / (cOdd * Real.log (B : ℝ)) := by linarith
    have hrat_le : oddDensity A / oddDensity B ≤
        (Real.log (B : ℝ) / Real.log (A : ℝ)) *
          ((1 + C_M / (cOdd * Real.log (A : ℝ))) / (1 - C_M / (cOdd * Real.log (B : ℝ)))) := by
      have h1 := div_le_div₀ (by positivity) hA_ub (mul_pos (div_pos hc hlogB_pos) h1subB_pos) hB_lb
      have h2 : (cOdd / Real.log (A : ℝ)) * (1 + C_M / (cOdd * Real.log (A : ℝ))) /
          ((cOdd / Real.log (B : ℝ)) * (1 - C_M / (cOdd * Real.log (B : ℝ)))) =
          (Real.log (B : ℝ) / Real.log (A : ℝ)) *
            ((1 + C_M / (cOdd * Real.log (A : ℝ))) / (1 - C_M / (cOdd * Real.log (B : ℝ)))) := by
        field_simp [hc.ne', hlogA_pos.ne', hlogB_pos.ne', h1subB_pos.ne']
      linarith
    have hlog_err : Real.log ((1 + C_M / (cOdd * Real.log (A : ℝ))) /
        (1 - C_M / (cOdd * Real.log (B : ℝ)))) ≤ 4 * C_M / (cOdd * Real.log (A : ℝ)) := by
      have hpos : 0 < (1 + C_M / (cOdd * Real.log (A : ℝ))) / (1 - C_M / (cOdd * Real.log (B : ℝ))) :=
        div_pos (by positivity) h1subB_pos
      have h1 := Real.log_le_sub_one_of_pos hpos
      have h2 : (1 + C_M / (cOdd * Real.log (A : ℝ))) / (1 - C_M / (cOdd * Real.log (B : ℝ))) - 1 ≤
          4 * C_M / (cOdd * Real.log (A : ℝ)) := by
        have hrew : (1 + C_M / (cOdd * Real.log (A : ℝ))) / (1 - C_M / (cOdd * Real.log (B : ℝ))) - 1 =
            (C_M / (cOdd * Real.log (A : ℝ)) + C_M / (cOdd * Real.log (B : ℝ))) /
              (1 - C_M / (cOdd * Real.log (B : ℝ))) := by
          rw [div_sub_one h1subB_pos.ne']; ring
        rw [hrew, div_le_iff₀ h1subB_pos]
        have hBA : C_M / (cOdd * Real.log (B : ℝ)) ≤ C_M / (cOdd * Real.log (A : ℝ)) :=
          div_le_div_of_nonneg_left hCM.le (by positivity) (mul_le_mul_of_nonneg_left hlogAB hc.le)
        have h3 : (1 / 2 : ℝ) * (4 * C_M / (cOdd * Real.log (A : ℝ))) ≤
            (4 * C_M / (cOdd * Real.log (A : ℝ))) * (1 - C_M / (cOdd * Real.log (B : ℝ))) := by
          rw [mul_comm (1 / 2 : ℝ)]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith [show (1 / 2 : ℝ) * (4 * C_M / (cOdd * Real.log (A : ℝ))) =
          2 * (C_M / (cOdd * Real.log (A : ℝ))) by ring]
      linarith
    have hlog_mono := Real.log_le_log (div_pos (oddDensity_pos A) (oddDensity_pos B)) hrat_le
    rw [Real.log_mul (div_pos hlogB_pos hlogA_pos).ne' (div_pos (by positivity) h1subB_pos).ne'] at hlog_mono
    have hC0 : 4 * C_M / cOdd ≤ C₀ := le_max_left _ _
    have h4 : 4 * C_M / (cOdd * Real.log (A : ℝ)) ≤ C₀ / Real.log (A : ℝ) := by
      rw [show 4 * C_M / (cOdd * Real.log (A : ℝ)) = (4 * C_M / cOdd) / Real.log (A : ℝ) by ring]
      exact div_le_div_of_nonneg_right hC0 hlogA_pos.le
    linarith
  · push Not at hbig
    have hA_le_A₀ : (A : ℝ) ≤ A₀ := hbig.le
    have hlogA_le : Real.log (A : ℝ) ≤ Real.log A₀ := Real.log_le_log (by positivity) hA_le_A₀
    by_cases hB_big : A₀ ≤ (B : ℝ)
    · set A₁ : ℕ := ⌈A₀⌉₊
      have hA₁_ge : A₀ ≤ (A₁ : ℝ) := Nat.le_ceil A₀
      have hA₁_ge3 : 3 ≤ A₁ := by
        have h4 : Real.exp 4 ≤ A₀ := Real.exp_le_exp.mpr (le_max_left _ _)
        have h3 : (3 : ℝ) ≤ Real.exp 4 := by
          have := Real.exp_one_gt_two
          have h24 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) this.le 4
          rw [← Real.exp_nat_mul] at h24; norm_num at h24; linarith
        exact_mod_cast (h3.trans (h4.trans hA₁_ge))
      have hA_le_A₁ : A ≤ A₁ := by exact_mod_cast (hA_le_A₀.trans hA₁_ge)
      have hA₁_le_B : A₁ ≤ B := Nat.ceil_le.mpr hB_big
      have hsplit : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) =
          (∑ p ∈ (Finset.Ioc A A₁).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)) +
          (∑ p ∈ (Finset.Ioc A₁ B).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)) := by
        have hu : Finset.Ioc A B = Finset.Ioc A A₁ ∪ Finset.Ioc A₁ B :=
          (Finset.Ioc_union_Ioc_eq_Ioc hA_le_A₁ hA₁_le_B).symm
        rw [hu, Finset.filter_union, Finset.sum_union
          (Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl))]
      have hpart1 : ∑ p ∈ (Finset.Ioc A A₁).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ≤ (A₁ : ℝ) := by
        calc _ ≤ ∑ _p ∈ (Finset.Ioc A A₁).filter Nat.Prime, (1 : ℝ) := Finset.sum_le_sum fun p hp ↦ by
              have : (3 : ℝ) ≤ p := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; exact_mod_cast (by omega : 3 ≤ p)
              rw [div_le_one (by linarith)]; linarith
          _ = (((Finset.Ioc A A₁).filter Nat.Prime).card : ℝ) := by simp
          _ ≤ (A₁ : ℝ) := Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega))
      have hlogA₁_big : max 4 (2 * C_M / cOdd) ≤ Real.log (A₁ : ℝ) := by
        simpa [A₀, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hA₁_ge
      have hlogA₁_pos : 0 < Real.log (A₁ : ℝ) := by linarith [le_max_left 4 (2 * C_M / cOdd)]
      have hlogA₁_le_B : Real.log (A₁ : ℝ) ≤ Real.log (B : ℝ) :=
        Real.log_le_log (by positivity) (Nat.cast_le.mpr hA₁_le_B)
      have hpart2_prod : ∑ p ∈ (Finset.Ioc A₁ B).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ≤
          Real.log (oddDensity A₁ / oddDensity B) := by
        have hsub : (oddProd A₁).primeFactors ⊆ (oddProd B).primeFactors := fun p hp ↦ by
          rcases mem_primeFactors_oddProd.mp hp with ⟨hpP, hp3, hpA⟩
          exact mem_primeFactors_oddProd.mpr ⟨hpP, hp3, hpA.trans hA₁_le_B⟩
        have hsdiff : (oddProd B).primeFactors \ (oddProd A₁).primeFactors =
            (Finset.Ioc A₁ B).filter Nat.Prime := by
          ext p; simp only [Finset.mem_sdiff, mem_primeFactors_oddProd, Finset.mem_filter, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨hpP, hp3, hpB⟩, hnot⟩
            exact ⟨⟨by by_contra hle; exact hnot ⟨hpP, hp3, by omega⟩, hpB⟩, hpP⟩
          · rintro ⟨⟨hpA, hpB⟩, hpP⟩
            exact ⟨⟨hpP, by omega, hpB⟩, fun ⟨_, _, hle⟩ ↦ by omega⟩
        have hVB : oddDensity B = oddDensity A₁ *
            ∏ p ∈ (Finset.Ioc A₁ B).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1)) := by
          unfold oddDensity siftDensity
          unfold oddProd at hsdiff hsub
          rw [← hsdiff, mul_comm, Finset.prod_sdiff hsub]
        have hrat : oddDensity A₁ / oddDensity B =
            (∏ p ∈ (Finset.Ioc A₁ B).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1)))⁻¹ := by
          rw [hVB, div_mul_eq_div_div, div_self (oddDensity_pos A₁).ne', one_div]
        calc _ ≤ ∑ p ∈ (Finset.Ioc A₁ B).filter Nat.Prime, (-Real.log (1 - 1 / ((p : ℝ) - 1))) :=
              Finset.sum_le_sum fun p hp ↦ by
                have hp3 : (3 : ℝ) ≤ p := by
                  have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
                  exact_mod_cast (by omega : 3 ≤ p)
                have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
                linarith [Real.log_le_sub_one_of_pos hpos]
          _ = -Real.log (∏ p ∈ (Finset.Ioc A₁ B).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1))) := by
              rw [Finset.sum_neg_distrib, Real.log_prod]
              intro p hp
              have hp3 : (3 : ℝ) ≤ p := by
                have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
                exact_mod_cast (by omega : 3 ≤ p)
              have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
              exact hpos.ne'
          _ = Real.log (oddDensity A₁ / oddDensity B) := by rw [hrat, Real.log_inv]
      have hMA₁ : oddDensity A₁ - cOdd / Real.log (A₁ : ℝ) ≤ C_M / (Real.log (A₁ : ℝ)) ^ 2 := by
        have h := (abs_le.mp (hMert (A₁ : ℝ) (by exact_mod_cast hA₁_ge3))).2
        rwa [Nat.floor_natCast] at h
      have hMB : -(C_M / (Real.log (B : ℝ)) ^ 2) ≤ oddDensity B - cOdd / Real.log (B : ℝ) := by
        have h := (abs_le.mp (hMert (B : ℝ) (by exact_mod_cast (hA₁_ge3.trans hA₁_le_B)))).1
        rwa [Nat.floor_natCast] at h
      have hCB_half : C_M / (cOdd * Real.log (B : ℝ)) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have := (div_le_iff₀ hc).mp ((le_max_right _ _).trans (hlogA₁_big.trans hlogA₁_le_B)); linarith
      have hCA₁_half : C_M / (cOdd * Real.log (A₁ : ℝ)) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hlogA₁_big); linarith
      have hpart2 : Real.log (oddDensity A₁ / oddDensity B) ≤
          Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) + 2 := by
        have hA₁_ub : oddDensity A₁ ≤ (cOdd / Real.log (A₁ : ℝ)) * (3 / 2) := by
          have h1 : C_M / (Real.log (A₁ : ℝ)) ^ 2 ≤ (1 / 2) * (cOdd / Real.log (A₁ : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hCA₁_half (div_nonneg hc.le hlogA₁_pos.le)
            linarith [show cOdd / Real.log (A₁ : ℝ) * (C_M / (cOdd * Real.log (A₁ : ℝ))) =
              C_M / (Real.log (A₁ : ℝ)) ^ 2 by field_simp [hc.ne', hlogA₁_pos.ne']]
          linarith
        have hB_lb : (cOdd / Real.log (B : ℝ)) * (1 / 2) ≤ oddDensity B := by
          have h1 : C_M / (Real.log (B : ℝ)) ^ 2 ≤ (1 / 2) * (cOdd / Real.log (B : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hCB_half (div_nonneg hc.le hlogB_pos.le)
            linarith [show cOdd / Real.log (B : ℝ) * (C_M / (cOdd * Real.log (B : ℝ))) =
              C_M / (Real.log (B : ℝ)) ^ 2 by field_simp [hc.ne', hlogB_pos.ne']]
          linarith
        have hrat_le : oddDensity A₁ / oddDensity B ≤ 3 * (Real.log (B : ℝ) / Real.log (A₁ : ℝ)) := by
          have h1 := div_le_div₀ (by positivity) hA₁_ub (by positivity) hB_lb
          linarith [show (cOdd / Real.log (A₁ : ℝ)) * (3 / 2) / ((cOdd / Real.log (B : ℝ)) * (1 / 2)) =
            3 * (Real.log (B : ℝ) / Real.log (A₁ : ℝ)) by field_simp [hc.ne', hlogA₁_pos.ne', hlogB_pos.ne']]
        have hlog1 := Real.log_le_log (div_pos (oddDensity_pos A₁) (oddDensity_pos B)) hrat_le
        rw [Real.log_mul (by norm_num) (div_pos hlogB_pos hlogA₁_pos).ne'] at hlog1
        have hlog3 : Real.log 3 ≤ 2 := by
          have : (3 : ℝ) ≤ Real.exp 2 := by
            have := Real.exp_one_gt_two
            have h22 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) this.le 2
            rw [← Real.exp_nat_mul] at h22; norm_num at h22; linarith
          simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
        have hmono_log : Real.log (Real.log (B : ℝ) / Real.log (A₁ : ℝ)) ≤
            Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) :=
          Real.log_le_log (div_pos hlogB_pos hlogA₁_pos)
            (div_le_div_of_nonneg_left hlogB_pos.le hlogA_pos
              (Real.log_le_log (by positivity) (Nat.cast_le.mpr hA_le_A₁)))
        linarith
      have hA₁_lt : (A₁ : ℝ) < A₀ + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
      have hA₀_ge4 : 4 ≤ Real.log A₀ := by simp [A₀]
      have hrem : (A₁ : ℝ) + 2 ≤ C₀ / Real.log (A : ℝ) := by
        rw [le_div_iff₀ hlogA_pos]
        have h1 : ((A₁ : ℝ) + 2) * Real.log (A : ℝ) ≤ (2 * (A₀ + 1)) * Real.log A₀ := by
          have hA₀_1 : 1 ≤ A₀ := (Real.one_le_exp (by linarith [le_max_left 4 (2 * C_M / cOdd)]))
          exact mul_le_mul (by linarith) hlogA_le hlogA_pos.le (by positivity)
        have hC0 : 2 * Real.log A₀ * (A₀ + 1) ≤ C₀ := le_max_right _ _
        linarith
      linarith [hsplit, hpart1, hpart2_prod, hpart2, hrem]
    · push Not at hB_big
      have hsum_le : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ≤ A₀ := by
        calc _ ≤ ∑ _p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) := Finset.sum_le_sum fun p hp ↦ by
              have : (3 : ℝ) ≤ p := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; exact_mod_cast (by omega : 3 ≤ p)
              rw [div_le_one (by linarith)]; linarith
          _ = (((Finset.Ioc A B).filter Nat.Prime).card : ℝ) := by simp
          _ ≤ (B : ℝ) := Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega))
          _ ≤ A₀ := hB_big.le
      have hC0 : A₀ ≤ C₀ / Real.log (A : ℝ) := by
        rw [le_div_iff₀ hlogA_pos]
        have hC0' : 2 * Real.log A₀ * (A₀ + 1) ≤ C₀ := le_max_right _ _
        have hlogA₀_pos : 0 < Real.log A₀ := by simp [A₀]
        nlinarith [Real.exp_pos (max 4 (2 * C_M / cOdd))]
      linarith

/-- Prime Number Theorem upper bound `π(y) ≤ (1 + ε) * y / log y` eventually as `y → ∞`. -/
lemma primeCounting_eventually_le_mul_div_log {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in Filter.atTop,
      (((Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime).card : ℝ) ≤ (1 + ε) * y / Real.log y := by
  obtain ⟨c₃, hc₃, hSW_all⟩ := Nat.exists_abs_primeCountingMod_sub_logIntegral_le
  obtain ⟨C_sw, hC_sw, hSW⟩ := hSW_all 1 zero_lt_one
  have hli := TauCeti.Real.tendsto_logIntegral_mul_log_div_atTop
  filter_upwards [eventually_ge_atTop (Real.exp 2),
    hli.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + ε / 2)),
    rpow_log_mul_exp_neg_sqrt_eventually_le (c := c₃) (A := 1) (C := (2 / ε) * C_sw) hc₃] with y hy hli_y hsw_y
  have hlog2 : 2 ≤ Real.log y := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hy
  have hy2 : 2 ≤ y := by
    have : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2)]
    linarith
  have hcard_eq : ((Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime).card = Nat.primeCountingMod y 1 1 := by
    rw [Nat.primeCountingMod_def]
    congr 1; ext p; simp [Int.ModEq]
  rw [hcard_eq]
  have hq1 : ((1 : ℕ) : ℝ) ≤ (Real.log y) ^ (1 : ℝ) := by rw [Nat.cast_one, Real.rpow_one]; linarith
  have h1 := (abs_le.mp (hSW y hy2 1 le_rfl hq1 (1 : ℤ) (by simpa using isCoprime_one_left))).2
  simp only [Nat.totient_one, Nat.cast_one, div_one] at h1
  have hli_ub : TauCeti.Real.logIntegral y ≤ (1 + ε / 2) * y / Real.log y := by
    have hlog_pos : 0 < Real.log y := by linarith
    have hy_pos : 0 < y := by linarith
    have := (div_lt_iff₀ hy_pos).mp hli_y
    rw [le_div_iff₀ hlog_pos]; linarith
  have hsw_ub : C_sw * y * Real.exp (-c₃ * Real.sqrt (Real.log y)) ≤ (ε / 2) * y / Real.log y := by
    rw [le_div_iff₀ (by linarith : 0 < Real.log y)]
    rw [Real.rpow_one] at hsw_y
    have hmul := mul_le_mul_of_nonneg_right hsw_y (by positivity : 0 ≤ (ε / 2) * y)
    linarith [show (2 / ε) * C_sw * Real.log y * Real.exp (-c₃ * Real.sqrt (Real.log y)) * ((ε / 2) * y) =
      C_sw * y * Real.exp (-c₃ * Real.sqrt (Real.log y)) * Real.log y by field_simp [hε.ne']]
  linarith [show (1 + ε / 2) * y / Real.log y + (ε / 2) * y / Real.log y = (1 + ε) * y / Real.log y by ring]

/-- Single-bucket upper bound for the inner `p₂`-sum in `chen_p2_sum_upper`. -/
private lemma chen_p2_bucket_upper {X C_mert δ α Δ : ℝ} {L j : ℕ}
    (hCm : 0 < C_mert) (hδ : 0 < δ) (hL_pos : (0 : ℝ) < L)
    (hlogX_max : max 64 (1000 * (L : ℝ) * (C_mert + 1) / δ) ≤ Real.log X)
    (hX_pos : 0 < X) (hX1 : 1 ≤ X)
    (hα_lo : 1 / 8 ≤ α)
    (hΔ_pos : 0 < Δ) (hΔ_le : Δ ≤ δ / 12) (hΔ_le1 : Δ ≤ 1 / 6)
    (hMert : ∀ A B : ℕ, 3 ≤ A → A ≤ B →
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ≤
        Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) + C_mert / Real.log (A : ℝ))
    (u : ℕ → ℝ) (hu_eq : ∀ k, u k = 1 / 3 + (k : ℝ) * Δ)
    (b_pt : ℕ → ℕ) (hb_eq : ∀ k, b_pt k = ⌊X ^ (u k)⌋₊)
    (H : ℝ → ℝ)
    (hj_lo : 1 / 3 ≤ u j) (hj_hi : u (j + 1) ≤ (1 - α) / 2)
    (hH_j : Δ / (u (j + 1) * (1 - α - u (j + 1))) ≤ H (u (j + 1)) - H (u j)) :
    ∑ p₂ ∈ (Finset.Ioc (b_pt j) (b_pt (j + 1))).filter Nat.Prime,
      (1 : ℝ) / ((p₂ : ℝ) * (1 - α - Real.log (p₂ : ℝ) / Real.log X)) ≤
      (1 + δ) * (H (u (j + 1)) - H (u j)) + δ / (4 * (L : ℝ)) := by
  have hlogX : 64 ≤ Real.log X := (le_max_left _ _).trans hlogX_max
  have hlogX_pos : 0 < Real.log X := by linarith
  have hdu : u (j + 1) - u j = Δ := by rw [hu_eq, hu_eq]; push_cast; ring
  have hu_le : u j ≤ 1 / 2 := by linarith
  have hu1_lo : 1 / 3 ≤ u (j + 1) := by linarith
  have h1au : 1 / 3 ≤ 1 - α - u (j + 1) := by linarith
  have hmono_b : b_pt j ≤ b_pt (j + 1) := by
    rw [hb_eq, hb_eq]
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
  have hbj_ge3 : 3 ≤ b_pt j := by
    rw [hb_eq]
    refine Nat.le_floor ?_
    have h1 : Real.exp 20 ≤ X ^ (1 / 3 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 20 := by
      have h22 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
      rw [← Real.exp_nat_mul] at h22; norm_num at h22
      linarith [Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 20)]
    push_cast
    exact h3.trans (h1.trans (Real.rpow_le_rpow_of_exponent_le hX1 hj_lo))
  have hpt : ∀ p₂ ∈ (Finset.Ioc (b_pt j) (b_pt (j + 1))).filter Nat.Prime,
      (1 : ℝ) / ((p₂ : ℝ) * (1 - α - Real.log (p₂ : ℝ) / Real.log X)) ≤
        (1 / (1 - α - u (j + 1))) * (1 / ((p₂ : ℝ) - 1)) := fun p₂ hp₂ ↦ by
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1 with ⟨_, hp_hi⟩
    have hp_le_pow : (p₂ : ℝ) ≤ X ^ (u (j + 1)) :=
      (Nat.cast_le.mpr hp_hi).trans (hb_eq (j + 1) ▸ Nat.floor_le (by positivity))
    have hlog_le : Real.log (p₂ : ℝ) / Real.log X ≤ u (j + 1) := by
      rw [div_le_iff₀ hlogX_pos]
      have h := Real.log_le_log (by exact_mod_cast (Finset.mem_filter.mp hp₂).2.pos) hp_le_pow
      rwa [Real.log_rpow hX_pos] at h
    have hp2 : (2 : ℝ) ≤ p₂ := by exact_mod_cast (Finset.mem_filter.mp hp₂).2.two_le
    have hden1 : 1 - α - u (j + 1) ≤ 1 - α - Real.log (p₂ : ℝ) / Real.log X := by linarith
    have hden2 : (p₂ : ℝ) - 1 ≤ (p₂ : ℝ) := by linarith
    rw [one_div_mul_one_div, mul_comm (p₂ : ℝ)]
    exact one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith))
      (mul_le_mul hden1 hden2 (by linarith) (by linarith))
  have hm := hMert (b_pt j) (b_pt (j + 1)) hbj_ge3 hmono_b
  have hlog_bj_ge : (1 / 4 : ℝ) * Real.log X ≤ Real.log (b_pt j : ℝ) := by
    have h1 : X ^ (1 / 3 : ℝ) / 2 ≤ (b_pt j : ℝ) := by
      have hpow : X ^ (1 / 3 : ℝ) ≤ X ^ (u j) := Real.rpow_le_rpow_of_exponent_le hX1 hj_lo
      have h2 : (2 : ℝ) ≤ X ^ (1 / 3 : ℝ) := by
        rw [Real.rpow_def_of_pos hX_pos]
        linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log X * (1 / 3))]
      rw [hb_eq]; linarith [Nat.lt_floor_add_one (X ^ (u j))]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) two_ne_zero, Real.log_rpow hX_pos] at h2
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hlog_rat : Real.log (Real.log (b_pt (j + 1) : ℝ) / Real.log (b_pt j : ℝ)) ≤
      Δ / u j + 8 / Real.log X := by
    have hbj1_pos : 0 < b_pt (j + 1) := by omega
    have h1 : Real.log (b_pt (j + 1) : ℝ) ≤ u (j + 1) * Real.log X := by
      have := Real.log_le_log (Nat.cast_pos.mpr hbj1_pos)
        (hb_eq (j + 1) ▸ Nat.floor_le (by positivity) : (b_pt (j + 1) : ℝ) ≤ X ^ (u (j + 1)))
      rwa [Real.log_rpow hX_pos] at this
    have h2 : u j * Real.log X - Real.log 2 ≤ Real.log (b_pt j : ℝ) := by
      have hgt2 : (2 : ℝ) ≤ X ^ (u j) := by
        have : X ^ (1 / 3 : ℝ) ≤ X ^ (u j) := Real.rpow_le_rpow_of_exponent_le hX1 hj_lo
        rw [Real.rpow_def_of_pos hX_pos] at this
        linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log X * (1 / 3))]
      have hge : X ^ (u j) / 2 ≤ (b_pt j : ℝ) := by rw [hb_eq]; linarith [Nat.lt_floor_add_one (X ^ (u j))]
      have hl := Real.log_le_log (by positivity) hge
      rwa [Real.log_div (by positivity) two_ne_zero, Real.log_rpow hX_pos] at hl
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlog_bj_pos : 0 < Real.log (b_pt j : ℝ) := by linarith
    have hlog_bj1_ge : Real.log (b_pt j : ℝ) ≤ Real.log (b_pt (j + 1) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hmono_b)
    have hpos : 0 < Real.log (b_pt (j + 1) : ℝ) / Real.log (b_pt j : ℝ) :=
      div_pos (by linarith) hlog_bj_pos
    have hlog_sub := Real.log_le_sub_one_of_pos hpos
    have hnum : Real.log (b_pt (j + 1) : ℝ) - Real.log (b_pt j : ℝ) ≤ Δ * Real.log X + 1 := by
      have hduX : u (j + 1) * Real.log X - u j * Real.log X = Δ * Real.log X := by
        linear_combination hdu * Real.log X
      linarith
    have hden_ge : u j * Real.log X - 1 ≤ Real.log (b_pt j : ℝ) := by linarith
    have hu_pos : 0 < u j := by linarith
    have hden_pos : 0 < u j * Real.log X - 1 := by nlinarith only [hj_lo, hlogX]
    have hsub_le : Real.log (b_pt (j + 1) : ℝ) / Real.log (b_pt j : ℝ) - 1 ≤
        (Δ * Real.log X + 1) / (u j * Real.log X - 1) := by
      rw [div_sub_one hlog_bj_pos.ne']
      exact div_le_div₀ (by positivity) hnum hden_pos hden_ge
    have hden_cmp : (Δ * Real.log X + 1) / (u j * Real.log X - 1) ≤ Δ / u j + 8 / Real.log X := by
      have h1' : (Δ * Real.log X + 1) / (u j * Real.log X - 1) - Δ / u j =
          (u j + Δ) / (u j * (u j * Real.log X - 1)) := by
        rw [div_sub_div _ _ hden_pos.ne' hu_pos.ne',
          div_eq_div_iff (mul_ne_zero hden_pos.ne' hu_pos.ne') (mul_ne_zero hu_pos.ne' hden_pos.ne')]
        ring
      have h2' : (u j + Δ) / (u j * (u j * Real.log X - 1)) ≤ 8 / Real.log X := by
        rw [div_le_div_iff₀ (mul_pos hu_pos hden_pos) hlogX_pos]
        have hu_sq : (1 / 9 : ℝ) ≤ u j * u j := by nlinarith only [hj_lo]
        have hmul_sq : (8 / 9 : ℝ) * Real.log X ≤ 8 * (u j * u j) * Real.log X := by
          nlinarith only [hu_sq, hlogX_pos]
        nlinarith only [hj_lo, hu_le, hΔ_le1, hlogX, hmul_sq]
      linarith only [h1', h2']
    linarith only [hlog_sub, hsub_le, hden_cmp]
  have hmain_step : (1 / (1 - α - u (j + 1))) * (Δ / u j) ≤ (1 + δ) * (H (u (j + 1)) - H (u j)) := by
    have hratio : u (j + 1) / u j ≤ 1 + δ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith only [hdu, hj_lo, hΔ_le, hδ]
    calc (1 / (1 - α - u (j + 1))) * (Δ / u j)
        = (u (j + 1) / u j) * (Δ / (u (j + 1) * (1 - α - u (j + 1)))) := by
          field_simp [show u j ≠ 0 by linarith, show u (j + 1) ≠ 0 by linarith,
            show 1 - α - u (j + 1) ≠ 0 by linarith]
      _ ≤ (1 + δ) * (H (u (j + 1)) - H (u j)) :=
          mul_le_mul hratio hH_j (by positivity) (by positivity)
  have herr_step : (1 / (1 - α - u (j + 1))) * (8 / Real.log X + C_mert / Real.log (b_pt j : ℝ)) ≤
      δ / (4 * (L : ℝ)) := by
    have h1 : 1 / (1 - α - u (j + 1)) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : C_mert / Real.log (b_pt j : ℝ) ≤ 4 * C_mert / Real.log X := by
      have := div_le_div_of_nonneg_left hCm.le (by positivity) hlog_bj_ge
      linarith [show C_mert / ((1 / 4 : ℝ) * Real.log X) = 4 * C_mert / Real.log X by ring]
    have h3 : 1000 * (L : ℝ) * (C_mert + 1) / δ ≤ Real.log X := (le_max_right _ _).trans hlogX_max
    have h4 : 24 * (1 + C_mert) / Real.log X ≤ δ / (4 * (L : ℝ)) := by
      rw [div_le_div_iff₀ hlogX_pos (by positivity)]
      have h3' := (div_le_iff₀ hδ).mp h3
      nlinarith only [h3', hL_pos, hCm, hδ]
    calc (1 / (1 - α - u (j + 1))) * (8 / Real.log X + C_mert / Real.log (b_pt j : ℝ))
        ≤ 3 * (8 / Real.log X + 4 * C_mert / Real.log X) :=
          mul_le_mul h1 (by linarith) (by positivity) (by norm_num)
      _ ≤ 24 * (1 + C_mert) / Real.log X := by
          have : (0 : ℝ) ≤ 12 * C_mert / Real.log X := by positivity
          linarith [show 3 * (8 / Real.log X + 4 * C_mert / Real.log X) +
            12 * C_mert / Real.log X = 24 * (1 + C_mert) / Real.log X by ring]
      _ ≤ δ / (4 * (L : ℝ)) := h4
  calc ∑ p₂ ∈ (Finset.Ioc (b_pt j) (b_pt (j + 1))).filter Nat.Prime,
          (1 : ℝ) / ((p₂ : ℝ) * (1 - α - Real.log (p₂ : ℝ) / Real.log X))
      ≤ ∑ p₂ ∈ (Finset.Ioc (b_pt j) (b_pt (j + 1))).filter Nat.Prime,
          (1 / (1 - α - u (j + 1))) * (1 / ((p₂ : ℝ) - 1)) := Finset.sum_le_sum hpt
    _ = (1 / (1 - α - u (j + 1))) * ∑ p₂ ∈ (Finset.Ioc (b_pt j) (b_pt (j + 1))).filter Nat.Prime,
          (1 : ℝ) / ((p₂ : ℝ) - 1) := by rw [← Finset.mul_sum]
    _ ≤ (1 / (1 - α - u (j + 1))) *
          (Real.log (Real.log (b_pt (j + 1) : ℝ) / Real.log (b_pt j : ℝ)) +
            C_mert / Real.log (b_pt j : ℝ)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ (1 / (1 - α - u (j + 1))) * (Δ / u j) +
          (1 / (1 - α - u (j + 1))) * (8 / Real.log X + C_mert / Real.log (b_pt j : ℝ)) := by
          have hnn : 0 ≤ 1 / (1 - α - u (j + 1)) := by positivity
          nlinarith only [hlog_rat, hnn]
    _ ≤ (1 + δ) * (H (u (j + 1)) - H (u j)) + δ / (4 * (L : ℝ)) := add_le_add hmain_step herr_step

/-- Telescoping exact-antiderivative upper bound for the inner `p₂`-sum:
for fixed `p₁` with `α = log p₁ / log X ∈ [1/8, 1/3]`,
`∑_{y₀ < p₂ < √(N/p₁)} 1 / (p₂ * (1 - α - log p₂ / log X)) ≤ (1 + δ) * log(2 - 3α) / (1 - α)`. -/
private lemma chen_p2_sum_upper {C_mert δ : ℝ} (hCm : 0 < C_mert) (hδ : 0 < δ)
    (hMert : ∀ A B : ℕ, 3 ≤ A → A ≤ B →
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ≤
        Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) + C_mert / Real.log (A : ℝ)) :
    ∀ᶠ X : ℝ in Filter.atTop,
      let y₀ := ⌊X ^ (1 / 3 : ℝ)⌋₊
      let N := ⌊(X - 1) / 2⌋₊
      ∀ p₁ : ℕ, (X ^ (1 / 8 : ℝ) : ℝ) < (p₁ : ℝ) → (p₁ : ℝ) ≤ X ^ (1 / 3 : ℝ) →
        let α := Real.log (p₁ : ℝ) / Real.log X
        ∑ p₂ ∈ (Finset.Ioc y₀ ⌊Real.sqrt ((N : ℝ) / (p₁ : ℝ))⌋₊).filter Nat.Prime,
          (1 : ℝ) / ((p₂ : ℝ) * (1 - α - Real.log (p₂ : ℝ) / Real.log X)) ≤
          (1 + δ) * Real.log (2 - 3 * α) / (1 - α) + δ / 4 := by
  set L : ℕ := max 10 ⌈12 / δ⌉₊
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL_ge : 12 / δ ≤ (L : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  filter_upwards [eventually_ge_atTop (Real.exp (max 64 (1000 * (L : ℝ) * (C_mert + 1) / δ)))] with X hXexp
  intro y₀ N p₁ hp₁_lo hp₁_hi α
  have hlogX_max : max 64 (1000 * (L : ℝ) * (C_mert + 1) / δ) ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hXexp
  have hlogX : 64 ≤ Real.log X := (le_max_left _ _).trans hlogX_max
  have hlogX_pos : 0 < Real.log X := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXexp
  have hX1 : 1 ≤ X := le_trans (Real.one_le_exp (by positivity)) hXexp
  have hα_lo : 1 / 8 ≤ α := by
    dsimp only [α]; rw [le_div_iff₀ hlogX_pos]
    have h1 := Real.log_le_log (by positivity) hp₁_lo.le
    rw [Real.log_rpow hX_pos] at h1; linarith
  have hα_hi : α ≤ 1 / 3 := by
    dsimp only [α]; rw [div_le_iff₀ hlogX_pos]
    have h1 := Real.log_le_log (by linarith [Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ)]) hp₁_hi
    rw [Real.log_rpow hX_pos] at h1; linarith
  set B_top : ℕ := ⌊Real.sqrt ((N : ℝ) / (p₁ : ℝ))⌋₊
  by_cases h_empty : B_top ≤ y₀
  · rw [Finset.Ioc_eq_empty_of_le h_empty, Finset.filter_empty, Finset.sum_empty]
    have h23 : 1 ≤ 2 - 3 * α := by linarith
    have : 0 ≤ Real.log (2 - 3 * α) := Real.log_nonneg h23
    have : 0 < 1 - α := by linarith
    positivity
  have hy₀_lt_B : y₀ < B_top := not_le.mp h_empty
  have hB_le_pow : (B_top : ℝ) ≤ X ^ ((1 - α) / 2) := by
    have h1 : (B_top : ℝ) ≤ Real.sqrt ((N : ℝ) / (p₁ : ℝ)) := Nat.floor_le (Real.sqrt_nonneg _)
    have hN_le : (N : ℝ) ≤ X := (Nat.floor_le (by linarith)).trans (by linarith)
    have hp₁_eq : (p₁ : ℝ) = X ^ α := by
      rw [Real.rpow_def_of_pos hX_pos]
      have : Real.log X * α = Real.log (p₁ : ℝ) := by dsimp [α]; field_simp [hlogX_pos.ne']
      rw [this, Real.exp_log (by linarith [Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ)])]
    have hdiv : (N : ℝ) / (p₁ : ℝ) ≤ X ^ (1 - α) := by
      rw [hp₁_eq, Real.rpow_sub hX_pos, Real.rpow_one]
      exact div_le_div_of_nonneg_right hN_le (by positivity)
    calc (B_top : ℝ) ≤ Real.sqrt (X ^ (1 - α)) := h1.trans (Real.sqrt_le_sqrt hdiv)
      _ = X ^ ((1 - α) / 2) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]; congr 1; ring
  have h_beta_hi : (1 / 3 : ℝ) < (1 - α) / 2 := by
    have h1 : X ^ (1 / 3 : ℝ) < (B_top : ℝ) := by
      have hy : X ^ (1 / 3 : ℝ) < (y₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have : (y₀ : ℝ) + 1 ≤ (B_top : ℝ) := by exact_mod_cast hy₀_lt_B
      linarith
    have hlt : X ^ (1 / 3 : ℝ) < X ^ ((1 - α) / 2) := h1.trans_le hB_le_pow
    by_contra hle; push Not at hle
    exact not_le.mpr hlt (Real.rpow_le_rpow_of_exponent_le hX1 hle)
  set Δ : ℝ := ((1 - α) / 2 - 1 / 3) / (L : ℝ)
  have hΔ_pos : 0 < Δ := by positivity
  have hΔ_le : Δ ≤ δ / 12 := by
    dsimp only [Δ]
    have hnum : (1 - α) / 2 - 1 / 3 ≤ 1 := by linarith
    have h1 : ((1 - α) / 2 - 1 / 3) / (L : ℝ) ≤ 1 / (12 / δ) :=
      div_le_div₀ zero_le_one hnum (by positivity) hL_ge
    linarith [show 1 / (12 / δ) = δ / 12 by field_simp [hδ.ne']]
  let u (j : ℕ) : ℝ := 1 / 3 + (j : ℝ) * Δ
  let b_pt (j : ℕ) : ℕ := ⌊X ^ (u j)⌋₊
  have hb0 : b_pt 0 = y₀ := by simp [b_pt, u, y₀]
  have hB_le_bL : B_top ≤ b_pt L := by
    have huL : u L = (1 - α) / 2 := by dsimp [u, Δ]; field_simp [hL_pos.ne']; ring
    dsimp [b_pt]; rw [huL]; exact Nat.le_floor hB_le_pow
  have hmono_b : ∀ j : ℕ, b_pt j ≤ b_pt (j + 1) := fun j ↦
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp [u]; push_cast; linarith))
  -- Cover `Ioc y₀ B_top` by `j ∈ range L` buckets `Ioc (b_pt j) (b_pt (j + 1))`:
  have hcov : Finset.Ioc y₀ B_top ⊆ (Finset.range L).biUnion fun j ↦ Finset.Ioc (b_pt j) (b_pt (j + 1)) := by
    intro p hp
    rcases Finset.mem_Ioc.mp hp with ⟨hp1, hp2⟩
    have hex : ∃ j ≤ L, p ≤ b_pt j := ⟨L, le_rfl, hp2.trans hB_le_bL⟩
    let j0 := Nat.find hex
    have hj0_spec : j0 ≤ L ∧ p ≤ b_pt j0 := Nat.find_spec hex
    have hj0_pos : 0 < j0 := by
      by_contra h0; push Not at h0
      have : j0 = 0 := by omega
      rw [this, hb0] at hj0_spec; omega
    have hprev : b_pt (j0 - 1) < p := by
      by_contra hle; push Not at hle
      exact Nat.find_min hex (show j0 - 1 < j0 by omega) ⟨by omega, hle⟩
    refine Finset.mem_biUnion.mpr ⟨j0 - 1, Finset.mem_range.mpr (by omega),
      Finset.mem_Ioc.mpr ⟨hprev, by rw [Nat.sub_add_cancel hj0_pos]; exact hj0_spec.2⟩⟩
  -- Antiderivative `H(t) = log(t / (1 - α - t)) / (1 - α)` has decreasing derivative `1 / (t(1 - α - t))`
  let H : ℝ → ℝ := fun t ↦ Real.log (t / (1 - α - t)) / (1 - α)
  have hH_step : ∀ j ∈ Finset.range L,
      Δ / (u (j + 1) * (1 - α - u (j + 1))) ≤ H (u (j + 1)) - H (u j) := fun j hj ↦ by
    have hjL : j < L := Finset.mem_range.mp hj
    have hj_lo : 1 / 3 ≤ u j := by dsimp [u]; linarith [mul_nonneg (Nat.cast_nonneg j) hΔ_pos.le]
    have hj_hi : u (j + 1) ≤ (1 - α) / 2 := by
      dsimp [u, Δ]
      have h1 : ((j + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ L)
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ ((1 - α) / 2 - 1 / 3) / (L : ℝ) by positivity)
      rw [mul_div_cancel₀ _ hL_pos.ne'] at h2; linarith
    have hlt : u j < u (j + 1) := by dsimp [u]; push_cast; linarith
    have hderiv : ∀ t ∈ Set.Icc (u j) (u (j + 1)),
        HasDerivAt H (1 / (t * (1 - α - t))) t := fun t ht ↦ by
      have ht1 : 0 < t := by linarith [ht.1]
      have ht2 : 0 < 1 - α - t := by linarith [ht.2]
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - α - s) (-1) t :=
        ((hasDerivAt_const t (1 - α)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
      have hd1 : HasDerivAt (fun s : ℝ ↦ s / (1 - α - s))
          ((1 * (1 - α - t) - t * (-1)) / (1 - α - t) ^ 2) t :=
        (hasDerivAt_id' t).div hsub ht2.ne'
      have hd2 := (hd1.log (div_pos ht1 ht2).ne').div_const (1 - α)
      convert hd2 using 1
      field_simp [ht1.ne', ht2.ne', show 1 - α ≠ 0 by linarith]; ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope H (fun t ↦ 1 / (t * (1 - α - t))) hlt
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
    have hdiff : u (j + 1) - u j = Δ := by dsimp [u]; push_cast; ring
    have hc_le : c * (1 - α - c) ≤ u (j + 1) * (1 - α - u (j + 1)) := by
      have hc1 := hc.2.le
      nlinarith only [hc1, hj_hi]
    have hinv : 1 / (u (j + 1) * (1 - α - u (j + 1))) ≤ 1 / (c * (1 - α - c)) :=
      one_div_le_one_div_of_le (mul_pos (by linarith [hc.1]) (by linarith [hc.2])) hc_le
    rw [hdiff] at hslope
    have hmul := mul_le_mul_of_nonneg_left hinv hΔ_pos.le
    have h2 := (eq_div_iff hΔ_pos.ne').mp hslope
    linarith [show Δ * (1 / (u (j + 1) * (1 - α - u (j + 1)))) =
      Δ / (u (j + 1) * (1 - α - u (j + 1))) by ring,
      show Δ * (1 / (c * (1 - α - c))) = 1 / (c * (1 - α - c)) * Δ by ring]
  -- Bound each bucket `j ∈ range L`:
  have hΔ_le1 : Δ ≤ 1 / 6 := by
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    have hdiff_nn : 0 ≤ (1 - α) / 2 - 1 / 3 := by linarith
    have hdiff_le : (1 - α) / 2 - 1 / 3 ≤ 1 / 6 := by linarith
    exact (div_le_self hdiff_nn hL1).trans hdiff_le
  have hbucket : ∀ j ∈ Finset.range L,
      ∑ p₂ ∈ (Finset.Ioc (b_pt j) (b_pt (j + 1))).filter Nat.Prime,
        (1 : ℝ) / ((p₂ : ℝ) * (1 - α - Real.log (p₂ : ℝ) / Real.log X)) ≤
        (1 + δ) * (H (u (j + 1)) - H (u j)) + δ / (4 * (L : ℝ)) := fun j hj ↦ by
    have hjL : j < L := Finset.mem_range.mp hj
    have hj_lo : 1 / 3 ≤ u j := by dsimp [u]; linarith [mul_nonneg (Nat.cast_nonneg j) hΔ_pos.le]
    have hj_hi : u (j + 1) ≤ (1 - α) / 2 := by
      dsimp [u, Δ]
      have h1 : ((j + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ L)
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ ((1 - α) / 2 - 1 / 3) / (L : ℝ) by positivity)
      rw [mul_div_cancel₀ _ hL_pos.ne'] at h2; linarith
    exact chen_p2_bucket_upper hCm hδ hL_pos hlogX_max hX_pos hX1 hα_lo hΔ_pos hΔ_le hΔ_le1
      hMert u (fun _ ↦ rfl) b_pt (fun _ ↦ rfl) H hj_lo hj_hi (hH_step j hj)
  -- Telescope H(u (j + 1)) - H(u j) over j ∈ range L:
  have htel_H : ∑ j ∈ Finset.range L, (H (u (j + 1)) - H (u j)) =
      Real.log (2 - 3 * α) / (1 - α) := by
    have hsum : ∑ j ∈ Finset.range L, (H (u (j + 1)) - H (u j)) = H (u L) - H (u 0) :=
      Finset.sum_range_sub (fun j ↦ H (u j)) L
    rw [hsum]
    have hu0 : u 0 = 1 / 3 := by simp [u]
    have huL : u L = (1 - α) / 2 := by dsimp [u, Δ]; field_simp [hL_pos.ne']; ring
    rw [hu0, huL]; dsimp only [H]
    have h1 : ((1 - α) / 2) / (1 - α - (1 - α) / 2) = 1 := by
      rw [show 1 - α - (1 - α) / 2 = (1 - α) / 2 by ring, div_self (by linarith)]
    have h2 : (1 / 3 : ℝ) / (1 - α - 1 / 3) = (2 - 3 * α)⁻¹ := by
      rw [show 1 - α - 1 / 3 = (2 - 3 * α) / 3 by ring,
        div_div_div_cancel_right₀ (by norm_num : (3 : ℝ) ≠ 0), one_div]
    rw [h1, Real.log_one, zero_div, zero_sub, h2, Real.log_inv, neg_div, neg_neg]
  have hcov_f : (Finset.Ioc y₀ B_top).filter Nat.Prime ⊆
      (Finset.range L).biUnion fun j ↦ (Finset.Ioc (b_pt j) (b_pt (j + 1))).filter Nat.Prime := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpI, hpP⟩
    rcases Finset.mem_biUnion.mp (hcov hpI) with ⟨j, hj, hpj⟩
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hpj, hpP⟩⟩
  have hterm_nn : ∀ p₂ ∈ (Finset.range L).biUnion
      (fun j ↦ (Finset.Ioc (b_pt j) (b_pt (j + 1))).filter Nat.Prime),
      0 ≤ (1 : ℝ) / ((p₂ : ℝ) * (1 - α - Real.log (p₂ : ℝ) / Real.log X)) := fun p₂ hp₂ ↦ by
    rcases Finset.mem_biUnion.mp hp₂ with ⟨j, hj, hpj⟩
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hpj).1 with ⟨_, hhi⟩
    have hj_hi : u (j + 1) ≤ (1 - α) / 2 := by
      dsimp [u, Δ]
      have : ((j + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast (show j + 1 ≤ L by have := Finset.mem_range.mp hj; omega)
      have := mul_le_mul_of_nonneg_right this
        (show 0 ≤ ((1 - α) / 2 - 1 / 3) / (L : ℝ) by positivity)
      rw [mul_div_cancel₀ _ hL_pos.ne'] at this; linarith
    have hp_le : (p₂ : ℝ) ≤ X ^ (u (j + 1)) :=
      (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by positivity))
    have hlog_le : Real.log (p₂ : ℝ) / Real.log X ≤ u (j + 1) := by
      rw [div_le_iff₀ hlogX_pos]
      have h := Real.log_le_log (by exact_mod_cast (Finset.mem_filter.mp hpj).2.pos) hp_le
      rwa [Real.log_rpow hX_pos] at h
    have : 0 < 1 - α - Real.log (p₂ : ℝ) / Real.log X := by linarith
    positivity
  calc ∑ p₂ ∈ (Finset.Ioc y₀ B_top).filter Nat.Prime,
          (1 : ℝ) / ((p₂ : ℝ) * (1 - α - Real.log (p₂ : ℝ) / Real.log X))
      ≤ ∑ p₂ ∈ ((Finset.range L).biUnion fun j ↦
          (Finset.Ioc (b_pt j) (b_pt (j + 1))).filter Nat.Prime),
          (1 : ℝ) / ((p₂ : ℝ) * (1 - α - Real.log (p₂ : ℝ) / Real.log X)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov_f fun p₂ hp₂ _ ↦ hterm_nn p₂ hp₂
    _ ≤ ∑ j ∈ Finset.range L, ∑ p₂ ∈ (Finset.Ioc (b_pt j) (b_pt (j + 1))).filter Nat.Prime,
          (1 : ℝ) / ((p₂ : ℝ) * (1 - α - Real.log (p₂ : ℝ) / Real.log X)) :=
        sum_biUnion_le_sum hterm_nn
    _ ≤ ∑ j ∈ Finset.range L, ((1 + δ) * (H (u (j + 1)) - H (u j)) + δ / (4 * (L : ℝ))) :=
        Finset.sum_le_sum hbucket
    _ = (1 + δ) * Real.log (2 - 3 * α) / (1 - α) + δ / 4 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, htel_H, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        field_simp [hL_pos.ne']

/-- `α ↦ log (2 - 3α) / (1 - α)` is antitone on `[0, 1/3]`. -/
private lemma log_two_sub_three_div_antitone :
    AntitoneOn (fun α : ℝ ↦ Real.log (2 - 3 * α) / (1 - α)) (Set.Icc 0 (1 / 3)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 3)) ?_ ?_ ?_
  · refine ContinuousOn.div ?_ (by fun_prop) fun α hα ↦ (by linarith [hα.2] : (0 : ℝ) < 1 - α).ne'
    exact ContinuousOn.log (by fun_prop) fun α hα ↦ (by linarith [hα.2] : (0 : ℝ) < 2 - 3 * α).ne'
  · refine DifferentiableOn.div ?_ (by fun_prop) fun α hα ↦
      (by linarith [(interior_subset hα).2] : (0 : ℝ) < 1 - α).ne'
    exact DifferentiableOn.log (by fun_prop) fun α hα ↦
      (by linarith [(interior_subset hα).2] : (0 : ℝ) < 2 - 3 * α).ne'
  · intro α hα
    have hα_mem : α ∈ Set.Icc (0 : ℝ) (1 / 3) := interior_subset hα
    have h23 : 0 < 2 - 3 * α := by linarith [hα_mem.2]
    have h1a : 0 < 1 - α := by linarith [hα_mem.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (2 - 3 * s)) (-3 / (2 - 3 * α)) α := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 - 3 * s) (-3) α :=
        ((hasDerivAt_const α (2 : ℝ)).sub ((hasDerivAt_id' α).const_mul 3)).congr_deriv (by ring)
      exact hlin.log h23.ne'
    have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) α :=
      ((hasDerivAt_const α (1 : ℝ)).sub (hasDerivAt_id' α)).congr_deriv (by ring)
    have hd : HasDerivAt (fun s : ℝ ↦ Real.log (2 - 3 * s) / (1 - s))
        (((-3 / (2 - 3 * α)) * (1 - α) - Real.log (2 - 3 * α) * (-1)) / (1 - α) ^ 2) α :=
      hd1.div hd2 h1a.ne'
    rw [hd.deriv]
    have hlog_le : Real.log (2 - 3 * α) ≤ 1 :=
      (Real.log_le_sub_one_of_pos h23).trans (by linarith [hα_mem.1])
    have h1_le : 1 ≤ 3 * (1 - α) / (2 - 3 * α) := by
      rw [one_le_div h23]; linarith [hα_mem.1]
    have hnum : (-3 / (2 - 3 * α)) * (1 - α) - Real.log (2 - 3 * α) * (-1) ≤ 0 := by
      linarith [show (-3 / (2 - 3 * α)) * (1 - α) = -(3 * (1 - α) / (2 - 3 * α)) by ring]
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)

/-- Outer 100-bucket bound on the `p₁`-sum for `chenTripleSet_card_upper`. -/
private lemma chenTripleSet_outer_sum_upper {X C_mert δ : ℝ}
    (hCm : 0 < C_mert) (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 16)
    (hlogX_max : max 64 (10 ^ 6 * (C_mert + 1) / δ) ≤ Real.log X) (hX1 : 1 ≤ X)
    (hMert : ∀ A B : ℕ, 3 ≤ A → A ≤ B →
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ≤
        Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) + C_mert / Real.log (A : ℝ)) :
    ∑ p₁ ∈ (Finset.Ioc ⌊X ^ (1 / 8 : ℝ)⌋₊ ⌊X ^ (1 / 3 : ℝ)⌋₊).filter Nat.Prime,
      (1 / (p₁ : ℝ)) * ((1 + δ) * Real.log (2 - 3 * (Real.log (p₁ : ℝ) / Real.log X)) /
        (1 - Real.log (p₁ : ℝ) / Real.log X) + δ / 4) ≤
      (1 + δ) * (3684 / 10000) + δ := by
  suffices ∀ K : ℕ, K = 100 →
      ∑ p₁ ∈ (Finset.Ioc ⌊X ^ (1 / 8 : ℝ)⌋₊ ⌊X ^ (1 / 3 : ℝ)⌋₊).filter Nat.Prime,
        (1 / (p₁ : ℝ)) * ((1 + δ) * Real.log (2 - 3 * (Real.log (p₁ : ℝ) / Real.log X)) /
          (1 - Real.log (p₁ : ℝ) / Real.log X) + δ / 4) ≤
        (1 + δ) * (3684 / 10000) + δ by
    exact this 100 rfl
  intro K hK
  have hlogX : 64 ≤ Real.log X := (le_max_left _ _).trans hlogX_max
  have hlogX_pos : 0 < Real.log X := by linarith
  have hX_pos : 0 < X := by linarith
  set z₀ : ℕ := ⌊X ^ (1 / 8 : ℝ)⌋₊
  set y₀ : ℕ := ⌊X ^ (1 / 3 : ℝ)⌋₊
  let a_pt (k : ℕ) : ℝ := 1 / 8 + (k : ℝ) * (1 / 480 : ℝ)
  let c_pt (k : ℕ) : ℕ := ⌊X ^ (a_pt k)⌋₊
  have hc0 : c_pt 0 = z₀ := by simp [c_pt, a_pt, z₀]
  have hcK : c_pt K = y₀ := by
    rw [hK]; dsimp [c_pt, a_pt, y₀]; congr 2; norm_num
  have hmono_c : ∀ k : ℕ, c_pt k ≤ c_pt (k + 1) := fun k ↦
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp [a_pt]; push_cast; linarith))
  have hcov1 : (Finset.Ioc z₀ y₀).filter Nat.Prime ⊆
      (Finset.range K).biUnion fun k ↦ (Finset.Ioc (c_pt k) (c_pt (k + 1))).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpI, hpP⟩
    rcases Finset.mem_Ioc.mp hpI with ⟨hp1, hp2⟩
    have hex : ∃ k ≤ K, p ≤ c_pt k := ⟨K, le_rfl, hcK ▸ hp2⟩
    let k0 := Nat.find hex
    have hk0_spec : k0 ≤ K ∧ p ≤ c_pt k0 := Nat.find_spec hex
    have hk0_pos : 0 < k0 := by
      by_contra h0; push Not at h0
      have : k0 = 0 := by omega
      rw [this, hc0] at hk0_spec; omega
    have hprev : c_pt (k0 - 1) < p := by
      by_contra hle; push Not at hle
      exact Nat.find_min hex (show k0 - 1 < k0 by omega) ⟨by omega, hle⟩
    exact Finset.mem_biUnion.mpr ⟨k0 - 1, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hprev, by rw [Nat.sub_add_cancel hk0_pos]; exact hk0_spec.2⟩, hpP⟩⟩
  have hterm_nn : ∀ p₁ ∈ (Finset.range K).biUnion fun k ↦
      (Finset.Ioc (c_pt k) (c_pt (k + 1))).filter Nat.Prime,
      0 ≤ (1 / (p₁ : ℝ)) * ((1 + δ) * Real.log (2 - 3 * (Real.log (p₁ : ℝ) / Real.log X)) /
        (1 - Real.log (p₁ : ℝ) / Real.log X) + δ / 4) := fun p₁ hp₁ ↦ by
    rcases Finset.mem_biUnion.mp hp₁ with ⟨k, hk, hpk⟩
    have hk100 : k < 100 := hK ▸ Finset.mem_range.mp hk
    have hp_le : (p₁ : ℝ) ≤ X ^ (1 / 3 : ℝ) := by
      have h1 : (p₁ : ℝ) ≤ (c_pt (k + 1) : ℝ) := Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpk).1).2
      have h2 : (c_pt (k + 1) : ℝ) ≤ X ^ (a_pt (k + 1)) := Nat.floor_le (by positivity)
      have h3 : a_pt (k + 1) ≤ 1 / 3 := by
        dsimp [a_pt]; have : ((k + 1 : ℕ) : ℝ) ≤ 100 := by exact_mod_cast (by omega : k + 1 ≤ 100)
        linarith
      exact h1.trans (h2.trans (Real.rpow_le_rpow_of_exponent_le hX1 h3))
    have hα_le : Real.log (p₁ : ℝ) / Real.log X ≤ 1 / 3 := by
      rw [div_le_iff₀ hlogX_pos]
      have h := Real.log_le_log (by exact_mod_cast (Finset.mem_filter.mp hpk).2.pos) hp_le
      rwa [Real.log_rpow hX_pos] at h
    have hlog23 : 0 ≤ Real.log (2 - 3 * (Real.log (p₁ : ℝ) / Real.log X)) :=
      Real.log_nonneg (by linarith)
    have h1a : 0 < 1 - Real.log (p₁ : ℝ) / Real.log X := by linarith
    positivity
  have hbucket1 : ∀ k ∈ Finset.range K,
      ∑ p₁ ∈ (Finset.Ioc (c_pt k) (c_pt (k + 1))).filter Nat.Prime,
        (1 / (p₁ : ℝ)) * ((1 + δ) * Real.log (2 - 3 * (Real.log (p₁ : ℝ) / Real.log X)) /
          (1 - Real.log (p₁ : ℝ) / Real.log X) + δ / 4) ≤
      (1 + δ) * ((1 / 480 : ℝ) * (Real.log (2 - 3 * a_pt k) / (a_pt k * (1 - a_pt k)))) +
        δ / 100 := fun k hk ↦ by
    have hk100 : k < 100 := hK ▸ Finset.mem_range.mp hk
    have ha_lo : 1 / 8 ≤ a_pt k := by
      dsimp [a_pt]; linarith [mul_nonneg (Nat.cast_nonneg k) (by norm_num : (0 : ℝ) ≤ 1 / 480)]
    have ha_hi : a_pt (k + 1) ≤ 1 / 3 := by
      dsimp [a_pt]; have : ((k + 1 : ℕ) : ℝ) ≤ 100 := by exact_mod_cast (by omega : k + 1 ≤ 100)
      linarith
    have ha_k_hi : a_pt k ≤ 1 / 3 := by dsimp [a_pt] at ha_hi ⊢; push_cast at ha_hi; linarith
    have hck_ge3 : 3 ≤ c_pt k := Nat.le_floor <| by
      have h1 : Real.exp 8 ≤ X ^ (1 / 8 : ℝ) := by
        rw [Real.rpow_def_of_pos hX_pos]; exact Real.exp_le_exp.mpr (by linarith)
      have h3 : (3 : ℝ) ≤ Real.exp 8 := by
        have h22 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
        rw [← Real.exp_nat_mul] at h22; norm_num at h22
        linarith [Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 8)]
      push_cast
      exact h3.trans (h1.trans (Real.rpow_le_rpow_of_exponent_le hX1 ha_lo))
    have hpt1 : ∀ p₁ ∈ (Finset.Ioc (c_pt k) (c_pt (k + 1))).filter Nat.Prime,
        (1 / (p₁ : ℝ)) * ((1 + δ) * Real.log (2 - 3 * (Real.log (p₁ : ℝ) / Real.log X)) /
          (1 - Real.log (p₁ : ℝ) / Real.log X) + δ / 4) ≤
        ((1 + δ) * Real.log (2 - 3 * a_pt k) / (1 - a_pt k) + δ / 4) * (1 / ((p₁ : ℝ) - 1)) := fun p₁ hp₁ ↦ by
      rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1 with ⟨hp_lo, hp_hi⟩
      have hp_gt : X ^ (a_pt k) < (p₁ : ℝ) := (Nat.floor_lt (by positivity)).mp hp_lo
      have hp_le : (p₁ : ℝ) ≤ X ^ (a_pt (k + 1)) :=
        (Nat.cast_le.mpr hp_hi).trans (Nat.floor_le (by positivity))
      have hα_ge : a_pt k ≤ Real.log (p₁ : ℝ) / Real.log X := by
        rw [le_div_iff₀ hlogX_pos]
        have h := Real.log_le_log (by positivity) hp_gt.le
        rwa [Real.log_rpow hX_pos] at h
      have hα_le : Real.log (p₁ : ℝ) / Real.log X ≤ 1 / 3 := by
        rw [div_le_iff₀ hlogX_pos]
        have h := Real.log_le_log (by exact_mod_cast (Finset.mem_filter.mp hp₁).2.pos)
          (hp_le.trans (Real.rpow_le_rpow_of_exponent_le hX1 ha_hi))
        rwa [Real.log_rpow hX_pos] at h
      have hval_le : Real.log (2 - 3 * (Real.log (p₁ : ℝ) / Real.log X)) /
          (1 - Real.log (p₁ : ℝ) / Real.log X) ≤
          Real.log (2 - 3 * a_pt k) / (1 - a_pt k) :=
        log_two_sub_three_div_antitone ⟨by linarith, ha_k_hi⟩ ⟨by linarith, hα_le⟩ hα_ge
      have hp2 : (2 : ℝ) ≤ p₁ := by exact_mod_cast (Finset.mem_filter.mp hp₁).2.two_le
      have hinv_p : (1 : ℝ) / (p₁ : ℝ) ≤ 1 / ((p₁ : ℝ) - 1) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have hnn : 0 ≤ (1 + δ) * Real.log (2 - 3 * (Real.log (p₁ : ℝ) / Real.log X)) /
          (1 - Real.log (p₁ : ℝ) / Real.log X) + δ / 4 := by
        have h1 : 0 ≤ Real.log (2 - 3 * (Real.log (p₁ : ℝ) / Real.log X)) := Real.log_nonneg (by linarith)
        have h2 : 0 < 1 - Real.log (p₁ : ℝ) / Real.log X := by linarith
        positivity
      have hmul_le : (1 + δ) * Real.log (2 - 3 * (Real.log (p₁ : ℝ) / Real.log X)) /
          (1 - Real.log (p₁ : ℝ) / Real.log X) + δ / 4 ≤
          (1 + δ) * Real.log (2 - 3 * a_pt k) / (1 - a_pt k) + δ / 4 := by
        have := mul_le_mul_of_nonneg_left hval_le (by positivity : 0 ≤ 1 + δ)
        linarith [show (1 + δ) * (Real.log (2 - 3 * (Real.log (p₁ : ℝ) / Real.log X)) /
          (1 - Real.log (p₁ : ℝ) / Real.log X)) = (1 + δ) * Real.log (2 - 3 * (Real.log (p₁ : ℝ) / Real.log X)) /
          (1 - Real.log (p₁ : ℝ) / Real.log X) by ring,
          show (1 + δ) * (Real.log (2 - 3 * a_pt k) / (1 - a_pt k)) =
            (1 + δ) * Real.log (2 - 3 * a_pt k) / (1 - a_pt k) by ring]
      rw [mul_comm (1 / (p₁ : ℝ))]
      exact mul_le_mul hmul_le hinv_p (by positivity) (by linarith)
    have hm := hMert (c_pt k) (c_pt (k + 1)) hck_ge3 (hmono_c k)
    have hlog_ck_ge : (1 / 10 : ℝ) * Real.log X ≤ Real.log (c_pt k : ℝ) := by
      have h1 : X ^ (1 / 8 : ℝ) / 2 ≤ (c_pt k : ℝ) := by
        have hpow : X ^ (1 / 8 : ℝ) ≤ X ^ (a_pt k) := Real.rpow_le_rpow_of_exponent_le hX1 ha_lo
        have h2 : (2 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
          rw [Real.rpow_def_of_pos hX_pos]
          linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log X * (1 / 8))]
        linarith [Nat.lt_floor_add_one (X ^ (a_pt k))]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_div (by positivity) two_ne_zero, Real.log_rpow hX_pos] at h2
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have hlog_rat : Real.log (Real.log (c_pt (k + 1) : ℝ) / Real.log (c_pt k : ℝ)) ≤
        (1 / 480 : ℝ) / a_pt k + 20 / Real.log X := by
      have hck1_pos : 0 < c_pt (k + 1) := by have := hmono_c k; omega
      have h1 : Real.log (c_pt (k + 1) : ℝ) ≤ a_pt (k + 1) * Real.log X := by
        have := Real.log_le_log (Nat.cast_pos.mpr hck1_pos)
          (Nat.floor_le (by positivity) : (c_pt (k + 1) : ℝ) ≤ X ^ (a_pt (k + 1)))
        rwa [Real.log_rpow hX_pos] at this
      have h2 : a_pt k * Real.log X - 1 ≤ Real.log (c_pt k : ℝ) := by
        have hgt2 : (2 : ℝ) ≤ X ^ (a_pt k) := by
          have : X ^ (1 / 8 : ℝ) ≤ X ^ (a_pt k) := Real.rpow_le_rpow_of_exponent_le hX1 ha_lo
          rw [Real.rpow_def_of_pos hX_pos] at this
          linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log X * (1 / 8))]
        have hge : X ^ (a_pt k) / 2 ≤ (c_pt k : ℝ) := by linarith [Nat.lt_floor_add_one (X ^ (a_pt k))]
        have hl := Real.log_le_log (by positivity) hge
        rw [Real.log_div (by positivity) two_ne_zero, Real.log_rpow hX_pos] at hl
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        linarith
      have hlog_ck_pos : 0 < Real.log (c_pt k : ℝ) := by linarith
      have hlog_ck1_ge : Real.log (c_pt k : ℝ) ≤ Real.log (c_pt (k + 1) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (hmono_c k))
      have hpos : 0 < Real.log (c_pt (k + 1) : ℝ) / Real.log (c_pt k : ℝ) :=
        div_pos (by linarith) hlog_ck_pos
      have hlog_sub := Real.log_le_sub_one_of_pos hpos
      have hnum : Real.log (c_pt (k + 1) : ℝ) - Real.log (c_pt k : ℝ) ≤ (1 / 480 : ℝ) * Real.log X + 1 := by
        have hda : a_pt (k + 1) - a_pt k = 1 / 480 := by dsimp [a_pt]; push_cast; ring
        have hdaX : a_pt (k + 1) * Real.log X - a_pt k * Real.log X = (1 / 480 : ℝ) * Real.log X := by
          linear_combination hda * Real.log X
        linarith
      have hden_pos : 0 < a_pt k * Real.log X - 1 := by nlinarith only [ha_lo, hlogX]
      have hsub_le : Real.log (c_pt (k + 1) : ℝ) / Real.log (c_pt k : ℝ) - 1 ≤
          ((1 / 480 : ℝ) * Real.log X + 1) / (a_pt k * Real.log X - 1) := by
        rw [div_sub_one hlog_ck_pos.ne']
        exact div_le_div₀ (by positivity) hnum hden_pos h2
      have hden_cmp : ((1 / 480 : ℝ) * Real.log X + 1) / (a_pt k * Real.log X - 1) ≤
          (1 / 480 : ℝ) / a_pt k + 20 / Real.log X := by
        have ha_pos : 0 < a_pt k := by linarith
        have h1' : ((1 / 480 : ℝ) * Real.log X + 1) / (a_pt k * Real.log X - 1) - (1 / 480 : ℝ) / a_pt k =
            (a_pt k + 1 / 480) / (a_pt k * (a_pt k * Real.log X - 1)) := by
          rw [div_sub_div _ _ hden_pos.ne' ha_pos.ne',
            div_eq_div_iff (mul_ne_zero hden_pos.ne' ha_pos.ne') (mul_ne_zero ha_pos.ne' hden_pos.ne')]
          ring
        have h2' : (a_pt k + 1 / 480) / (a_pt k * (a_pt k * Real.log X - 1)) ≤ 20 / Real.log X := by
          rw [div_le_div_iff₀ (mul_pos ha_pos hden_pos) hlogX_pos]
          have ha_sq : (1 / 64 : ℝ) ≤ a_pt k * a_pt k := by nlinarith only [ha_lo]
          have hmul_sq : (20 / 64 : ℝ) * Real.log X ≤ 20 * (a_pt k * a_pt k) * Real.log X := by
            nlinarith only [ha_sq, hlogX_pos]
          nlinarith only [ha_lo, ha_k_hi, hlogX, hmul_sq]
        linarith only [h1', h2']
      linarith only [hlog_sub, hsub_le, hden_cmp]
    have hcoeff_ub : (1 + δ) * Real.log (2 - 3 * a_pt k) / (1 - a_pt k) + δ / 4 ≤ 2 := by
      have hlog1 : Real.log (2 - 3 * a_pt k) ≤ 5 / 8 :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hdiv : Real.log (2 - 3 * a_pt k) / (1 - a_pt k) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      have hmul : (1 + δ) * Real.log (2 - 3 * a_pt k) / (1 - a_pt k) ≤ 1 + δ := by
        rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (mul_one _)
      linarith
    have hcoeff_nn : 0 ≤ (1 + δ) * Real.log (2 - 3 * a_pt k) / (1 - a_pt k) + δ / 4 := by
      have : 0 ≤ Real.log (2 - 3 * a_pt k) := Real.log_nonneg (by linarith)
      have : 0 < 1 - a_pt k := by linarith
      positivity
    have herr1 : (δ / 4) * ((1 / 480 : ℝ) / a_pt k) + 2 * (20 / Real.log X + C_mert / Real.log (c_pt k : ℝ)) ≤
        δ / 100 := by
      have h1 : (δ / 4) * ((1 / 480 : ℝ) / a_pt k) ≤ δ / 240 := by
        have ha : (1 / 480 : ℝ) / a_pt k ≤ 1 / 60 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        have := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ δ / 4)
        linarith
      have h2 : C_mert / Real.log (c_pt k : ℝ) ≤ 10 * C_mert / Real.log X := by
        have := div_le_div_of_nonneg_left hCm.le (by positivity) hlog_ck_ge
        linarith [show C_mert / ((1 / 10 : ℝ) * Real.log X) = 10 * C_mert / Real.log X by ring]
      have h3 : 10 ^ 6 * (C_mert + 1) / δ ≤ Real.log X := (le_max_right _ _).trans hlogX_max
      have h3' := (div_le_iff₀ hδ).mp h3
      have h4 : 2 * (20 / Real.log X + 10 * C_mert / Real.log X) ≤ δ / 200 := by
        rw [show 2 * (20 / Real.log X + 10 * C_mert / Real.log X) = (40 + 20 * C_mert) / Real.log X by ring,
          div_le_div_iff₀ hlogX_pos (by norm_num)]
        nlinarith only [h3', hCm, hδ]
      linarith
    calc ∑ p₁ ∈ (Finset.Ioc (c_pt k) (c_pt (k + 1))).filter Nat.Prime,
            (1 / (p₁ : ℝ)) * ((1 + δ) * Real.log (2 - 3 * (Real.log (p₁ : ℝ) / Real.log X)) /
              (1 - Real.log (p₁ : ℝ) / Real.log X) + δ / 4)
        ≤ ∑ p₁ ∈ (Finset.Ioc (c_pt k) (c_pt (k + 1))).filter Nat.Prime,
            ((1 + δ) * Real.log (2 - 3 * a_pt k) / (1 - a_pt k) + δ / 4) * (1 / ((p₁ : ℝ) - 1)) :=
          Finset.sum_le_sum hpt1
      _ = ((1 + δ) * Real.log (2 - 3 * a_pt k) / (1 - a_pt k) + δ / 4) *
            ∑ p₁ ∈ (Finset.Ioc (c_pt k) (c_pt (k + 1))).filter Nat.Prime, (1 : ℝ) / ((p₁ : ℝ) - 1) := by
          rw [← Finset.mul_sum]
      _ ≤ ((1 + δ) * Real.log (2 - 3 * a_pt k) / (1 - a_pt k) + δ / 4) *
            ((1 / 480 : ℝ) / a_pt k + (20 / Real.log X + C_mert / Real.log (c_pt k : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith [hm, hlog_rat]) hcoeff_nn
      _ ≤ ((1 + δ) * Real.log (2 - 3 * a_pt k) / (1 - a_pt k)) * ((1 / 480 : ℝ) / a_pt k) +
            (δ / 4) * ((1 / 480 : ℝ) / a_pt k) +
            2 * (20 / Real.log X + C_mert / Real.log (c_pt k : ℝ)) := by
          have herr_nn : 0 ≤ 20 / Real.log X + C_mert / Real.log (c_pt k : ℝ) := by positivity
          nlinarith only [hcoeff_ub, herr_nn]
      _ ≤ (1 + δ) * ((1 / 480 : ℝ) * (Real.log (2 - 3 * a_pt k) / (a_pt k * (1 - a_pt k)))) + δ / 100 := by
          have hrew : ((1 + δ) * Real.log (2 - 3 * a_pt k) / (1 - a_pt k)) * ((1 / 480 : ℝ) / a_pt k) =
              (1 + δ) * ((1 / 480 : ℝ) * (Real.log (2 - 3 * a_pt k) / (a_pt k * (1 - a_pt k)))) := by
            field_simp [show a_pt k ≠ 0 by linarith, show 1 - a_pt k ≠ 0 by linarith]
          linarith only [hrew, herr1]
  calc _ ≤ ∑ p₁ ∈ ((Finset.range K).biUnion fun k ↦
          (Finset.Ioc (c_pt k) (c_pt (k + 1))).filter Nat.Prime),
          (1 / (p₁ : ℝ)) * ((1 + δ) * Real.log (2 - 3 * (Real.log (p₁ : ℝ) / Real.log X)) /
            (1 - Real.log (p₁ : ℝ) / Real.log X) + δ / 4) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov1 fun p hp _ ↦ hterm_nn p hp
    _ ≤ ∑ k ∈ Finset.range K, ∑ p₁ ∈ (Finset.Ioc (c_pt k) (c_pt (k + 1))).filter Nat.Prime,
          (1 / (p₁ : ℝ)) * ((1 + δ) * Real.log (2 - 3 * (Real.log (p₁ : ℝ) / Real.log X)) /
            (1 - Real.log (p₁ : ℝ) / Real.log X) + δ / 4) :=
        sum_biUnion_le_sum hterm_nn
    _ ≤ ∑ k ∈ Finset.range K,
          ((1 + δ) * ((1 / 480 : ℝ) * (Real.log (2 - 3 * a_pt k) / (a_pt k * (1 - a_pt k)))) + δ / 100) :=
        Finset.sum_le_sum hbucket1
    _ = (1 + δ) * (∑ k ∈ Finset.range K,
          (1 / 480 : ℝ) * (Real.log (2 - 3 * a_pt k) / (a_pt k * (1 - a_pt k)))) + δ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, hK]
        push_cast; ring
    _ ≤ (1 + δ) * (3684 / 10000) + δ := by
        subst hK
        exact add_le_add (mul_le_mul_of_nonneg_left chen_I3_riemann_upper (by positivity : 0 ≤ 1 + δ)) le_rfl

/-- Elementary upper bound on the size of `chenTripleSet ⌊X^(1/8)⌋₊ ⌊X^(1/3)⌋₊ ⌊(X - 1)/2⌋₊`:
for every `ε > 0`, eventually `((chenTripleSet ...).card : ℝ) ≤ (3684 / 10000 + ε) * X / (2 * log X)`. -/
theorem chenTripleSet_card_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop,
      let z₀ := ⌊X ^ (1 / 8 : ℝ)⌋₊
      let y₀ := ⌊X ^ (1 / 3 : ℝ)⌋₊
      let N := ⌊(X - 1) / 2⌋₊
      ((chenTripleSet z₀ y₀ N).card : ℝ) ≤ (3684 / 10000 + ε) * (X / (2 * Real.log X)) := by
  obtain ⟨C_mert, hCm, hMert⟩ := exists_sum_Ioc_inv_pred_prime_mertens
  set δ : ℝ := min (ε / 16) (1 / 16)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le : δ ≤ 1 / 16 := min_le_right _ _
  have hδ_eps : δ ≤ ε / 16 := min_le_left _ _
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp (primeCounting_eventually_le_mul_div_log hδ)
  filter_upwards [eventually_ge_atTop (Real.exp (max 64 (10 ^ 6 * (C_mert + 1) / δ))),
    eventually_ge_atTop ((max Y₀ 2) ^ (3 : ℝ)),
    chen_p2_sum_upper hCm hδ hMert] with X hXexp hXY₀ hp2_all
  intro z₀ y₀ N
  have hlogX_max : max 64 (10 ^ 6 * (C_mert + 1) / δ) ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hXexp
  have hlogX : 64 ≤ Real.log X := (le_max_left _ _).trans hlogX_max
  have hlogX_pos : 0 < Real.log X := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXexp
  have hX1 : 1 ≤ X := le_trans (Real.one_le_exp (by positivity)) hXexp
  have hY₀_le : Y₀ ≤ X ^ (1 / 3 : ℝ) := by
    have h1 : max Y₀ 2 ≤ X ^ (1 / 3 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hXY₀ (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at this
    exact (le_max_left _ _).trans h1
  have hN_le : (N : ℝ) ≤ X / 2 := (Nat.floor_le (by linarith)).trans (by linarith)
  let P₁_set := (Finset.Ioc z₀ y₀).filter Nat.Prime
  let P₂_set (p₁ : ℕ) := (Finset.Ioc y₀ ⌊Real.sqrt ((N : ℝ) / (p₁ : ℝ))⌋₊).filter Nat.Prime
  let T_all := P₁_set.sigma fun p₁ ↦ (P₂_set p₁).sigma fun p₂ ↦
    (Finset.Icc 1 (N / (p₁ * p₂))).filter Nat.Prime
  have hcard_le_T : (chenTripleSet z₀ y₀ N).card ≤ T_all.card := by
    let φ : ℕ → Σ _p₁ : ℕ, Σ _p₂ : ℕ, ℕ := fun n ↦
      if h : IsChenTriple z₀ y₀ n then
        let p₁ := Classical.choose h
        let p₂ := Classical.choose (Classical.choose_spec h)
        let p₃ := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
        ⟨p₁, ⟨p₂, p₃⟩⟩
      else ⟨0, ⟨0, 0⟩⟩
    have hmaps : ∀ n ∈ chenTripleSet z₀ y₀ N, φ n ∈ T_all := fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnI, htr⟩
      have hnN : n ≤ N := (Finset.mem_Icc.mp hnI).2
      dsimp only [φ]; simp only [htr, ↓reduceDIte]
      set p₁ := Classical.choose htr
      set p₂ := Classical.choose (Classical.choose_spec htr)
      set p₃ := Classical.choose (Classical.choose_spec (Classical.choose_spec htr))
      have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec htr))
      rcases hs with ⟨hp₁, hp₂, hp₃, h1, h2, h3, h4, hne⟩
      have hp₂_sq : (p₂ : ℝ) ≤ Real.sqrt ((N : ℝ) / (p₁ : ℝ)) := by
        rw [Real.le_sqrt (Nat.cast_nonneg p₂) (by positivity), le_div_iff₀ (Nat.cast_pos.mpr hp₁.pos)]
        have hnat : p₂ * p₂ * p₁ ≤ N :=
          calc p₂ * p₂ * p₁ = p₁ * (p₂ * p₂) := by ring
            _ ≤ p₁ * (p₂ * p₃) := Nat.mul_le_mul_left p₁ (Nat.mul_le_mul_left p₂ h4.le)
            _ = p₁ * p₂ * p₃ := by ring
            _ ≤ N := hne ▸ hnN
        exact_mod_cast (by linarith : p₂ ^ 2 * p₁ ≤ N)
      have hp₃_le : p₃ ≤ N / (p₁ * p₂) :=
        (Nat.le_div_iff_mul_le (Nat.mul_pos hp₁.pos hp₂.pos)).mpr (by rw [mul_comm, ← hne]; exact hnN)
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2⟩, hp₁⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h3, Nat.le_floor hp₂_sq⟩, hp₂⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp₃.one_le, hp₃_le⟩, hp₃⟩⟩⟩
    have hprod_eq : ∀ n, IsChenTriple z₀ y₀ n → (φ n).1 * (φ n).2.1 * (φ n).2.2 = n := fun n htr ↦ by
      dsimp only [φ]; simp only [htr, ↓reduceDIte]
      exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec htr))).2.2.2.2.2.2.2.symm
    have hinj : Set.InjOn φ (chenTripleSet z₀ y₀ N : Set ℕ) := fun a ha b hb hab ↦ by
      have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      rw [← hprod_eq a ha', ← hprod_eq b hb', hab]
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩; exact hmaps n hn
  have hT_bound : (T_all.card : ℝ) ≤
      (1 + 2 * δ) * (X / (2 * Real.log X)) *
        ∑ p₁ ∈ P₁_set, (1 / (p₁ : ℝ)) *
          ((1 + δ) * Real.log (2 - 3 * (Real.log (p₁ : ℝ) / Real.log X)) /
            (1 - Real.log (p₁ : ℝ) / Real.log X) + δ / 4) := by
    have hT_eq : (T_all.card : ℝ) =
        ∑ p₁ ∈ P₁_set, ∑ p₂ ∈ P₂_set p₁, (((Finset.Icc 1 (N / (p₁ * p₂))).filter Nat.Prime).card : ℝ) := by
      dsimp only [T_all]
      rw [Finset.card_sigma, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [Finset.card_sigma, Nat.cast_sum]
    rw [hT_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun p₁ hp₁ ↦ ?_
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁I, hp₁P⟩
    rcases Finset.mem_Ioc.mp hp₁I with ⟨hp₁_lo, hp₁_hi⟩
    have hp₁_gt : X ^ (1 / 8 : ℝ) < (p₁ : ℝ) := (Nat.floor_lt (by positivity)).mp hp₁_lo
    have hp₁_le : (p₁ : ℝ) ≤ X ^ (1 / 3 : ℝ) := (Nat.cast_le.mpr hp₁_hi).trans (Nat.floor_le (by positivity))
    set α : ℝ := Real.log (p₁ : ℝ) / Real.log X
    have hinner_p₂ : ∀ p₂ ∈ P₂_set p₁,
        (((Finset.Icc 1 (N / (p₁ * p₂))).filter Nat.Prime).card : ℝ) ≤
          (1 + 2 * δ) * (X / (2 * Real.log X)) *
            ((1 / (p₁ : ℝ)) * (1 / ((p₂ : ℝ) * (1 - α - Real.log (p₂ : ℝ) / Real.log X)))) := fun p₂ hp₂ ↦ by
      rcases Finset.mem_filter.mp hp₂ with ⟨hp₂I, hp₂P⟩
      rcases Finset.mem_Ioc.mp hp₂I with ⟨hp₂_lo, hp₂_hi⟩
      have hp₂_gt : X ^ (1 / 3 : ℝ) < (p₂ : ℝ) := (Nat.floor_lt (by positivity)).mp hp₂_lo
      have hp₂_le_sq : (p₂ : ℝ) ≤ Real.sqrt ((N : ℝ) / (p₁ : ℝ)) :=
        (Nat.cast_le.mpr hp₂_hi).trans (Nat.floor_le (Real.sqrt_nonneg _))
      have hp₂_le_N : (p₂ : ℝ) ≤ (N : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ)) := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg p₂) hp₂_le_sq 2
        rw [Real.sq_sqrt (by positivity), le_div_iff₀ (Nat.cast_pos.mpr hp₁P.pos)] at h1
        rw [le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hp₁P.pos) (Nat.cast_pos.mpr hp₂P.pos))]
        nlinarith only [h1]
      set w : ℝ := (N : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ))
      have hw_ge_X3 : X ^ (1 / 3 : ℝ) ≤ w := hp₂_gt.le.trans hp₂_le_N
      have hw_Y₀ : Y₀ ≤ w := hY₀_le.trans hw_ge_X3
      have hw_le_X : w ≤ X / (2 * (p₁ : ℝ) * (p₂ : ℝ)) := by
        dsimp only [w]
        have := div_le_div_of_nonneg_right hN_le (mul_nonneg (Nat.cast_nonneg p₁) (Nat.cast_nonneg p₂))
        linarith [show (X / 2) / ((p₁ : ℝ) * (p₂ : ℝ)) = X / (2 * (p₁ : ℝ) * (p₂ : ℝ)) by ring]
      have hfloor_eq : ⌊w⌋₊ = N / (p₁ * p₂) := by
        dsimp only [w]
        have hd_pos : 0 < p₁ * p₂ := Nat.mul_pos hp₁P.pos hp₂P.pos
        have hd_r : (0 : ℝ) < (p₁ : ℝ) * (p₂ : ℝ) := by exact_mod_cast hd_pos
        rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ hd_r, div_lt_iff₀ hd_r]
        exact ⟨by exact_mod_cast Nat.div_mul_le_self N (p₁ * p₂),
          by exact_mod_cast (by have := Nat.lt_div_mul_add hd_pos (a := N); nlinarith : N < (N / (p₁ * p₂) + 1) * (p₁ * p₂))⟩
      have hpnt := hY₀ w hw_Y₀
      rw [hfloor_eq] at hpnt
      have hp₁_pos : (0 : ℝ) < p₁ := Nat.cast_pos.mpr hp₁P.pos
      have hp₂_pos : (0 : ℝ) < p₂ := Nat.cast_pos.mpr hp₂P.pos
      have hlogw_ge3 : (1 / 3 : ℝ) * Real.log X ≤ Real.log w := by
        have h := Real.log_le_log (by positivity) hw_ge_X3
        rwa [Real.log_rpow hX_pos] at h
      have hlogw_ge : (1 - α - Real.log (p₂ : ℝ) / Real.log X) * Real.log X - 2 ≤ Real.log w := by
        have hN_ge : X / 4 ≤ (N : ℝ) := by
          have h1 : (16 : ℝ) ≤ X := by
            have : Real.exp 64 ≤ X := (Real.exp_le_exp.mpr (le_max_left _ _)).trans hXexp
            have h24 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 4
            rw [← Real.exp_nat_mul] at h24; norm_num at h24
            linarith [Real.exp_le_exp.mpr (by norm_num : (4 : ℝ) ≤ 64)]
          linarith [Nat.lt_floor_add_one ((X - 1) / 2)]
        have hdiv_ge : (X / 4) / ((p₁ : ℝ) * (p₂ : ℝ)) ≤ w :=
          div_le_div_of_nonneg_right hN_ge (by positivity)
        have h1 := Real.log_le_log (by positivity) hdiv_ge
        rw [Real.log_div (by positivity) (by positivity), Real.log_div hX_pos.ne' (by norm_num),
          Real.log_mul hp₁_pos.ne' hp₂_pos.ne'] at h1
        have hlog4 : Real.log 4 ≤ 2 := by
          have : (4 : ℝ) ≤ Real.exp 2 := by
            have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
            rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
          simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
        have hrew : (1 - α - Real.log (p₂ : ℝ) / Real.log X) * Real.log X =
            Real.log X - Real.log (p₁ : ℝ) - Real.log (p₂ : ℝ) := by
          dsimp [α]; field_simp [hlogX_pos.ne']
        linarith
      have hrem_pos : 0 < (1 - α - Real.log (p₂ : ℝ) / Real.log X) * Real.log X := by
        have h1 : Real.log (p₁ : ℝ) + Real.log (p₂ : ℝ) < Real.log X := by
          have : (p₁ : ℝ) * (p₂ : ℝ) < X := by
            have hle : (p₁ : ℝ) * (p₂ : ℝ) ≤ (N : ℝ) / (p₂ : ℝ) := by
              rw [le_div_iff₀ hp₂_pos]
              have := pow_le_pow_left₀ (Nat.cast_nonneg p₂) hp₂_le_sq 2
              rw [Real.sq_sqrt (by positivity), le_div_iff₀ hp₁_pos] at this
              nlinarith only [this]
            have h2 : (N : ℝ) / (p₂ : ℝ) ≤ X / 2 :=
              (div_le_self (Nat.cast_nonneg N) (by exact_mod_cast hp₂P.one_le)).trans hN_le
            linarith
          have h := Real.log_lt_log (mul_pos hp₁_pos hp₂_pos) this
          rwa [Real.log_mul hp₁_pos.ne' hp₂_pos.ne'] at h
        have hrew : (1 - α - Real.log (p₂ : ℝ) / Real.log X) * Real.log X =
            Real.log X - (Real.log (p₁ : ℝ) + Real.log (p₂ : ℝ)) := by
          dsimp [α]; field_simp [hlogX_pos.ne']; ring
        linarith
      have hlog_ratio : (1 + δ) / Real.log w ≤
          (1 + 2 * δ) / ((1 - α - Real.log (p₂ : ℝ) / Real.log X) * Real.log X) := by
        rw [div_le_div_iff₀ (by linarith) hrem_pos]
        have hbig : 100 / δ ≤ Real.log X := by
          have h1 : 10 ^ 6 * (C_mert + 1) / δ ≤ Real.log X := (le_max_right _ _).trans hlogX_max
          have h2 : (100 : ℝ) ≤ 10 ^ 6 * (C_mert + 1) := by linarith
          exact (div_le_div_of_nonneg_right h2 hδ.le).trans h1
        have h2_le : 2 * (1 + 2 * δ) ≤ δ * Real.log w := by
          have h1 := (div_le_iff₀ hδ).mp hbig
          nlinarith only [h1, hlogw_ge3, hδ, hδ_le]
        nlinarith only [hlogw_ge, h2_le, hδ, hlogw_ge3]
      have hrem_ne : 1 - α - Real.log (p₂ : ℝ) / Real.log X ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hrem_pos; exact lt_irrefl _ hrem_pos
      calc (((Finset.Icc 1 (N / (p₁ * p₂))).filter Nat.Prime).card : ℝ)
          ≤ ((1 + δ) / Real.log w) * w := by linarith [hpnt, show (1 + δ) * w / Real.log w = (1 + δ) / Real.log w * w by ring]
        _ ≤ ((1 + 2 * δ) / ((1 - α - Real.log (p₂ : ℝ) / Real.log X) * Real.log X)) *
              (X / (2 * (p₁ : ℝ) * (p₂ : ℝ))) :=
            mul_le_mul hlog_ratio hw_le_X (by positivity) (div_nonneg (by positivity) hrem_pos.le)
        _ = (1 + 2 * δ) * (X / (2 * Real.log X)) *
              ((1 / (p₁ : ℝ)) * (1 / ((p₂ : ℝ) * (1 - α - Real.log (p₂ : ℝ) / Real.log X)))) := by
            field_simp [hlogX_pos.ne', hp₁_pos.ne', hp₂_pos.ne', hrem_ne]
    calc ∑ p₂ ∈ P₂_set p₁, (((Finset.Icc 1 (N / (p₁ * p₂))).filter Nat.Prime).card : ℝ)
        ≤ ∑ p₂ ∈ P₂_set p₁, (1 + 2 * δ) * (X / (2 * Real.log X)) *
            ((1 / (p₁ : ℝ)) * (1 / ((p₂ : ℝ) * (1 - α - Real.log (p₂ : ℝ) / Real.log X)))) :=
          Finset.sum_le_sum hinner_p₂
      _ = (1 + 2 * δ) * (X / (2 * Real.log X)) * (1 / (p₁ : ℝ)) *
            ∑ p₂ ∈ P₂_set p₁, (1 / ((p₂ : ℝ) * (1 - α - Real.log (p₂ : ℝ) / Real.log X))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (1 + 2 * δ) * (X / (2 * Real.log X)) * (1 / (p₁ : ℝ)) *
            ((1 + δ) * Real.log (2 - 3 * α) / (1 - α) + δ / 4) :=
          mul_le_mul_of_nonneg_left (hp2_all p₁ hp₁_gt hp₁_le) (by positivity)
      _ = (1 + 2 * δ) * (X / (2 * Real.log X)) *
            ((1 / (p₁ : ℝ)) * ((1 + δ) * Real.log (2 - 3 * α) / (1 - α) + δ / 4)) := by ring
  have houter := chenTripleSet_outer_sum_upper hCm hδ hδ_le hlogX_max hX1 hMert
  have hfinal_const : (1 + 2 * δ) * ((1 + δ) * (3684 / 10000) + δ) ≤ 3684 / 10000 + ε := by
    nlinarith only [hδ, hδ_le, hδ_eps]
  calc ((chenTripleSet z₀ y₀ N).card : ℝ)
      ≤ (T_all.card : ℝ) := Nat.cast_le.mpr hcard_le_T
    _ ≤ (1 + 2 * δ) * (X / (2 * Real.log X)) * ((1 + δ) * (3684 / 10000) + δ) :=
        hT_bound.trans (mul_le_mul_of_nonneg_left houter (by positivity))
    _ = ((1 + 2 * δ) * ((1 + δ) * (3684 / 10000) + δ)) * (X / (2 * Real.log X)) := by ring
    _ ≤ (3684 / 10000 + ε) * (X / (2 * Real.log X)) :=
        mul_le_mul_of_nonneg_right hfinal_const (by positivity)

/-! ### 5. Chen Term-3 Switching Upper Bound via `LinearSieve.exists_linear_sieve_upper` -/

/-- CRT characterization for odd `d`: `m % 4 = 3 ∧ d ∣ 2 * m + 1` is equivalent to a single
reduced residue class modulo `4 * d`. -/
lemma exists_crt_mod_four_mul_odd {d : ℕ} (hd_odd : Odd d) :
    ∃ a : ℕ, a.Coprime (4 * d) ∧
      ∀ m : ℕ, (m % 4 = 3 ∧ d ∣ 2 * m + 1) ↔ m % (4 * d) = a % (4 * d) := by
  have hd_pos : 0 < d := by rcases hd_odd with ⟨k, rfl⟩; omega
  have h2_cop_d : Nat.Coprime 2 d := by
    rcases hd_odd with ⟨k, rfl⟩
    rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec]; norm_num
  have h4_cop_d : Nat.Coprime 4 d := by
    have : (4 : ℕ) = 2 * 2 := by norm_num
    rw [this]; exact h2_cop_d.mul_left h2_cop_d
  -- Find `b` with `2 * b ≡ -1 (mod d)`, i.e. `b = (d - 1) / 2`!
  rcases hd_odd with ⟨k, rfl⟩
  have hb_eq : 2 * k + 1 = 2 * k + 1 := rfl
  let c := Nat.chineseRemainder h4_cop_d 3 k
  have hc4 : c.1 % 4 = 3 := by
    have := c.2.1; simpa [Nat.ModEq] using this
  have hcd : c.1 % (2 * k + 1) = k % (2 * k + 1) := c.2.2
  have hcop4 : c.1.Coprime 4 := by
    have h1 : Nat.Coprime (c.1 % 4) 4 := by rw [hc4]; decide
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]; exact h1
  have hcopd : c.1.Coprime (2 * k + 1) := by
    have hk_cop : k.Coprime (2 * k + 1) := by
      have : Nat.gcd k (2 * k + 1) = Nat.gcd k 1 := by
        have h := Nat.gcd_add_mul_right_right k 1 (2 * k)
        -- Simpler: use Bezout via `Nat.coprime_of_dvd'`
        rw [Nat.gcd_one_right]
        exact (Nat.coprime_iff_gcd_eq_one.mp (Nat.coprime_of_dvd' fun p hp hpk hp2 ↦ by
          have : p ∣ 2 * k := dvd_mul_of_dvd_right hpk 2
          have : p ∣ (2 * k + 1) - 2 * k := Nat.dvd_sub hp2 this
          simpa using this))
      rw [Nat.Coprime, this, Nat.gcd_one_right]
    have h1 : (c.1 % (2 * k + 1)).Coprime (2 * k + 1) := by
      rw [hcd, Nat.Coprime, ← Nat.gcd_rec]; exact hk_cop.symm
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]; exact h1
  refine ⟨c.1, hcop4.mul_right hcopd, fun m ↦ ?_⟩
  have hdvd_iff : (2 * k + 1) ∣ 2 * m + 1 ↔ m % (2 * k + 1) = k % (2 * k + 1) := by
    constructor
    · intro h
      have h2m : 2 * m ≡ 2 * k [MOD 2 * k + 1] := by
        rw [Nat.ModEq]
        rcases h with ⟨t, ht⟩
        have ht1 : 1 ≤ t := by
          rcases Nat.eq_zero_or_pos t with rfl | ht0
          · simp at ht
          · exact ht0
        have h2m' : 2 * m = (2 * k + 1) * (t - 1) + 2 * k := by zify [ht1]; linarith
        rw [h2m', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      exact Nat.ModEq.cancel_left_of_coprime h2_cop_d.symm h2m
    · intro h
      have hmod : m ≡ k [MOD 2 * k + 1] := h
      have h2m : 2 * m + 1 ≡ 2 * k + 1 [MOD 2 * k + 1] := (hmod.mul_left 2).add_right 1
      rw [Nat.ModEq, Nat.mod_self] at h2m
      exact Nat.dvd_of_mod_eq_zero h2m
  have h1 : (m % 4 = 3) ↔ (m ≡ c.1 [MOD 4]) := by rw [Nat.ModEq, hc4]
  have h2 : (m % (2 * k + 1) = k % (2 * k + 1)) ↔ (m ≡ c.1 [MOD 2 * k + 1]) := by rw [Nat.ModEq, hcd]
  rw [hdvd_iff, h1, h2]
  exact Nat.modEq_and_modEq_iff_modEq_mul h4_cop_d

/-- Finite sieve-and-discrepancy decomposition for Term 3:
separates primes `2 * m + 1 ≤ R` from primes `> R` and splits the upper-bound linear sieve sum
into the main term `(|B_3| / 2) * ∑ w d / φ(d)` plus the summed `chenTripleDiscrepancy`. -/
private lemma chen_term3_sieve_decompose {z₀ y₀ N R Q : ℕ} {D : ℝ} {w : ℕ → ℝ}
    (hw_abs : ∀ d : ℕ, |w d| ≤ 1)
    (hw_le_D : ∀ d : ℕ, D ≤ (d : ℝ) → w d = 0)
    (hw_moeb : ∀ m : ℕ, (if m.Coprime (oddProd R) then (1 : ℝ) else 0) ≤
      ∑ d ∈ (Nat.gcd m (oddProd R)).divisors, w d)
    (h4D_le_Q : 4 * D ≤ (Q : ℝ) + 1) :
    (((chenTripleSet z₀ y₀ N).filter fun m ↦ m % 4 = 3 ∧ (2 * m + 1).Prime).card : ℝ) ≤
      (R : ℝ) +
      (((chenTripleSet z₀ y₀ N).card : ℝ) / 2) *
        (∑ d ∈ (oddProd R).divisors, w d * (1 / (d.totient : ℝ))) +
      ∑ q ∈ Finset.Icc 1 Q, chenTripleDiscrepancy z₀ y₀ N q := by
  let Target := (chenTripleSet z₀ y₀ N).filter fun m ↦ m % 4 = 3 ∧ (2 * m + 1).Prime
  let Small := Target.filter fun m ↦ 2 * m + 1 ≤ R
  let Big := Target.filter fun m ↦ R < 2 * m + 1
  have hcard_split : (Target.card : ℝ) = (Small.card : ℝ) + (Big.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := Target) (p := fun m ↦ 2 * m + 1 ≤ R)
    have hBig : Target.filter (fun m ↦ ¬ 2 * m + 1 ≤ R) = Big := by
      ext m; simp [Big]
    rw [hBig] at h; exact_mod_cast h.symm
  have hSmall_le : (Small.card : ℝ) ≤ (R : ℝ) := by
    have hsub : Small ⊆ Finset.Icc 1 R := fun m hm ↦ by
      have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1).1
      have hm2 := (Finset.mem_filter.mp hm).2
      exact Finset.mem_Icc.mpr ⟨hm1, by omega⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  have hBig_le : (Big.card : ℝ) ≤
      ∑ d ∈ (oddProd R).divisors,
        w d * (((chenTripleSet z₀ y₀ N).filter fun m ↦ m % 4 = 3 ∧ d ∣ 2 * m + 1).card : ℝ) := by
    have hpt : ∀ m ∈ (chenTripleSet z₀ y₀ N).filter (fun m ↦ m % 4 = 3),
        (if R < 2 * m + 1 ∧ (2 * m + 1).Prime then (1 : ℝ) else 0) ≤
          ∑ d ∈ (Nat.gcd (2 * m + 1) (oddProd R)).divisors, w d := fun m _ ↦ by
      by_cases hpr : R < 2 * m + 1 ∧ (2 * m + 1).Prime
      · simp only [hpr, and_self, ↓reduceIte]
        have hcop : Nat.Coprime (2 * m + 1) (oddProd R) := by
          refine hpr.2.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
          have hmem : (2 * m + 1) ∈ (oddProd R).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hpr.2, hdvd, (oddProd_pos R).ne'⟩
          have := (mem_primeFactors_oddProd.mp hmem).2.2
          omega
        have h1 : (if Nat.Coprime (2 * m + 1) (oddProd R) then (1 : ℝ) else 0) = 1 := by
          split_ifs; rfl
        exact h1 ▸ hw_moeb (2 * m + 1)
      · simp only [hpr, ↓reduceIte]
        have h0 : (0 : ℝ) ≤ if Nat.Coprime (2 * m + 1) (oddProd R) then 1 else 0 := by split_ifs <;> norm_num
        exact h0.trans (hw_moeb (2 * m + 1))
    have hBig_sum : (Big.card : ℝ) =
        ∑ m ∈ (chenTripleSet z₀ y₀ N).filter (fun m ↦ m % 4 = 3),
          if R < 2 * m + 1 ∧ (2 * m + 1).Prime then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext m; simp only [Big, Target, Finset.mem_filter]; tauto
    have hswap : (∑ m ∈ (chenTripleSet z₀ y₀ N).filter (fun m ↦ m % 4 = 3),
          ∑ d ∈ (Nat.gcd (2 * m + 1) (oddProd R)).divisors, w d) =
        ∑ d ∈ (oddProd R).divisors,
          w d * (((chenTripleSet z₀ y₀ N).filter fun m ↦ m % 4 = 3 ∧ d ∣ 2 * m + 1).card : ℝ) := by
      have h1 : ∀ m ∈ (chenTripleSet z₀ y₀ N).filter (fun m ↦ m % 4 = 3),
          (∑ d ∈ (Nat.gcd (2 * m + 1) (oddProd R)).divisors, w d) =
            ∑ d ∈ (oddProd R).divisors, if d ∣ 2 * m + 1 then w d else 0 := fun m _ ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨hd1, hd2⟩, _⟩; exact ⟨⟨hd2, (oddProd_pos R).ne'⟩, hd1⟩
        · rintro ⟨⟨hd2, _⟩, hd1⟩
          exact ⟨⟨hd1, hd2⟩, (Nat.gcd_pos_of_pos_right _ (oddProd_pos R)).ne'⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hfeq : ((chenTripleSet z₀ y₀ N).filter (fun m ↦ m % 4 = 3)).filter
          (fun m ↦ d ∣ 2 * m + 1) =
          (chenTripleSet z₀ y₀ N).filter (fun m ↦ m % 4 = 3 ∧ d ∣ 2 * m + 1) := by
        ext m; simp only [Finset.mem_filter]; tauto
      rw [hfeq]
    rw [hBig_sum, ← hswap]
    exact Finset.sum_le_sum hpt
  have hsieve_split :
      (∑ d ∈ (oddProd R).divisors,
        w d * (((chenTripleSet z₀ y₀ N).filter fun m ↦ m % 4 = 3 ∧ d ∣ 2 * m + 1).card : ℝ)) ≤
      (((chenTripleSet z₀ y₀ N).card : ℝ) / 2) * (∑ d ∈ (oddProd R).divisors, w d * (1 / (d.totient : ℝ))) +
      ∑ q ∈ Finset.Icc 1 Q, chenTripleDiscrepancy z₀ y₀ N q := by
    have hper : ∀ d ∈ (oddProd R).divisors,
        w d * (((chenTripleSet z₀ y₀ N).filter fun m ↦ m % 4 = 3 ∧ d ∣ 2 * m + 1).card : ℝ) -
        w d * ((((chenTripleSet z₀ y₀ N).card : ℝ) / 2) * (1 / (d.totient : ℝ))) ≤
        if (d : ℝ) < D then chenTripleDiscrepancy z₀ y₀ N (4 * d) else 0 := fun d hd ↦ by
      by_cases hdD : (d : ℝ) < D
      · simp only [hdD, ↓reduceIte]
        have hd_dvd : d ∣ oddProd R := Nat.dvd_of_mem_divisors hd
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hd_odd : Odd d := by
          have h2ndvd : ¬ 2 ∣ oddProd R := by
            have := siftProd_coprime 2 R
            exact fun h ↦ by have := Nat.eq_one_of_dvd_coprimes this h dvd_rfl; omega
          exact Nat.odd_iff.mpr (by
            by_contra he; have h2d : 2 ∣ d := by omega
            exact h2ndvd (h2d.trans hd_dvd))
        obtain ⟨a, ha_cop, ha_iff⟩ := exists_crt_mod_four_mul_odd hd_odd
        have hcnt_eq : ((chenTripleSet z₀ y₀ N).filter fun m ↦ m % 4 = 3 ∧ d ∣ 2 * m + 1).card =
            chenTripleModCount z₀ y₀ N (4 * d) a := by
          dsimp only [chenTripleModCount]; congr 1; ext m; simp only [Finset.mem_filter, ha_iff]
        have h4d_tot : ((4 * d).totient : ℝ) = 2 * (d.totient : ℝ) := by
          have h4_cop : Nat.Coprime 4 d := by
            rcases hd_odd with ⟨k, rfl⟩
            have h2 : Nat.Coprime 2 (2 * k + 1) := by
              rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec]; norm_num
            simpa [show (4 : ℕ) = 2 * 2 by norm_num] using h2.mul_left h2
          rw [Nat.totient_mul h4_cop, show (4 : ℕ).totient = 2 by decide]; push_cast; ring
        rw [hcnt_eq, ← mul_sub]
        have hrew : (((chenTripleSet z₀ y₀ N).card : ℝ) / 2) * (1 / (d.totient : ℝ)) =
            ((chenTripleSet z₀ y₀ N).card : ℝ) / ((4 * d).totient : ℝ) := by
          rw [h4d_tot]; ring
        rw [hrew]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hw_abs d)).trans
          (abs_chenTripleModCount_sub_le_discrepancy (by omega) ha_cop)
      · simp only [hdD, ↓reduceIte, hw_le_D d (not_lt.mp hdD), zero_mul, sub_self, le_refl]
    have hdiff_le := Finset.sum_le_sum hper
    rw [Finset.sum_sub_distrib] at hdiff_le
    have hmain_eq : ∑ d ∈ (oddProd R).divisors,
          w d * ((((chenTripleSet z₀ y₀ N).card : ℝ) / 2) * (1 / (d.totient : ℝ))) =
        (((chenTripleSet z₀ y₀ N).card : ℝ) / 2) *
          ∑ d ∈ (oddProd R).divisors, w d * (1 / (d.totient : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrem_le : ∑ d ∈ (oddProd R).divisors,
          (if (d : ℝ) < D then chenTripleDiscrepancy z₀ y₀ N (4 * d) else 0) ≤
        ∑ q ∈ Finset.Icc 1 Q, chenTripleDiscrepancy z₀ y₀ N q := by
      rw [← Finset.sum_filter]
      let S : Finset ℕ := (oddProd R).divisors.filter fun d : ℕ ↦ (d : ℝ) < D
      have hinj : Set.InjOn (fun d : ℕ ↦ 4 * d) (S : Set ℕ) := fun a _ b _ h ↦ by dsimp at h; omega
      have hsub : S.image (fun d ↦ 4 * d) ⊆ Finset.Icc 1 Q := fun q hq ↦ by
        rcases Finset.mem_image.mp hq with ⟨d, hd, rfl⟩
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
        have hd_lt : (d : ℝ) < D := (Finset.mem_filter.mp hd).2
        have h4d_lt : (4 * d : ℕ) < Q + 1 := by
          have : ((4 * d : ℕ) : ℝ) < (Q : ℝ) + 1 := by push_cast; linarith
          exact_mod_cast this
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc ∑ d ∈ S, chenTripleDiscrepancy z₀ y₀ N (4 * d)
          = ∑ q ∈ S.image (fun d ↦ 4 * d), chenTripleDiscrepancy z₀ y₀ N q :=
            (Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)).symm
        _ ≤ ∑ q ∈ Finset.Icc 1 Q, chenTripleDiscrepancy z₀ y₀ N q :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ chenTripleDiscrepancy_nonneg _ _ _ _
    linarith
  dsimp only [Target] at hcard_split
  linarith

/-- **Chen Term-3 Switching Upper Bound**:
for every `ε > 0`, eventually for large `X`, the number of primes `q = 2 * m + 1 ≤ X`
with `q ≡ 7 (mod 8)` and `m ∈ chenTripleSet ⌊X^(1/8)⌋₊ ⌊X^(1/3)⌋₊ ⌊(X - 1)/2⌋₊` is at most
`(2 * A_bar * (3684 / 10000) + ε) * (cOdd / 4) * X / (Real.log X) ^ 2`. -/
theorem chen_term3_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop,
      let z₀ := ⌊X ^ (1 / 8 : ℝ)⌋₊
      let y₀ := ⌊X ^ (1 / 3 : ℝ)⌋₊
      let N := ⌊(X - 1) / 2⌋₊
      (((chenTripleSet z₀ y₀ N).filter fun m ↦ m % 4 = 3 ∧ (2 * m + 1).Prime).card : ℝ) ≤
        (2 * A_bar * (3684 / 10000) + ε) * (cOdd / 4) * X / (Real.log X) ^ 2 := by
  obtain ⟨C_err, hCerr, hUpper⟩ := exists_linear_sieve_upper
  obtain ⟨C_M, hCM, hMert⟩ := exists_oddDensity_mertens
  have hc := cOdd_pos
  have hA_pos : 0 < A_bar := by unfold A_bar; norm_num
  set δ : ℝ := min (1 / 2000 : ℝ) (ε / (100 * A_bar + 100))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_2000 : δ ≤ 1 / 2000 := min_le_left _ _
  have hδ_eps : δ ≤ ε / (100 * A_bar + 100) := min_le_right _ _
  have hbv := exists_chenTriple_bombieri_vinogradov (ε := δ / 2) (B := 3) (by positivity) (by norm_num)
  have hcard := chenTripleSet_card_upper (ε := δ) hδ
  filter_upwards [hbv, hcard,
    eventually_ge_atTop (Real.exp (max 64 (max (10 ^ 6 * (C_M + 1) / (cOdd * δ))
      ((10 ^ 5 * C_err / δ) ^ (10 : ℝ))))),
    eventually_ge_atTop ((16 : ℝ) ^ (2 / δ))] with X hbvX hcardX hXexp hX16
  intro z₀ y₀ N
  have hlogX_max : max 64 (max (10 ^ 6 * (C_M + 1) / (cOdd * δ)) ((10 ^ 5 * C_err / δ) ^ (10 : ℝ))) ≤
      Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hXexp
  have hlogX : 64 ≤ Real.log X := (le_max_left _ _).trans hlogX_max
  have hlogX_pos : 0 < Real.log X := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXexp
  have hX1 : 1 ≤ X := le_trans (Real.one_le_exp (by positivity)) hXexp
  set R : ℕ := ⌊X ^ (1 / 4 : ℝ)⌋₊
  set D : ℝ := X ^ (1 / 2 - δ)
  have hR_ge3 : 3 ≤ R := Nat.le_floor <| by
    have : Real.exp 16 ≤ X ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]; exact Real.exp_le_exp.mpr (by linarith)
    have h22 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
    rw [← Real.exp_nat_mul] at h22; norm_num at h22
    linarith [Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 16)]
  have hR_ge2 : 2 ≤ R := by omega
  have hR_r : X ^ (1 / 4 : ℝ) / 2 ≤ (R : ℝ) := by
    have h2 : (2 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]
      linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log X * (1 / 4))]
    linarith [Nat.lt_floor_add_one (X ^ (1 / 4 : ℝ))]
  have hR_le : (R : ℝ) ≤ X ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hD_ge2 : 2 ≤ D := by
    dsimp only [D]; rw [Real.rpow_def_of_pos hX_pos]
    have h1 : (1 : ℝ) ≤ Real.log X * (1 / 2 - δ) := by nlinarith only [hlogX, hδ, hδ_2000]
    linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr h1]
  have hlogD : Real.log D = (1 / 2 - δ) * Real.log X := by
    dsimp only [D]; rw [Real.log_rpow hX_pos]
  have hlogR_le : Real.log (R : ℝ) ≤ (1 / 4 : ℝ) * Real.log X := by
    have h := Real.log_le_log (by positivity) hR_le
    rwa [Real.log_rpow hX_pos] at h
  have hlogR_ge : (1 / 4 : ℝ) * Real.log X - 1 ≤ Real.log (R : ℝ) := by
    have h := Real.log_le_log (by positivity) hR_r
    rw [Real.log_div (by positivity) two_ne_zero, Real.log_rpow hX_pos] at h
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hlogR_pos : 0 < Real.log (R : ℝ) := by linarith
  set s₃ : ℝ := Real.log D / Real.log (R : ℝ)
  have hs3_ge : 1 ≤ s₃ := by
    dsimp only [s₃]; rw [le_div_iff₀ hlogR_pos, hlogD]; nlinarith only [hlogX, hδ, hδ_2000, hlogR_le]
  have hs3_le3 : s₃ ≤ 3 := by
    dsimp only [s₃]; rw [div_le_iff₀ hlogR_pos, hlogD]; nlinarith only [hlogX, hδ, hδ_2000, hlogR_ge]
  -- Invoke `exists_linear_sieve_upper` for `oddProd R` and `D`:
  obtain ⟨w, hw_abs, hw_not_dvd, hw_le_D, hw_moeb, hw_sum⟩ := hUpper R D hR_ge2 hD_ge2 hs3_ge
  -- Split the sieve sum into main term `(|B_3| / 2) * ∑ w d / φ(d)` and BV remainder:
  set Q : ℕ := ⌊X ^ (1 / 2 - δ / 2)⌋₊
  have h4D_le_Q : 4 * D ≤ (Q : ℝ) + 1 := by
    have h1 : 4 * X ^ (1 / 2 - δ) ≤ X ^ (1 / 2 - δ / 2) := by
      have h4 : (4 : ℝ) ≤ X ^ (δ / 2) := by
        have h16 := Real.rpow_le_rpow (by positivity) hX16 (by positivity : 0 ≤ δ / 2)
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16),
          show (2 / δ) * (δ / 2) = 1 by field_simp [hδ.ne'], Real.rpow_one] at h16
        linarith
      have := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hX_pos.le (1 / 2 - δ))
      rw [← Real.rpow_add hX_pos, show δ / 2 + (1 / 2 - δ) = 1 / 2 - δ / 2 by ring] at this
      exact this
    linarith [Nat.lt_floor_add_one (X ^ (1 / 2 - δ / 2))]
  have hdecomp := chen_term3_sieve_decompose (z₀ := z₀) (y₀ := y₀) (N := N) (R := R) (Q := Q)
    hw_abs hw_le_D hw_moeb h4D_le_Q
  -- Evaluate the main term `(Fbar s₃ + C_err hPlus s₃ / (log D)^(1/10)) * oddDensity R`:
  have hFbar_s3 : Fbar s₃ = A_bar / s₃ := Fbar_eq_A_bar_div hs3_le3
  have hhPlus_s3 : hPlus s₃ ≤ 4 := by
    have hm := hPlus_antitone (a := 1) (b := s₃) (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr hs3_ge) hs3_ge
    have h1 : hPlus 1 = 305 / 100 := by unfold hPlus; simp only [show (1 : ℝ) < 3 by norm_num, ↓reduceIte]; norm_num
    linarith
  have hV_ub : oddDensity R ≤ (cOdd / Real.log (R : ℝ)) * (1 + δ) := by
    have h1 : oddDensity R - cOdd / Real.log (R : ℝ) ≤ C_M / (Real.log (R : ℝ)) ^ 2 := by
      have h := (abs_le.mp (hMert (R : ℝ) (by exact_mod_cast hR_ge3))).2
      rwa [Nat.floor_natCast] at h
    have hbig : 10 ^ 6 * (C_M + 1) / (cOdd * δ) ≤ Real.log X :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hlogX_max)
    have h2 : C_M / (Real.log (R : ℝ)) ^ 2 ≤ δ * (cOdd / Real.log (R : ℝ)) := by
      have hlogR_big : (1 / 5 : ℝ) * Real.log X ≤ Real.log (R : ℝ) := by linarith
      rw [show δ * (cOdd / Real.log (R : ℝ)) = (δ * cOdd * Real.log (R : ℝ)) / (Real.log (R : ℝ)) ^ 2 by
        field_simp [hlogR_pos.ne']]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have hbig' := (div_le_iff₀ (mul_pos hc hδ)).mp hbig
      have hcd_pos : 0 < cOdd * δ := mul_pos hc hδ
      have h1 := mul_le_mul_of_nonneg_right hlogR_big hcd_pos.le
      linarith only [hbig', h1, hCM]
    linarith
  have hlogD10 : C_err * hPlus s₃ / (Real.log D) ^ (1 / 10 : ℝ) ≤ δ := by
    have hlogD_ge : (1 / 4 : ℝ) * Real.log X ≤ Real.log D := by
      rw [hlogD]; nlinarith only [hlogX, hδ, hδ_2000]
    have hbig : (10 ^ 5 * C_err / δ) ^ (10 : ℝ) ≤ Real.log X :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hlogX_max)
    have hpow : (10 ^ 5 * C_err / δ) / 4 ≤ (Real.log D) ^ (1 / 10 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hbig (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_mul (by positivity), show (10 : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at h1
      have h2 : ((1 / 4 : ℝ) * Real.log X) ^ (1 / 10 : ℝ) ≤ (Real.log D) ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hlogD_ge (by norm_num)
      rw [Real.mul_rpow (by norm_num) hlogX_pos.le] at h2
      have h14 : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / 10 : ℝ) := by
        have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) (by norm_num : (1 / 10 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at h
      have h3 := mul_le_mul_of_nonneg_right h14 (Real.rpow_nonneg hlogX_pos.le (1 / 10 : ℝ))
      have h4 : (1 / 4 : ℝ) * (10 ^ 5 * C_err / δ) ≤ (1 / 4 : ℝ) * (Real.log X) ^ (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
      linarith
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
    have h1 : 4 * C_err ≤ δ * ((10 ^ 5 * C_err / δ) / 4) := by
      field_simp [hδ.ne']; linarith
    have h2 : C_err * hPlus s₃ ≤ 4 * C_err := by nlinarith only [hCerr, hhPlus_s3]
    nlinarith only [h1, h2, hpow, hδ]
  have hsieve_val : (Fbar s₃ + C_err * hPlus s₃ / (Real.log D) ^ (1 / 10 : ℝ)) * oddDensity R ≤
      (2 * A_bar + (8 * A_bar + 10) * δ) * (cOdd / Real.log X) := by
    have hF_prod : (A_bar / s₃) * (cOdd / Real.log (R : ℝ)) =
        (2 * A_bar / (1 - 2 * δ)) * (cOdd / Real.log X) := by
      dsimp only [s₃]; rw [hlogD]
      field_simp [hlogR_pos.ne', hlogX_pos.ne', show (1 : ℝ) - 2 * δ ≠ 0 by linarith]
    have h1 : (A_bar / s₃ + δ) * ((cOdd / Real.log (R : ℝ)) * (1 + δ)) =
        ((2 * A_bar / (1 - 2 * δ)) * (1 + δ) + δ * (1 + δ) * (Real.log X / Real.log (R : ℝ))) *
          (cOdd / Real.log X) := by
      rw [add_mul, ← mul_assoc (A_bar / s₃), hF_prod]
      field_simp [hlogR_pos.ne', hlogX_pos.ne']
    have hrat_R : Real.log X / Real.log (R : ℝ) ≤ 5 := by
      rw [div_le_iff₀ hlogR_pos]; linarith
    have hcoeff : (2 * A_bar / (1 - 2 * δ)) * (1 + δ) + δ * (1 + δ) * (Real.log X / Real.log (R : ℝ)) ≤
        2 * A_bar + (8 * A_bar + 10) * δ := by
      have hA_term : (2 * A_bar / (1 - 2 * δ)) * (1 + δ) ≤ 2 * A_bar + 8 * A_bar * δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        have h1 : 2 * (1 + δ) ≤ (2 + 8 * δ) * (1 - 2 * δ) := by nlinarith only [hδ, hδ_2000]
        nlinarith only [h1, hA_pos]
      have hB_term : δ * (1 + δ) * (Real.log X / Real.log (R : ℝ)) ≤ 10 * δ := by
        have h1 : (1 + δ) * (Real.log X / Real.log (R : ℝ)) ≤ 10 := by
          nlinarith only [hδ, hδ_2000, hrat_R]
        nlinarith only [h1, hδ]
      linarith
    have hstep1 : (Fbar s₃ + C_err * hPlus s₃ / (Real.log D) ^ (1 / 10 : ℝ)) * oddDensity R ≤
        (A_bar / s₃ + δ) * ((cOdd / Real.log (R : ℝ)) * (1 + δ)) := by
      rw [hFbar_s3]
      exact mul_le_mul (add_le_add le_rfl hlogD10) hV_ub (oddDensity_pos R).le (by positivity)
    exact hstep1.trans (h1 ▸ mul_le_mul_of_nonneg_right hcoeff (by positivity))
  -- Combine main term + Small + BV remainder:
  have hmain_comb : (((chenTripleSet z₀ y₀ N).card : ℝ) / 2) *
        (∑ d ∈ (oddProd R).divisors, w d * (1 / (d.totient : ℝ))) ≤
      (2 * A_bar * (3684 / 10000) + ε / 2) * (cOdd / 4) * X / (Real.log X) ^ 2 := by
    have h1 : (((chenTripleSet z₀ y₀ N).card : ℝ) / 2) *
          (∑ d ∈ (oddProd R).divisors, w d * (1 / (d.totient : ℝ))) ≤
        (((3684 / 10000 + δ) * (X / (2 * Real.log X))) / 2) *
          ((2 * A_bar + (8 * A_bar + 10) * δ) * (cOdd / Real.log X)) := by
      have hcard_half : ((chenTripleSet z₀ y₀ N).card : ℝ) / 2 ≤
          ((3684 / 10000 + δ) * (X / (2 * Real.log X))) / 2 :=
        div_le_div_of_nonneg_right hcardX zero_le_two
      have hw_le := hw_sum.trans hsieve_val
      calc (((chenTripleSet z₀ y₀ N).card : ℝ) / 2) * (∑ d ∈ (oddProd R).divisors, w d * (1 / (d.totient : ℝ)))
          ≤ (((chenTripleSet z₀ y₀ N).card : ℝ) / 2) * ((2 * A_bar + (8 * A_bar + 10) * δ) * (cOdd / Real.log X)) :=
            mul_le_mul_of_nonneg_left hw_le (by positivity)
        _ ≤ (((3684 / 10000 + δ) * (X / (2 * Real.log X))) / 2) *
              ((2 * A_bar + (8 * A_bar + 10) * δ) * (cOdd / Real.log X)) :=
            mul_le_mul_of_nonneg_right hcard_half (by positivity)
    have hcoeff : (3684 / 10000 + δ) * (2 * A_bar + (8 * A_bar + 10) * δ) ≤
        2 * A_bar * (3684 / 10000) + ε / 2 := by
      have hde : (100 * A_bar + 100) * δ ≤ ε := by
        have := (le_div_iff₀ (by positivity : 0 < 100 * A_bar + 100)).mp hδ_eps
        linarith
      have hd2 : 8 * δ ^ 2 ≤ δ := by nlinarith only [hδ, hδ_2000]
      have hAd2 : 8 * A_bar * δ ^ 2 ≤ A_bar * δ := by nlinarith only [hd2, hA_pos]
      nlinarith only [hA_pos, hδ, hδ_2000, hde, hAd2]
    have hrew : (((3684 / 10000 + δ) * (X / (2 * Real.log X))) / 2) *
          ((2 * A_bar + (8 * A_bar + 10) * δ) * (cOdd / Real.log X)) =
        ((3684 / 10000 + δ) * (2 * A_bar + (8 * A_bar + 10) * δ)) *
          ((cOdd / 4) * X / (Real.log X) ^ 2) := by ring
    calc _ ≤ _ := h1
      _ = ((3684 / 10000 + δ) * (2 * A_bar + (8 * A_bar + 10) * δ)) *
            ((cOdd / 4) * X / (Real.log X) ^ 2) := hrew
      _ ≤ (2 * A_bar * (3684 / 10000) + ε / 2) * ((cOdd / 4) * X / (Real.log X) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (2 * A_bar * (3684 / 10000) + ε / 2) * (cOdd / 4) * X / (Real.log X) ^ 2 := by ring
  have hrem_comb : (R : ℝ) + ∑ q ∈ Finset.Icc 1 Q, chenTripleDiscrepancy z₀ y₀ N q ≤
      (ε / 2) * (cOdd / 4) * X / (Real.log X) ^ 2 := by
    have hbig : 10 ^ 6 * (C_M + 1) / (cOdd * δ) ≤ Real.log X :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hlogX_max)
    have hlog_ge : 16 / (ε * cOdd) ≤ Real.log X := by
      have hde : δ ≤ ε := hδ_eps.trans (div_le_self hε.le (by linarith))
      have h1 : 16 / (ε * cOdd) ≤ 16 / (δ * cOdd) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos hδ hc) (mul_le_mul_of_nonneg_right hde hc.le)
      have h2 : (16 : ℝ) ≤ 10 ^ 6 * (C_M + 1) := by linarith
      have h3 : 16 / (δ * cOdd) ≤ 10 ^ 6 * (C_M + 1) / (cOdd * δ) := by
        rw [mul_comm δ cOdd]; exact div_le_div_of_nonneg_right h2 (mul_pos hc hδ).le
      exact (h1.trans h3).trans hbig
    have hbv_le : X / (Real.log X) ^ (3 : ℝ) ≤ (ε / 4) * (cOdd / 4) * X / (Real.log X) ^ 2 := by
      have hpow3 : (Real.log X) ^ (3 : ℝ) = (Real.log X) ^ 2 * Real.log X := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [hpow3, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 := (div_le_iff₀ (mul_pos hε hc)).mp hlog_ge
      have h2 : 1 ≤ (ε / 4) * (cOdd / 4) * Real.log X := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ X * (Real.log X) ^ 2 by positivity)
      linarith [show X * (Real.log X) ^ 2 * 1 = X * (Real.log X) ^ 2 by ring,
        show X * (Real.log X) ^ 2 * ((ε / 4) * (cOdd / 4) * Real.log X) =
          (ε / 4) * (cOdd / 4) * X * ((Real.log X) ^ 2 * Real.log X) by ring]
    have hR_small : (R : ℝ) ≤ X / (Real.log X) ^ (3 : ℝ) := by
      have h1 : (Real.log X) ^ (3 : ℝ) ≤ X ^ (3 / 4 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have h12_1 : (12 : ℝ) ≤ X ^ (1 / 12 : ℝ) := by
          have : Real.exp 5 ≤ X ^ (1 / 12 : ℝ) := by
            rw [Real.rpow_def_of_pos hX_pos]; exact Real.exp_le_exp.mpr (by linarith)
          have h25 : (12 : ℝ) ≤ (2 : ℝ) ^ 5 := by norm_num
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
    linarith [hbvX, hbv_le, hR_small, show (ε / 4) * (cOdd / 4) * X / (Real.log X) ^ 2 +
      (ε / 4) * (cOdd / 4) * X / (Real.log X) ^ 2 = (ε / 2) * (cOdd / 4) * X / (Real.log X) ^ 2 by ring]
  linarith [hdecomp, hmain_comb, hrem_comb,
    show (2 * A_bar * (3684 / 10000) + ε / 2) * (cOdd / 4) * X / (Real.log X) ^ 2 +
      (ε / 2) * (cOdd / 4) * X / (Real.log X) ^ 2 =
      (2 * A_bar * (3684 / 10000) + ε) * (cOdd / 4) * X / (Real.log X) ^ 2 by ring]

end MersennePrimes.ChenSwitching
