module

public import PaperLib.NumberTheory.Sieve.BetaSieveLemma
public import PaperLib.NumberTheory.Sieve.LinearFormSieve
public import PaperLib.NumberTheory.EulerProduct.MertensProduct
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

/-!
# Two-Regime Selberg Upper Bound and Mertens Sifting Density for Goldfeld's Method

Establishes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. `siftProd M b` (the product of primes `p ≤ b` not dividing `M`) and `siftDensity M b`
   ($V_M(b) = \prod_{p \mid W} (1 - 1 / (p - 1))$), together with uniform one-sided sieve
   dimension `Nat.IsOneSidedSieveDimension (siftProd M b) (fun d ↦ 1 / d.totient) 1 K`
   and the Mertens lower bound `c / log b ≤ siftDensity M b`.
2. A self-contained two-regime Selberg $\Lambda^2$ upper-bound sieve (density $2 / p$ for
   $p \le b$ and $1 / p$ for $b < p \le R$), whose Selberg denominator cancels the small-prime
   Euler factor identically via $\frac{p}{p - 2} \cdot \frac{p - 1}{p} = \frac{p - 1}{p - 2}$,
   yielding the uniform $(2 + \varepsilon)$ rough-predecessor Brun–Titchmarsh bound
   `goldfeld_selberg_upper` with the exact factor `siftDensity M b`.
-/

public section
noncomputable section

namespace MersennePrimes.Goldfeld

open Finset Real Filter
open scoped Topology

/-! ### 1. Sifting Product and Mertens Density -/

/-- Product of all primes `p ≤ b` not dividing `M`. -/
@[expose] def siftProd (M b : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 b).filter (fun p : ℕ ↦ p.Prime ∧ ¬ p ∣ M), p

/-- Sifting Euler product $V_M(b) = \prod_{p \mid W} (1 - 1 / (p - 1))$. -/
@[expose] def siftDensity (M b : ℕ) : ℝ :=
  ∏ p ∈ (siftProd M b).primeFactors, (1 - 1 / ((p : ℝ) - 1))

theorem siftProd_squarefree (M b : ℕ) : Squarefree (siftProd M b) := by
  unfold siftProd
  exact Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hne ↦ Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Finset.mem_filter.mp hp).2.1
        (Finset.mem_filter.mp hq).2.1).mpr hne))
    (fun p hp ↦ (Finset.mem_filter.mp hp).2.1.squarefree)

theorem siftProd_pos (M b : ℕ) : 0 < siftProd M b :=
  Nat.pos_of_ne_zero (siftProd_squarefree M b).ne_zero

theorem siftProd_coprime (M b : ℕ) : (siftProd M b).Coprime M := by
  unfold siftProd
  exact Nat.Coprime.prod_left fun p hp ↦
    ((Finset.mem_filter.mp hp).2.1.coprime_iff_not_dvd).mpr (Finset.mem_filter.mp hp).2.2

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {s : Finset ℕ}
    (h : p ∣ ∏ q ∈ s, q) : ∃ q ∈ s, p ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h; exact absurd h hp.ne_one
  | insert a t hat ih =>
    rw [Finset.prod_insert hat] at h
    rcases hp.dvd_mul.mp h with hpa | hpt
    · exact ⟨a, Finset.mem_insert_self a t, hpa⟩
    · obtain ⟨q, hqt, hpq⟩ := ih hpt
      exact ⟨q, Finset.mem_insert_of_mem hqt, hpq⟩

private lemma nat_prod_dvd_of_pairwise_coprime {s : Finset ℕ} {n : ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → a.Coprime b) (hdvd : ∀ a ∈ s, a ∣ n) :
    (∏ a ∈ s, a) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have hcop_at : a.Coprime (∏ b ∈ t, b) := Nat.Coprime.prod_right fun b hb ↦
      hcop a (Finset.mem_insert_self a t) b (Finset.mem_insert_of_mem hb) (fun heq ↦ hat (heq ▸ hb))
    exact hcop_at.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a t))
      (ih (fun x hx y hy hxy ↦ hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
        (fun x hx ↦ hdvd x (Finset.mem_insert_of_mem hx)))

theorem mem_primeFactors_siftProd {M b p : ℕ} :
    p ∈ (siftProd M b).primeFactors ↔ p.Prime ∧ p ≤ b ∧ ¬ p ∣ M := by
  constructor
  · intro hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    unfold siftProd at hdvd
    obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp' hdvd
    rcases Finset.mem_filter.mp hq with ⟨hqIcc, hqP, hqM⟩
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp' hqP).mp hpq
    subst heq
    exact ⟨hp', (Finset.mem_Icc.mp hqIcc).2, hqM⟩
  · rintro ⟨hp, hpb, hpM⟩
    refine Nat.mem_primeFactors.mpr ⟨hp, ?_, (siftProd_pos M b).ne'⟩
    exact Finset.dvd_prod_of_mem id
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hpb⟩, hp, hpM⟩)

theorem three_le_of_mem_primeFactors_siftProd {M b p : ℕ} (h2M : 2 ∣ M)
    (hp : p ∈ (siftProd M b).primeFactors) : 3 ≤ p := by
  rcases mem_primeFactors_siftProd.mp hp with ⟨hpP, _, hpM⟩
  have h2 : p ≠ 2 := fun h ↦ hpM (h ▸ h2M)
  have := hpP.two_le
  omega

theorem siftDensity_pos {M b : ℕ} (h2M : 2 ∣ M) : 0 < siftDensity M b := by
  unfold siftDensity
  refine Finset.prod_pos fun p hp ↦ ?_
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast three_le_of_mem_primeFactors_siftProd h2M hp
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

private lemma one_sub_inv_pred_eq {p : ℝ} (hp : 3 ≤ p) :
    1 - 1 / (p - 1) = (1 - 1 / p) * (1 - 1 / (p - 1) ^ 2) := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp
  ring

private lemma inv_one_sub_inv_pred_eq {p : ℝ} (hp : 3 ≤ p) :
    (1 - 1 / (p - 1))⁻¹ = (p / (p - 1)) * (1 - 1 / (p - 1) ^ 2)⁻¹ := by
  rw [one_sub_inv_pred_eq hp, mul_inv]
  congr 1
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, (1 : ℝ) ≤ f i) : (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma prod_le_one_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ (1 : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have hprod_nn : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hprod_le : ∏ i ∈ t, f i ≤ 1 :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    calc f a * ∏ i ∈ t, f i ≤ 1 * 1 :=
          mul_le_mul (h1 a (Finset.mem_insert_self a t)) hprod_le hprod_nn zero_le_one
      _ = 1 := one_mul 1

private lemma prod_one_sub_inv_pred_sq_ge_half {S : Finset ℕ} (hS : ∀ p ∈ S, 3 ≤ p) :
    (1 / 2 : ℝ) ≤ ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  have hinj : Set.InjOn (fun p : ℕ ↦ p - 1) (S : Set ℕ) := fun a ha b hb hab ↦ by
    have ha3 := hS a ha; have hb3 := hS b hb; dsimp only at hab; omega
  have hsub : (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2)) =
      ∏ k ∈ S.image (fun p : ℕ ↦ p - 1), (1 - 1 / (k : ℝ) ^ 2) := by
    rw [Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp3 := hS p hp
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
    rw [hcast]
  rw [hsub]
  exact Finset.one_div_two_le_prod_one_sub_inv_sq fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
    have := hS p hp; omega

private lemma prod_inv_one_sub_inv_pred_sq_le_two {S : Finset ℕ} (hS : ∀ p ∈ S, 3 ≤ p) :
    (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) ≤ 2 := by
  have hpos : 0 < ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
    lt_of_lt_of_le (by norm_num) (prod_one_sub_inv_pred_sq_ge_half hS)
  rw [Finset.prod_inv_distrib]
  exact (inv_le_comm₀ hpos two_pos).mpr (by simpa [one_div] using prod_one_sub_inv_pred_sq_ge_half hS)

private lemma prod_primeFactors_inv_one_sub_inv_eq_div_totient {q : ℕ} (hq : 1 ≤ q) :
    (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) = (q : ℝ) / (q.totient : ℝ) := by
  have htot : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := Nat.totient_eq_mul_prod_factors q
    have hcast := congrArg (Rat.cast (K := ℝ)) h
    simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_inv, Rat.cast_natCast,
      Rat.cast_one] using hcast
  have hqt : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hprod_ne : (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at htot; linarith
  rw [Finset.prod_inv_distrib, htot]
  field_simp

/-- Mertens lower bound on `siftDensity M b`: uniformly in `M` (`2 ∣ M`), `c / log b ≤ V_M(b)`. -/
theorem siftDensity_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ M b : ℕ, 2 ∣ M → 3 ≤ b → c / Real.log (b : ℝ) ≤ siftDensity M b := by
  obtain ⟨C, hC, hM⟩ := EulerProduct.exists_abs_prod_prime_one_sub_one_div_mul_log_sub_le
  set e₀ : ℝ := Real.exp (-Real.eulerMascheroniConstant)
  have he₀ : 0 < e₀ := Real.exp_pos _
  set B₀ : ℝ := max 3 (Real.exp (2 * C / e₀))
  set P₀ : ℝ := ∏ p ∈ (Finset.Icc 1 ⌊B₀⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))
  have hP₀ : 0 < P₀ := Finset.prod_pos fun p hp ↦ by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  set c : ℝ := min (e₀ / 4) ((1 / 2) * P₀ * Real.log 3)
  have hc : 0 < c := lt_min (by positivity) (mul_pos (by positivity) (Real.log_pos (by norm_num)))
  refine ⟨c, hc, fun M b h2M hb ↦ ?_⟩
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
  have h3S : ∀ p ∈ (siftProd M b).primeFactors, 3 ≤ p :=
    fun p hp ↦ three_le_of_mem_primeFactors_siftProd h2M hp
  have hfac : siftDensity M b =
      (∏ p ∈ (siftProd M b).primeFactors, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ (siftProd M b).primeFactors, (1 - 1 / ((p : ℝ) - 1) ^ 2)) := by
    unfold siftDensity
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p hp ↦ one_sub_inv_pred_eq (by exact_mod_cast h3S p hp)
  have hsub : (siftProd M b).primeFactors ⊆ (Finset.Icc 1 b).filter Nat.Prime := fun p hp ↦ by
    rcases mem_primeFactors_siftProd.mp hp with ⟨hpP, hpb, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.one_le, hpb⟩, hpP⟩
  have hprod_ge : (∏ p ∈ (Finset.Icc 1 b).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤
      ∏ p ∈ (siftProd M b).primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [← Finset.prod_sdiff hsub]
    refine mul_le_of_le_one_left (Finset.prod_nonneg fun p hp ↦ ?_) (prod_le_one_real _ _ ?_ ?_)
    · have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · intro p hp
      have h2 : (2 : ℝ) ≤ p := by
        exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.two_le
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · intro p hp
      have h2 : (2 : ℝ) ≤ p := by
        exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.two_le
      linarith [div_pos (zero_lt_one : (0 : ℝ) < 1) (by linarith : (0 : ℝ) < p)]
  have hhalf := prod_one_sub_inv_pred_sq_ge_half h3S
  have hlow : (1 / 2 : ℝ) * (∏ p ∈ (Finset.Icc 1 b).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤
      siftDensity M b := by
    rw [hfac, mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul hprod_ge hhalf (by norm_num) (Finset.prod_nonneg fun p hp ↦ by
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      rw [sub_nonneg, div_le_one (by linarith)]; linarith)
  by_cases hbig : B₀ ≤ (b : ℝ)
  · have hlog_big : 2 * C / e₀ ≤ Real.log (b : ℝ) := by
      have hle : Real.exp (2 * C / e₀) ≤ (b : ℝ) := (le_max_right _ _).trans hbig
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hle
    have hM' := hM (b : ℝ) hb2
    rw [Nat.floor_natCast] at hM'
    have hdiff := (abs_le.mp hM').1
    have hCe : C / Real.log (b : ℝ) ≤ e₀ / 2 := by
      rw [div_le_iff₀ hlogb]; linarith [(div_le_iff₀ he₀).mp hlog_big]
    have hdiv : e₀ / 2 / Real.log (b : ℝ) ≤
        ∏ p ∈ (Finset.Icc 1 b).filter Nat.Prime, (1 - 1 / (p : ℝ)) :=
      (div_le_iff₀ hlogb).mpr (by linarith)
    calc c / Real.log (b : ℝ) ≤ (e₀ / 4) / Real.log (b : ℝ) :=
          div_le_div_of_nonneg_right (min_le_left _ _) hlogb.le
      _ = (1 / 2) * (e₀ / 2 / Real.log (b : ℝ)) := by ring
      _ ≤ (1 / 2) * (∏ p ∈ (Finset.Icc 1 b).filter Nat.Prime, (1 - 1 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiv (by norm_num)
      _ ≤ siftDensity M b := hlow
  · push Not at hbig
    have hb_le : b ≤ ⌊B₀⌋₊ := Nat.le_floor hbig.le
    have hsub0 : (Finset.Icc 1 b).filter Nat.Prime ⊆ (Finset.Icc 1 ⌊B₀⌋₊).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hb_le)
    have hP₀_le : P₀ ≤ ∏ p ∈ (Finset.Icc 1 b).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
      dsimp only [P₀]; rw [← Finset.prod_sdiff hsub0]
      refine mul_le_of_le_one_left (Finset.prod_nonneg fun p hp ↦ ?_) (prod_le_one_real _ _ ?_ ?_)
      · have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
      · intro p hp
        have h2 : (2 : ℝ) ≤ p := by
          exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.two_le
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
      · intro p hp
        have h2 : (2 : ℝ) ≤ p := by
          exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.two_le
        linarith [div_pos (zero_lt_one : (0 : ℝ) < 1) (by linarith : (0 : ℝ) < p)]
    have hlog3 : Real.log 3 ≤ Real.log (b : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hb)
    calc c / Real.log (b : ℝ)
        ≤ ((1 / 2) * P₀ * Real.log 3) / Real.log (b : ℝ) :=
          div_le_div_of_nonneg_right (min_le_right _ _) hlogb.le
      _ ≤ ((1 / 2) * P₀ * Real.log (b : ℝ)) / Real.log (b : ℝ) := by gcongr
      _ = (1 / 2) * P₀ := by field_simp
      _ ≤ (1 / 2) * (∏ p ∈ (Finset.Icc 1 b).filter Nat.Prime, (1 - 1 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hP₀_le (by norm_num)
      _ ≤ siftDensity M b := hlow

/-- Uniform one-sided sieve dimension $\kappa = 1$ for $g(d) = 1 / \varphi(d)$ on `siftProd M b`. -/
theorem exists_isOneSidedSieveDimension_inv_totient :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ M b : ℕ, 2 ∣ M →
      Nat.IsOneSidedSieveDimension (siftProd M b) (fun d ↦ 1 / (d.totient : ℝ)) 1 K := by
  obtain ⟨C₁, hC₁, hU⟩ := EulerProduct.exists_abs_prod_prime_div_sub_one_div_log_sub_le
  obtain ⟨C₂, hC₂, hL⟩ := EulerProduct.exists_abs_prod_prime_one_sub_one_div_mul_log_sub_le
  set e₁ : ℝ := Real.exp Real.eulerMascheroniConstant
  set e₂ : ℝ := Real.exp (-Real.eulerMascheroniConstant)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set U₁ : ℝ := e₁ + C₁ / Real.log 2
  set U₂ : ℝ := e₂ + C₂ / Real.log 2
  have hU₁ : 0 < U₁ := by positivity
  have hU₂ : 0 < U₂ := by positivity
  have hU_bound : ∀ x : ℝ, 2 ≤ x →
      (∏ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1))) ≤ U₁ * Real.log x := by
    intro x hx
    have hlx : 0 < Real.log x := Real.log_pos (by linarith)
    have h1 := (abs_le.mp (hU x hx)).2
    have h2 : C₁ / Real.log x ≤ C₁ / Real.log 2 :=
      div_le_div_of_nonneg_left hC₁.le hlog2 (Real.log_le_log two_pos hx)
    exact (div_le_iff₀ hlx).mp (by linarith)
  have hL_upper : ∀ x : ℝ, 2 ≤ x →
      (∏ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤ U₂ / Real.log x := by
    intro x hx
    have hlx : 0 < Real.log x := Real.log_pos (by linarith)
    have h1 := (abs_le.mp (hL x hx)).2
    have h2 : C₂ / Real.log x ≤ C₂ / Real.log 2 :=
      div_le_div_of_nonneg_left hC₂.le hlog2 (Real.log_le_log two_pos hx)
    exact (le_div_iff₀ hlx).mpr (by linarith)
  set K : ℝ := max 1 (4 * U₁ * U₂)
  refine ⟨K, le_max_left _ _, fun M b h2M ↦ ?_⟩
  refine Nat.isOneSidedSieveDimension_iff.mpr ⟨zero_lt_one, le_max_left _ _, ?_, ?_, ?_⟩
  · refine ⟨by simp, fun a c _ _ hcop ↦ ?_⟩
    dsimp only
    rw [Nat.totient_mul hcop, Nat.cast_mul, one_div_mul_one_div_rev, mul_comm]
  · intro p hp
    have hpP := Nat.prime_of_mem_primeFactors hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast three_le_of_mem_primeFactors_siftProd h2M hp
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [Nat.totient_prime hpP, Nat.cast_sub hpP.one_le, Nat.cast_one]
    exact ⟨by positivity, by rw [div_lt_one hp1]; linarith⟩
  · intro w z hw hwz
    rw [Real.rpow_one]
    set S := (siftProd M b).primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z)
    have h3S : ∀ p ∈ S, 3 ≤ p := fun p hp ↦
      three_le_of_mem_primeFactors_siftProd h2M (Finset.mem_filter.mp hp).1
    have hfac : (∏ p ∈ S, (1 - 1 / (p.totient : ℝ))⁻¹) =
        (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))) *
          (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      rw [Nat.totient_prime hpP, Nat.cast_sub hpP.one_le, Nat.cast_one]
      exact inv_one_sub_inv_pred_eq (by exact_mod_cast h3S p hp)
    have hsq2 := prod_inv_one_sub_inv_pred_sq_le_two h3S
    have hsub_z : S ⊆ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpW, _, hpz⟩
      have hpP := Nat.prime_of_mem_primeFactors hpW
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.one_le, Nat.le_floor hpz.le⟩, hpP⟩
    have hdisj : Disjoint S ((Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime \ {⌊w⌋₊}) := by
      rw [Finset.disjoint_left]
      intro p hpS hpw
      rcases Finset.mem_filter.mp hpS with ⟨_, hwp, _⟩
      rcases Finset.mem_sdiff.mp hpw with ⟨hpI, hpne⟩
      have hple : p ≤ ⌊w⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpI).1).2
      have hpne' : p ≠ ⌊w⌋₊ := by simpa using hpne
      have hlt : (p : ℝ) < ⌊w⌋₊ := by exact_mod_cast (show p < ⌊w⌋₊ by omega)
      linarith [Nat.floor_le (by linarith : 0 ≤ w)]
    have hS_prod : (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))) ≤
        2 * (∏ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1))) *
          (∏ p ∈ (Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) := by
      set A := (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime
      set B := (Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime
      set B' := B \ {⌊w⌋₊}
      have hB'_sub : B' ⊆ A := fun p hp ↦ by
        rcases Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1 with ⟨hI, hP⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1,
          (Finset.mem_Icc.mp hI).2.trans (Nat.floor_mono hwz)⟩, hP⟩
      have hSB'_sub : S ∪ B' ⊆ A := Finset.union_subset hsub_z hB'_sub
      have hge1 : ∀ p ∈ A, (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := fun p hp ↦ by
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
        rw [one_le_div (by linarith)]; linarith
      have h1 : (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))) *
          (∏ p ∈ B', ((p : ℝ) / ((p : ℝ) - 1))) ≤ ∏ p ∈ A, ((p : ℝ) / ((p : ℝ) - 1)) := by
        rw [← Finset.prod_union hdisj, ← Finset.prod_sdiff hSB'_sub]
        exact le_mul_of_one_le_left
          (Finset.prod_nonneg fun p hp ↦ zero_le_one.trans (hge1 p (hSB'_sub hp)))
          (one_le_prod_real _ _ fun p hp ↦ hge1 p (Finset.mem_sdiff.mp hp).1)
      have hinvB' : (∏ p ∈ B', ((p : ℝ) / ((p : ℝ) - 1))) *
          (∏ p ∈ B', (1 - 1 / (p : ℝ))) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun p hp ↦ ?_
        have h2 : (2 : ℝ) ≤ p := by
          exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.two_le
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp
      have hB_cmp : (∏ p ∈ B', (1 - 1 / (p : ℝ))) ≤ 2 * (∏ p ∈ B, (1 - 1 / (p : ℝ))) := by
        by_cases hm : ⌊w⌋₊ ∈ B
        · have hB_eq : B = insert ⌊w⌋₊ B' := by
            ext p; simp only [B', Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
            by_cases hpeq : p = ⌊w⌋₊
            · subst hpeq; simp [hm]
            · simp [hpeq]
          rw [hB_eq, Finset.prod_insert (by simp [B'])]
          have h2 : (2 : ℝ) ≤ ⌊w⌋₊ := by exact_mod_cast (Finset.mem_filter.mp hm).2.two_le
          have hfac2 : (1 : ℝ) ≤ 2 * (1 - 1 / (⌊w⌋₊ : ℝ)) := by
            have : (1 : ℝ) / (⌊w⌋₊ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2
            linarith
          have hnn : 0 ≤ ∏ p ∈ B', (1 - 1 / (p : ℝ)) := Finset.prod_nonneg fun p hp ↦ by
            have hp2 : (2 : ℝ) ≤ p := by
              exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.two_le
            rw [sub_nonneg, div_le_one (by linarith)]; linarith
          calc (∏ p ∈ B', (1 - 1 / (p : ℝ)))
              = 1 * (∏ p ∈ B', (1 - 1 / (p : ℝ))) := (one_mul _).symm
            _ ≤ (2 * (1 - 1 / (⌊w⌋₊ : ℝ))) * (∏ p ∈ B', (1 - 1 / (p : ℝ))) :=
                mul_le_mul_of_nonneg_right hfac2 hnn
            _ = 2 * ((1 - 1 / (⌊w⌋₊ : ℝ)) * (∏ p ∈ B', (1 - 1 / (p : ℝ)))) := by ring
        · have hB_eq : B' = B := by
            rw [show B' = B \ {⌊w⌋₊} from rfl, Finset.sdiff_singleton_eq_erase,
              Finset.erase_eq_of_notMem hm]
          rw [hB_eq]
          have hnn : 0 ≤ ∏ p ∈ B, (1 - 1 / (p : ℝ)) := Finset.prod_nonneg fun p hp ↦ by
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
            rw [sub_nonneg, div_le_one (by linarith)]; linarith
          linarith
      have hnnB' : 0 ≤ ∏ p ∈ B', (1 - 1 / (p : ℝ)) := Finset.prod_nonneg fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ p := by
          exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.two_le
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
      have hA_nn : 0 ≤ ∏ p ∈ A, ((p : ℝ) / ((p : ℝ) - 1)) :=
        Finset.prod_nonneg fun p hp ↦ zero_le_one.trans (hge1 p hp)
      calc (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)))
          = ((∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))) * (∏ p ∈ B', ((p : ℝ) / ((p : ℝ) - 1)))) *
              (∏ p ∈ B', (1 - 1 / (p : ℝ))) := by rw [mul_assoc, hinvB', mul_one]
        _ ≤ (∏ p ∈ A, ((p : ℝ) / ((p : ℝ) - 1))) * (∏ p ∈ B', (1 - 1 / (p : ℝ))) :=
            mul_le_mul_of_nonneg_right h1 hnnB'
        _ ≤ (∏ p ∈ A, ((p : ℝ) / ((p : ℝ) - 1))) * (2 * (∏ p ∈ B, (1 - 1 / (p : ℝ)))) :=
            mul_le_mul_of_nonneg_left hB_cmp hA_nn
        _ = _ := by ring
    have hprod_bound : (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))) ≤
        2 * U₁ * U₂ * (Real.log z / Real.log w) := by
      have hA_le := hU_bound z (hw.trans hwz)
      have hB_le := hL_upper w hw
      have hB_nn : 0 ≤ ∏ p ∈ (Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)) :=
        Finset.prod_nonneg fun p hp ↦ by
          have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          rw [sub_nonneg, div_le_one (by linarith)]; linarith
      have hlogz_nn : 0 ≤ Real.log z := (Real.log_pos (by linarith)).le
      have hmul : (∏ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1))) *
          (∏ p ∈ (Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤
          (U₁ * Real.log z) * (U₂ / Real.log w) :=
        mul_le_mul hA_le hB_le hB_nn (mul_nonneg hU₁.le hlogz_nn)
      calc (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)))
          ≤ 2 * ((∏ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1))) *
              (∏ p ∈ (Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)))) := by
                linarith [hS_prod]
        _ ≤ 2 * ((U₁ * Real.log z) * (U₂ / Real.log w)) := mul_le_mul_of_nonneg_left hmul two_pos.le
        _ = 2 * U₁ * U₂ * (Real.log z / Real.log w) := by ring
    have hratio_nn : 0 ≤ Real.log z / Real.log w :=
      div_nonneg (Real.log_pos (by linarith)).le (Real.log_pos (by linarith)).le
    have hsq_nn : 0 ≤ ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ := Finset.prod_nonneg fun p hp ↦ by
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast h3S p hp
      have hpos1 : (0 : ℝ) < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
        rw [sub_pos, div_lt_one (by nlinarith)]; nlinarith
      exact inv_nonneg.mpr hpos1.le
    rw [hfac]
    calc (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))) * (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹)
        ≤ (2 * U₁ * U₂ * (Real.log z / Real.log w)) * 2 :=
          mul_le_mul hprod_bound hsq2 hsq_nn (by positivity)
      _ = (4 * U₁ * U₂) * (Real.log z / Real.log w) := by ring
      _ ≤ K * (Real.log z / Real.log w) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hratio_nn

/-! ### 2. Elementary Arithmetic & Congruence Helpers -/

private lemma sum_Icc_inv_le_log_add_one (R : ℕ) :
    (∑ j ∈ Finset.Icc 1 R, ((j : ℝ)⁻¹)) ≤ Real.log (R : ℝ) + 1 := by
  induction R with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hinv : ((n + 1 : ℕ) : ℝ)⁻¹ = 1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
    rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at h1
    linarith

private lemma sum_Icc_card_divisors_le (R : ℕ) :
    (∑ k ∈ Finset.Icc 1 R, (k.divisors.card : ℝ)) ≤ (R : ℝ) * (Real.log (R : ℝ) + 1) := by
  rcases eq_or_ne R 0 with rfl | hR0
  · simp
  have hswap : (∑ k ∈ Finset.Icc 1 R, k.divisors.card) =
      ∑ j ∈ Finset.Icc 1 R, ((Finset.Icc 1 R).filter fun k : ℕ ↦ j ∣ k).card := by
    have h1 : ∀ k ∈ Finset.Icc 1 R,
        k.divisors.card = ((Finset.Icc 1 R).filter fun j : ℕ ↦ j ∣ k).card := fun k hk ↦ by
      congr 1; ext j; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      have hk1 := (Finset.mem_Icc.mp hk).1; have hkR := (Finset.mem_Icc.mp hk).2
      exact ⟨fun ⟨hjk, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hjk hk1,
        (Nat.le_of_dvd hk1 hjk).trans hkR⟩, hjk⟩, fun ⟨_, hjk⟩ ↦ ⟨hjk, by omega⟩⟩
    rw [Finset.sum_congr rfl h1]
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hcast : (∑ k ∈ Finset.Icc 1 R, (k.divisors.card : ℝ)) =
      ∑ j ∈ Finset.Icc 1 R, (((Finset.Icc 1 R).filter fun k : ℕ ↦ j ∣ k).card : ℝ) := by
    exact_mod_cast hswap
  rw [hcast]
  have hdiv_le : ∀ j ∈ Finset.Icc 1 R,
      (((Finset.Icc 1 R).filter fun k : ℕ ↦ j ∣ k).card : ℝ) ≤ (R : ℝ) / (j : ℝ) := by
    intro j hj
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hcard : ((Finset.Icc 1 R).filter fun k : ℕ ↦ j ∣ k).card ≤ R / j := by
      have hcard_Icc : (Finset.Icc 1 (R / j)).card = R / j := by simp [Nat.card_Icc]
      rw [← hcard_Icc]
      refine Finset.card_le_card_of_injOn (fun k : ℕ ↦ k / j) (fun k hk ↦ ?_)
        (fun a ha b hb hab ↦ ?_)
      · rcases Finset.mem_filter.mp hk with ⟨hkI, hjk⟩
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hkI).1 hjk) hj1,
          Nat.div_le_div_right (Finset.mem_Icc.mp hkI).2⟩
      · have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only at hab
        rw [← Nat.mul_div_cancel' ha', ← Nat.mul_div_cancel' hb', hab]
    exact (Nat.cast_le.mpr hcard).trans Nat.cast_div_le
  calc (∑ j ∈ Finset.Icc 1 R, (((Finset.Icc 1 R).filter fun k : ℕ ↦ j ∣ k).card : ℝ))
      ≤ ∑ j ∈ Finset.Icc 1 R, (R : ℝ) / (j : ℝ) := Finset.sum_le_sum hdiv_le
    _ = (R : ℝ) * ∑ j ∈ Finset.Icc 1 R, ((j : ℝ)⁻¹) := by
        simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
    _ ≤ (R : ℝ) * (Real.log (R : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_le_log_add_one R) (Nat.cast_nonneg R)

private lemma abs_card_Icc_mod_sub_div_le_one {y : ℝ} (hy : 0 ≤ y) {k s : ℕ}
    (hk : 1 ≤ k) (hs : s < k) :
    |(((Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦ n % k = s).card : ℝ) - y / (k : ℝ)| ≤ 1 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  let N := ⌊y⌋₊
  let q := N / k
  have hq_def : N = k * q + N % k := (Nat.div_add_mod N k).symm
  have hlow : q ≤ ((Finset.Icc 1 N).filter fun n : ℕ ↦ n % k = s).card := by
    let f : ℕ → ℕ := fun j ↦ if s = 0 then k * (j + 1) else k * j + s
    have hmaps : ∀ j ∈ Finset.range q, f j ∈ (Finset.Icc 1 N).filter fun n : ℕ ↦ n % k = s := by
      intro j hj
      have hjq : j < q := Finset.mem_range.mp hj
      simp only [Finset.mem_filter, Finset.mem_Icc, f]
      split_ifs with hs0
      · subst hs0
        refine ⟨⟨by nlinarith, ?_⟩, Nat.mul_mod_right k (j + 1)⟩
        have h1 : k * (j + 1) ≤ k * q := Nat.mul_le_mul_left k hjq
        omega
      · refine ⟨⟨by omega, ?_⟩, ?_⟩
        · have h1 : k * (j + 1) ≤ k * q := Nat.mul_le_mul_left k hjq
          have h2 : k * j + s ≤ k * (j + 1) := by nlinarith
          omega
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
    have hinj : Set.InjOn f (Finset.range q : Set ℕ) := fun i _ j _ hij ↦ by
      dsimp only [f] at hij
      split_ifs at hij
      · have := mul_left_cancel₀ (by omega : k ≠ 0) hij; omega
      · have : k * i = k * j := by omega
        exact mul_left_cancel₀ (by omega : k ≠ 0) this
    calc q = (Finset.range q).card := (Finset.card_range q).symm
      _ ≤ ((Finset.Icc 1 N).filter fun n : ℕ ↦ n % k = s).card :=
          Finset.card_le_card_of_injOn f hmaps hinj
  have hhigh : ((Finset.Icc 1 N).filter fun n : ℕ ↦ n % k = s).card ≤ q + 1 := by
    have hmaps : ∀ n ∈ (Finset.Icc 1 N).filter fun n : ℕ ↦ n % k = s, n / k ∈ Finset.range (q + 1) := by
      intro n hn
      have hnN : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnN))
    have hinj : Set.InjOn (fun n : ℕ ↦ n / k)
        (((Finset.Icc 1 N).filter fun n : ℕ ↦ n % k = s) : Set ℕ) := fun a ha b hb hab ↦ by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      dsimp only at hab
      rw [← Nat.div_add_mod a k, ← Nat.div_add_mod b k, hab, ha', hb']
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq (Finset.card_range _)
  have hN_le : (N : ℝ) ≤ y := Nat.floor_le hy
  have hy_lt : y < (N : ℝ) + 1 := Nat.lt_floor_add_one y
  have hq_le : (q : ℝ) ≤ y / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    have h1 : q * k ≤ N := by rw [mul_comm]; exact Nat.mul_div_le N k
    have : (q : ℝ) * k ≤ N := by exact_mod_cast h1
    linarith
  have hdiv_lt : y / (k : ℝ) < (q : ℝ) + 1 := by
    rw [div_lt_iff₀ hk_pos]
    have h1 : N + 1 ≤ (q + 1) * k := by have := Nat.mod_lt N hk; nlinarith [hq_def]
    have hcast : (N : ℝ) + 1 ≤ ((q : ℝ) + 1) * k := by exact_mod_cast h1
    linarith
  have hlowR : (q : ℝ) ≤ ((Finset.Icc 1 N).filter fun n : ℕ ↦ n % k = s).card := by
    exact_mod_cast hlow
  have hhighR : (((Finset.Icc 1 N).filter fun n : ℕ ↦ n % k = s).card : ℝ) ≤ (q : ℝ) + 1 := by
    exact_mod_cast hhigh
  rw [abs_le]
  constructor <;> linarith

private lemma card_linear_roots_prime {A a p : ℕ} (hp : p.Prime) (hAp : ¬ p ∣ A) :
    ((Finset.range p).filter fun x : ℕ ↦ p ∣ A * x + a).card = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hA0 : (A : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.natCast_eq_zero_iff]
  let r : ZMod p := -(A : ZMod p)⁻¹ * (a : ZMod p)
  have heq : (Finset.range p).filter (fun x : ℕ ↦ p ∣ A * x + a) = {r.val} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hxp, hdvd⟩
      have hz : (A : ZMod p) * (x : ZMod p) + (a : ZMod p) = 0 := by
        have := (ZMod.natCast_eq_zero_iff (A * x + a) p).mpr hdvd
        simpa [Nat.cast_add, Nat.cast_mul] using this
      have hx_eq : (x : ZMod p) = r := by
        dsimp only [r]
        have h1 : (A : ZMod p) * (x : ZMod p) = -(a : ZMod p) := eq_neg_of_add_eq_zero_left hz
        calc (x : ZMod p) = (A : ZMod p)⁻¹ * ((A : ZMod p) * (x : ZMod p)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hA0, one_mul]
          _ = (A : ZMod p)⁻¹ * -(a : ZMod p) := by rw [h1]
          _ = -(A : ZMod p)⁻¹ * (a : ZMod p) := by ring
      have := congrArg ZMod.val hx_eq
      rwa [ZMod.val_natCast_of_lt hxp] at this
    · rintro rfl
      refine ⟨r.val_lt, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, r]
      have hmul : (A : ZMod p) * (-(A : ZMod p)⁻¹ * (a : ZMod p)) =
          -((A : ZMod p) * (A : ZMod p)⁻¹) * (a : ZMod p) := by ring
      rw [hmul, mul_inv_cancel₀ hA0]; ring
  rw [heq, Finset.card_singleton]

private lemma card_two_shift_roots_prime {A a p : ℕ} (hp : p.Prime) (hAp : ¬ p ∣ A) (ha : 1 ≤ a) :
    ((Finset.range p).filter fun x : ℕ ↦ p ∣ (A * x + a) * (A * x + a - 1)).card = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hsplit : (Finset.range p).filter (fun x : ℕ ↦ p ∣ (A * x + a) * (A * x + a - 1)) =
      ((Finset.range p).filter fun x : ℕ ↦ p ∣ A * x + a) ∪
      ((Finset.range p).filter fun x : ℕ ↦ p ∣ A * x + (a - 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    have hsub : A * x + a - 1 = A * x + (a - 1) := by omega
    rw [hsub, hp.dvd_mul]; tauto
  have hdisj : Disjoint ((Finset.range p).filter fun x : ℕ ↦ p ∣ A * x + a)
      ((Finset.range p).filter fun x : ℕ ↦ p ∣ A * x + (a - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hdiff : p ∣ (A * x + a) - (A * x + (a - 1)) :=
      Nat.dvd_sub (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
    have heq1 : (A * x + a) - (A * x + (a - 1)) = 1 := by omega
    rw [heq1] at hdiff
    exact hp.not_dvd_one hdiff
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
    card_linear_roots_prime hp hAp, card_linear_roots_prime hp hAp]

private lemma card_two_regime_roots {A a W P_med k : ℕ} (hW : Squarefree W) (hPm : Squarefree P_med)
    (hWPm : W.Coprime P_med) (hcopA : (W * P_med).Coprime A) (ha : 1 ≤ a) (hk : k ∣ W * P_med) :
    ((Finset.range k).filter fun x : ℕ ↦
        k.gcd W ∣ (A * x + a) * (A * x + a - 1) ∧ k.gcd P_med ∣ A * x + a).card =
      2 ^ (k.gcd W).primeFactors.card := by
  have hk_sq : Squarefree k :=
    (Nat.squarefree_mul_iff.mpr ⟨hWPm, hW, hPm⟩).squarefree_of_dvd hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_ne k 1 with rfl | hk1
    · simp
    have hk0 : k ≠ 0 := hk_sq.ne_zero
    have hp := Nat.minFac_prime hk1
    let m := k / k.minFac
    have hkm : k.minFac * m = k := Nat.mul_div_cancel' (Nat.minFac_dvd k)
    have hcop_pm : k.minFac.Coprime m := (Nat.squarefree_mul_iff.mp (hkm.symm ▸ hk_sq)).1
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h ↦ hk0 (by rw [← hkm, h, mul_zero])
    have hm_lt : m < k := by have := hp.two_le; nlinarith
    have hm_dvd_k : m ∣ k := ⟨k.minFac, by rw [mul_comm, hkm]⟩
    have hm_dvd : m ∣ W * P_med := dvd_trans hm_dvd_k hk
    have hm_sq : Squarefree m := hk_sq.squarefree_of_dvd hm_dvd_k
    have hp_dvd : k.minFac ∣ W * P_med := dvd_trans (Nat.minFac_dvd k) hk
    have hpA : ¬ k.minFac ∣ A := hp.coprime_iff_not_dvd.mp (hcopA.coprime_dvd_left hp_dvd)
    have hgcdW : k.gcd W = (k.minFac.gcd W) * (m.gcd W) := by
      conv_lhs => rw [← hkm]
      rw [Nat.gcd_comm, hcop_pm.gcd_mul W, Nat.gcd_comm W, Nat.gcd_comm W]
    have hgcdP : k.gcd P_med = (k.minFac.gcd P_med) * (m.gcd P_med) := by
      conv_lhs => rw [← hkm]
      rw [Nat.gcd_comm, hcop_pm.gcd_mul P_med, Nat.gcd_comm P_med, Nat.gcd_comm P_med]
    have hcop_gW : (k.minFac.gcd W).Coprime (m.gcd W) :=
      (hcop_pm.coprime_dvd_left (Nat.gcd_dvd_left _ _)).coprime_dvd_right (Nat.gcd_dvd_left _ _)
    have hcop_gP : (k.minFac.gcd P_med).Coprime (m.gcd P_med) :=
      (hcop_pm.coprime_dvd_left (Nat.gcd_dvd_left _ _)).coprime_dvd_right (Nat.gcd_dvd_left _ _)
    let S_k := (Finset.range k).filter fun x : ℕ ↦
      k.gcd W ∣ (A * x + a) * (A * x + a - 1) ∧ k.gcd P_med ∣ A * x + a
    let S_p := (Finset.range k.minFac).filter fun x : ℕ ↦
      k.minFac.gcd W ∣ (A * x + a) * (A * x + a - 1) ∧ k.minFac.gcd P_med ∣ A * x + a
    let S_m := (Finset.range m).filter fun x : ℕ ↦
      m.gcd W ∣ (A * x + a) * (A * x + a - 1) ∧ m.gcd P_med ∣ A * x + a
    have hcard_eq : S_k.card = S_p.card * S_m.card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun x _ ↦ (x % k.minFac, x % m)) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨_, h1, h2⟩
        have h1p : k.minFac.gcd W ∣ (A * x + a) * (A * x + a - 1) :=
          (dvd_mul_right _ _).trans (hgcdW ▸ h1)
        have h1m : m.gcd W ∣ (A * x + a) * (A * x + a - 1) :=
          (dvd_mul_left _ _).trans (hgcdW ▸ h1)
        have h2p : k.minFac.gcd P_med ∣ A * x + a := (dvd_mul_right _ _).trans (hgcdP ▸ h2)
        have h2m : m.gcd P_med ∣ A * x + a := (dvd_mul_left _ _).trans (hgcdP ▸ h2)
        have hmod : ∀ {g d x : ℕ}, g ∣ d → (g ∣ A * x + a ↔ g ∣ A * (x % d) + a) ∧
            (g ∣ (A * x + a) * (A * x + a - 1) ↔
              g ∣ (A * (x % d) + a) * (A * (x % d) + a - 1)) := by
          intro g d x hgd
          have hcon : A * (x % d) + a ≡ A * x + a [MOD g] :=
            (((Nat.mod_modEq x d).of_dvd hgd).mul_left A).add_right a
          have hcon2 : A * (x % d) + a - 1 ≡ A * x + a - 1 [MOD g] := by
            have h1' : A * (x % d) + (a - 1) ≡ A * x + (a - 1) [MOD g] :=
              (((Nat.mod_modEq x d).of_dvd hgd).mul_left A).add_right (a - 1)
            simpa only [show A * (x % d) + a - 1 = A * (x % d) + (a - 1) by omega,
              show A * x + a - 1 = A * x + (a - 1) by omega] using h1'
          exact ⟨(Nat.ModEq.dvd_iff hcon dvd_rfl).symm,
            (Nat.ModEq.dvd_iff (hcon.mul hcon2) dvd_rfl).symm⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            (Nat.mod_lt x hp.pos), (hmod (Nat.gcd_dvd_left _ _)).2.mp h1p,
            (hmod (Nat.gcd_dvd_left _ _)).1.mp h2p⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hm0),
            (hmod (Nat.gcd_dvd_left _ _)).2.mp h1m, (hmod (Nat.gcd_dvd_left _ _)).1.mp h2m⟩⟩
      · intro x hx y hy hxy
        rcases Prod.mk.inj hxy with ⟨h1, h2⟩
        have hxlt : x < k.minFac * m := hkm.symm ▸ Finset.mem_range.mp (Finset.mem_filter.mp hx).1
        have hylt : y < k.minFac * m := hkm.symm ▸ Finset.mem_range.mp (Finset.mem_filter.mp hy).1
        have hcon : x ≡ y [MOD k.minFac * m] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop_pm).mp ⟨h1, h2⟩
        exact Nat.ModEq.eq_of_lt_of_lt hcon hxlt hylt
      · rintro ⟨yp, ym⟩ hmem
        rcases Finset.mem_product.mp hmem with ⟨hyp, hym⟩
        rcases Finset.mem_filter.mp hyp with ⟨hyp_r, hyp1, hyp2⟩
        rcases Finset.mem_filter.mp hym with ⟨hym_r, hym1, hym2⟩
        let cr := Nat.chineseRemainder hcop_pm yp ym
        have hxp : (cr.val % k) % k.minFac = yp := by
          have h1 : cr.val % k ≡ cr.val [MOD k.minFac] :=
            (Nat.mod_modEq cr.val k).of_dvd (Nat.minFac_dvd k)
          have h3 := h1.trans cr.property.1
          change (cr.val % k) % k.minFac = yp % k.minFac at h3
          rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hyp_r)] at h3
        have hxm : (cr.val % k) % m = ym := by
          have h1 : cr.val % k ≡ cr.val [MOD m] :=
            (Nat.mod_modEq cr.val k).of_dvd hm_dvd_k
          have h3 := h1.trans cr.property.2
          change (cr.val % k) % m = ym % m at h3
          rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hym_r)] at h3
        refine ⟨cr.val % k, ?_, Prod.ext hxp hxm⟩
        have hmod_back : ∀ {g d x y : ℕ}, g ∣ d → x % d = y →
            (g ∣ A * y + a → g ∣ A * x + a) ∧
            (g ∣ (A * y + a) * (A * y + a - 1) → g ∣ (A * x + a) * (A * x + a - 1)) := by
          intro g d x y hgd hxy
          have hcon : A * y + a ≡ A * x + a [MOD g] := by
            rw [← hxy]; exact (((Nat.mod_modEq x d).of_dvd hgd).mul_left A).add_right a
          have hcon2 : A * y + a - 1 ≡ A * x + a - 1 [MOD g] := by
            have h1' : A * y + (a - 1) ≡ A * x + (a - 1) [MOD g] := by
              rw [← hxy]; exact (((Nat.mod_modEq x d).of_dvd hgd).mul_left A).add_right (a - 1)
            simpa only [show A * y + a - 1 = A * y + (a - 1) by omega,
              show A * x + a - 1 = A * x + (a - 1) by omega] using h1'
          exact ⟨(Nat.ModEq.dvd_iff hcon dvd_rfl).mp,
            (Nat.ModEq.dvd_iff (hcon.mul hcon2) dvd_rfl).mp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hk0)),
          ?_, ?_⟩
        · rw [hgcdW]
          exact hcop_gW.mul_dvd_of_dvd_of_dvd
            ((hmod_back (Nat.gcd_dvd_left _ _) hxp).2 hyp1)
            ((hmod_back (Nat.gcd_dvd_left _ _) hxm).2 hym1)
        · rw [hgcdP]
          exact hcop_gP.mul_dvd_of_dvd_of_dvd
            ((hmod_back (Nat.gcd_dvd_left _ _) hxp).1 hyp2)
            ((hmod_back (Nat.gcd_dvd_left _ _) hxm).1 hym2)
    have hih := ih m hm_lt hm_dvd hm_sq
    rw [hcard_eq, hih]
    rcases hp.dvd_mul.mp hp_dvd with hpW | hpP
    · have hp_not_P : ¬ k.minFac ∣ P_med := fun h ↦
        hp.ne_one (Nat.eq_one_of_dvd_coprimes hWPm hpW h)
      have hg1 : k.minFac.gcd W = k.minFac := Nat.gcd_eq_left hpW
      have hg2 : k.minFac.gcd P_med = 1 := (hp.coprime_iff_not_dvd.mpr hp_not_P).gcd_eq_one
      have hSp : S_p.card = 2 := by
        dsimp only [S_p]; simp only [hg1, hg2, one_dvd, and_true]
        exact card_two_shift_roots_prime hp hpA ha
      rw [hSp, hgcdW, hg1, Nat.primeFactors_mul hp.ne_zero (Nat.pos_of_ne_zero
          (ne_zero_of_dvd_ne_zero hW.ne_zero (Nat.gcd_dvd_right m W))).ne',
        Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors (hg1 ▸ hcop_gW)),
        hp.primeFactors, Finset.card_singleton, pow_add, pow_one]
    · have hp_not_W : ¬ k.minFac ∣ W := fun h ↦
        hp.ne_one (Nat.eq_one_of_dvd_coprimes hWPm h hpP)
      have hg1 : k.minFac.gcd W = 1 := (hp.coprime_iff_not_dvd.mpr hp_not_W).gcd_eq_one
      have hg2 : k.minFac.gcd P_med = k.minFac := Nat.gcd_eq_left hpP
      have hSp : S_p.card = 1 := by
        dsimp only [S_p]; simp only [hg1, hg2, one_dvd, true_and]
        exact card_linear_roots_prime hp hpA
      rw [hSp, one_mul, hgcdW, hg1, one_mul]

private lemma harmonic_lower_med {Q P_med R₂ : ℕ} (hQ : 1 ≤ Q) (hPm : Squarefree P_med)
    (hcop : P_med.Coprime Q)
    (hPm_all : ∀ p : ℕ, p.Prime → p ≤ R₂ → ¬ p ∣ Q → p ∣ P_med) :
    Real.log ((R₂ : ℝ) + 1) ≤
      ((Q : ℝ) / (Q.totient : ℝ)) *
        ∑ r ∈ P_med.divisors with r ≤ R₂, ∏ p ∈ r.primeFactors, (1 / ((p : ℝ) - 1)) := by
  have h1 : Real.log ((R₂ : ℝ) + 1) ≤ ∑ m ∈ Finset.Icc 1 R₂, ((m : ℝ)⁻¹) := by
    simpa [one_div] using Nat.log_one_add_le_sum_Icc_inv R₂
  refine h1.trans ?_
  let L : ℕ → ℕ := fun m ↦ ∏ p ∈ m.primeFactors \ Q.primeFactors, p
  have hL_mem : ∀ m ∈ Finset.Icc 1 R₂,
      L m ∈ P_med.divisors.filter (· ≤ R₂) ∧ L m ∣ m ∧
        (m / L m).primeFactors ⊆ Q.primeFactors ∪ (L m).primeFactors := by
    intro m hm
    have hm1 := (Finset.mem_Icc.mp hm).1; have hmR := (Finset.mem_Icc.mp hm).2
    have hLm : L m ∣ m := nat_prod_dvd_of_pairwise_coprime
      (fun p hp q hq hne ↦ (Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1)).mpr hne)
      (fun p hp ↦ Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)
    have hL_dvd : L m ∣ P_med := nat_prod_dvd_of_pairwise_coprime
      (fun p hp q hq hne ↦ (Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1)).mpr hne)
      (fun p hp ↦ by
        rcases Finset.mem_sdiff.mp hp with ⟨hpm, hpQ⟩
        have hp' := Nat.prime_of_mem_primeFactors hpm
        exact hPm_all p hp' ((Nat.le_of_dvd hm1 (Nat.dvd_of_mem_primeFactors hpm)).trans hmR)
          fun hd ↦ hpQ (Nat.mem_primeFactors.mpr ⟨hp', hd, by omega⟩))
    refine ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hL_dvd, hPm.ne_zero⟩,
      (Nat.le_of_dvd hm1 hLm).trans hmR⟩, hLm, fun p hp ↦ ?_⟩
    have hpm := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.dvd_of_mem_primeFactors hp).trans (Nat.div_dvd_of_dvd hLm), by omega⟩
    by_cases hpQ : p ∈ Q.primeFactors
    · exact Finset.mem_union_left _ hpQ
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        Finset.dvd_prod_of_mem id (Finset.mem_sdiff.mpr ⟨hpm, hpQ⟩),
        ne_zero_of_dvd_ne_zero (by omega) hLm⟩)
  rw [← Finset.sum_fiberwise_of_maps_to fun m hm ↦ (hL_mem m hm).1, Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  have hr0 : r ≠ 0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hr).1).ne'
  have hcop_rQ : r.Coprime Q := hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1)
  have hr_sq : Squarefree r := hPm.squarefree_of_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := ((Finset.Icc 1 R₂).filter fun u : ℕ ↦
      u.primeFactors ⊆ Q.primeFactors ∪ r.primeFactors).image (r * ·)) (fun m hm ↦ ?_)
    fun _ _ _ ↦ by positivity).trans ?_
  · rcases Finset.mem_filter.mp hm with ⟨hmIcc, hL_eq⟩
    rcases hL_mem m hmIcc with ⟨_, hLm, hu_pf⟩; rw [hL_eq] at hLm hu_pf
    have hm_mul : r * (m / r) = m := Nat.mul_div_cancel' hLm
    exact Finset.mem_image.mpr ⟨m / r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, mul_zero] at hm_mul; have := (Finset.mem_Icc.mp hmIcc).1; omega,
        (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hr0)).trans
          (hm_mul.symm ▸ (Finset.mem_Icc.mp hmIcc).2)⟩, hu_pf⟩, hm_mul⟩
  rw [Finset.sum_image fun x _ x' _ hxx ↦ mul_left_cancel₀ hr0 hxx,
    Finset.sum_congr rfl fun u _ ↦ by push_cast; rw [mul_inv], ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_inv_primeFactors_subset_le (fun p hp ↦ by
      rcases Finset.mem_union.mp hp with hpQ | hpr <;> exact Nat.prime_of_mem_primeFactors ‹_›) R₂)
    (by positivity)).trans (le_of_eq ?_)
  have htot := prod_primeFactors_inv_one_sub_inv_eq_div_totient hQ
  rw [Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop_rQ.symm), htot]
  have hr_eq : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hr_sq]
  have hr_prod : (r : ℝ)⁻¹ * (∏ p ∈ r.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) =
      ∏ p ∈ r.primeFactors, (1 / ((p : ℝ) - 1)) := by
    rw [hr_eq, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [← mul_assoc, mul_comm ((r : ℝ)⁻¹), mul_assoc, hr_prod]

private lemma sq_divisors_prod_expand (f : ℕ → ℝ) {W' : ℕ} (hW' : Squarefree W') :
    (∑ e ∈ W'.divisors, ∏ p ∈ e.primeFactors, f p) = ∏ p ∈ W'.primeFactors, (1 + f p) := by
  have hbij : W'.divisors = W'.primeFactors.powerset.image (fun T ↦ ∏ p ∈ T, p) := by
    ext e; simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨heW, _⟩
      refine ⟨e.primeFactors, fun p hp ↦ Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans heW, hW'.ne_zero⟩,
        Nat.prod_primeFactors_of_squarefree (hW'.squarefree_of_dvd heW)⟩
    · rintro ⟨T, hT, rfl⟩
      refine ⟨?_, hW'.ne_zero⟩
      calc ∏ p ∈ T, p ∣ ∏ p ∈ W'.primeFactors, p := Finset.prod_dvd_prod_of_subset T W'.primeFactors id hT
        _ = W' := Nat.prod_primeFactors_of_squarefree hW'
  have hpf_prod : ∀ T ∈ W'.primeFactors.powerset, (∏ p ∈ T, p).primeFactors = T := fun T hT ↦ by
    have hT' := Finset.mem_powerset.mp hT
    ext p; simp only [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hdvd
      have hqP := Nat.prime_of_mem_primeFactors (hT' hq)
      rwa [(Nat.prime_dvd_prime_iff_eq hp hqP).mp hpq]
    · intro hp
      exact ⟨Nat.prime_of_mem_primeFactors (hT' hp), Finset.dvd_prod_of_mem id hp,
        (Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors (hT' hq)).pos).ne'⟩
  have hinj : Set.InjOn (fun T : Finset ℕ ↦ ∏ p ∈ T, p) (W'.primeFactors.powerset : Set (Finset ℕ)) :=
    fun T₁ hT₁ T₂ hT₂ heq ↦ by
      dsimp only at heq
      rw [← hpf_prod T₁ hT₁, ← hpf_prod T₂ hT₂, heq]
  rw [hbij, Finset.sum_image hinj, Finset.sum_congr rfl fun T hT ↦ by rw [hpf_prod T hT],
    Finset.prod_one_add]

private lemma two_pow_primeFactors_le_divisors {k : ℕ} (hk : Squarefree k) :
    2 ^ k.primeFactors.card ≤ k.divisors.card := by
  have hmaps : ∀ S ∈ k.primeFactors.powerset, (∏ p ∈ S, p) ∈ k.divisors := fun S hS ↦
    Nat.mem_divisors.mpr ⟨by
      calc ∏ p ∈ S, p ∣ ∏ p ∈ k.primeFactors, p :=
            Finset.prod_dvd_prod_of_subset S k.primeFactors id (Finset.mem_powerset.mp hS)
        _ = k := Nat.prod_primeFactors_of_squarefree hk, hk.ne_zero⟩
  have hinj : Set.InjOn (fun S : Finset ℕ ↦ ∏ p ∈ S, p) (k.primeFactors.powerset : Set (Finset ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    have hpf : ∀ S ∈ k.primeFactors.powerset, (∏ p ∈ S, p).primeFactors = S := fun S hS ↦ by
      have hS' := Finset.mem_powerset.mp hS
      ext p; simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hdvd, _⟩
        obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hdvd
        rwa [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (hS' hq))).mp hpq]
      · intro hp
        exact ⟨Nat.prime_of_mem_primeFactors (hS' hp), Finset.dvd_prod_of_mem id hp,
          (Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors (hS' hq)).pos).ne'⟩
    dsimp only at heq
    rw [← hpf S₁ hS₁, ← hpf S₂ hS₂, heq]
  calc 2 ^ k.primeFactors.card = k.primeFactors.powerset.card := (Finset.card_powerset _).symm
    _ ≤ k.divisors.card := Finset.card_le_card_of_injOn _ hmaps hinj

/-! ### 3. Pointwise Two-Regime Selberg Bound (Fixed Parameters) -/

private def twoRegimeF (M d a W P_med n : ℕ) : ℕ :=
  ((M * d * n + a).gcd P_med) * (((M * d * n + a) * (M * d * n + a - 1)).gcd W)

private def twoRegimeNu (W : ℕ) : ArithmeticFunction ℝ where
  toFun k := if k = 0 then 0 else ((2 : ℝ) ^ (k.gcd W).primeFactors.card) / (k : ℝ)
  map_zero' := rfl

private lemma twoRegimeNu_isMultiplicative (W : ℕ) (hW : 0 < W) :
    (twoRegimeNu W).IsMultiplicative := by
  refine ⟨by simp [twoRegimeNu], fun {k₁ k₂} hcop12 ↦ ?_⟩
  rcases eq_or_ne k₁ 0 with rfl | hk₁; · simp [twoRegimeNu]
  rcases eq_or_ne k₂ 0 with rfl | hk₂; · simp [twoRegimeNu]
  simp only [twoRegimeNu, ArithmeticFunction.coe_mk, hk₁, hk₂, mul_ne_zero hk₁ hk₂, ↓reduceIte]
  have hgcd : (k₁ * k₂).gcd W = (k₁.gcd W) * (k₂.gcd W) := by
    rw [Nat.gcd_comm, hcop12.gcd_mul W, Nat.gcd_comm W, Nat.gcd_comm W]
  have hcop_g : (k₁.gcd W).Coprime (k₂.gcd W) :=
    (hcop12.coprime_dvd_left (Nat.gcd_dvd_left _ _)).coprime_dvd_right (Nat.gcd_dvd_left _ _)
  have hg1 : k₁.gcd W ≠ 0 := (Nat.gcd_pos_of_pos_right k₁ hW).ne'
  have hg2 : k₂.gcd W ≠ 0 := (Nat.gcd_pos_of_pos_right k₂ hW).ne'
  rw [hgcd, Nat.primeFactors_mul hg1 hg2,
    Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hcop_g), pow_add,
    Nat.cast_mul]; field_simp

private def twoRegimeSieve {M b d a P_med : ℕ} (h2M : 2 ∣ M)
    (hPm_sq : Squarefree P_med) (hWPm : (siftProd M b).Coprime P_med) (y : ℝ) : BoundingSieve where
  support := (Finset.Icc 1 ⌊y⌋₊).image (twoRegimeF M d a (siftProd M b) P_med)
  prodPrimes := siftProd M b * P_med
  prodPrimes_squarefree := Nat.squarefree_mul_iff.mpr ⟨hWPm, siftProd_squarefree M b, hPm_sq⟩
  weights m := (((Finset.Icc 1 ⌊y⌋₊).filter fun n ↦ twoRegimeF M d a (siftProd M b) P_med n = m).card : ℝ)
  weights_nonneg _ := Nat.cast_nonneg _
  totalMass := y
  nu := twoRegimeNu (siftProd M b)
  nu_mult := twoRegimeNu_isMultiplicative (siftProd M b) (siftProd_pos M b)
  nu_pos_of_prime p hp _ := by
    simp only [twoRegimeNu, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte]
    exact div_pos (pow_pos two_pos _) (Nat.cast_pos.mpr hp.pos)
  nu_lt_one_of_prime p hp hpP := by
    simp only [twoRegimeNu, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte]
    rw [div_lt_one (Nat.cast_pos.mpr hp.pos)]
    rcases hp.dvd_mul.mp hpP with hpW | hpPm
    · have h3 : 3 ≤ p := three_le_of_mem_primeFactors_siftProd h2M
        (Nat.mem_primeFactors.mpr ⟨hp, hpW, (siftProd_squarefree M b).ne_zero⟩)
      rw [Nat.gcd_eq_left hpW, hp.primeFactors, Finset.card_singleton, pow_one]
      exact_mod_cast (show 2 < p by omega)
    · have hnotW : ¬ p ∣ siftProd M b := fun h ↦ hp.ne_one (Nat.eq_one_of_dvd_coprimes hWPm h hpPm)
      rw [(hp.coprime_iff_not_dvd.mpr hnotW).gcd_eq_one, Nat.primeFactors_one,
        Finset.card_empty, pow_zero]
      exact_mod_cast hp.one_lt

private lemma twoRegimeSieve_double_rem_le {M b d a P_med R : ℕ} {y : ℝ}
    (h2M : 2 ∣ M) (hPm_sq : Squarefree P_med) (hWPm : (siftProd M b).Coprime P_med)
    (hcop_P_Md : (siftProd M b * P_med).Coprime (M * d)) (ha_pos : 1 ≤ a) (hy_pos : 0 < y) :
    let s := twoRegimeSieve (d := d) (a := a) h2M hPm_sq hWPm y
    (∑ d₁ ∈ s.prodPrimes.divisors with d₁ ≤ R,
      ∑ d₂ ∈ s.prodPrimes.divisors with d₂ ≤ R, |s.rem (d₁.lcm d₂)|) ≤
    ((R : ℝ) * (Real.log (R : ℝ) + 1)) ^ 2 := by
  intro s
  set W := siftProd M b
  set P := W * P_med
  have hW_sq : Squarefree W := siftProd_squarefree M b
  have hP_sq : Squarefree P := s.prodPrimes_squarefree
  have hrem_k : ∀ k : ℕ, k ∣ P → |s.rem k| ≤ (2 : ℝ) ^ (k.gcd W).primeFactors.card := by
    intro k hkP
    have hk0 : k ≠ 0 := ne_zero_of_dvd_ne_zero hP_sq.ne_zero hkP
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hmult_eq : s.multSum k =
        (((Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦
          k.gcd W ∣ (M * d * n + a) * (M * d * n + a - 1) ∧
          k.gcd P_med ∣ M * d * n + a).card : ℝ) := by
      rw [BoundingSieve.multSum, ← Finset.sum_filter]; dsimp only [s, twoRegimeSieve]
      have hiff : ∀ n : ℕ, k ∣ twoRegimeF M d a W P_med n ↔
          k.gcd W ∣ (M * d * n + a) * (M * d * n + a - 1) ∧
          k.gcd P_med ∣ M * d * n + a := fun n ↦ by
        have hk_split : (k.gcd W) * (k.gcd P_med) = k := by
          have hc : (k.gcd W).Coprime (k.gcd P_med) :=
            (hWPm.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
          apply Nat.dvd_antisymm
          · exact hc.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
          · have hdiv : k / k.gcd W ∣ P_med := by
              have hc2 : (k / k.gcd W).Coprime (W / k.gcd W) :=
                Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right k (siftProd_pos M b))
              have hd1 : k / k.gcd W ∣ (W / k.gcd W) * P_med :=
                (mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_right k (siftProd_pos M b)).ne').mp <| by
                  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), ← mul_assoc,
                    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
                  exact hkP
              exact hc2.dvd_of_dvd_mul_left hd1
            calc k = k.gcd W * (k / k.gcd W) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
              _ ∣ k.gcd W * k.gcd P_med :=
                Nat.mul_dvd_mul_left _ (Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) hdiv)
        dsimp only [twoRegimeF]
        constructor
        · intro h
          have hcop1 : (k.gcd W).Coprime ((M * d * n + a).gcd P_med) :=
            (hWPm.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
          have hcop2 : (k.gcd P_med).Coprime (((M * d * n + a) * (M * d * n + a - 1)).gcd W) :=
            (hWPm.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
          exact ⟨(hcop1.dvd_of_dvd_mul_left ((Nat.gcd_dvd_left k W).trans h)).trans (Nat.gcd_dvd_left _ _),
            (hcop2.dvd_of_dvd_mul_right ((Nat.gcd_dvd_left k P_med).trans h)).trans (Nat.gcd_dvd_left _ _)⟩
        · rintro ⟨h1, h2⟩
          rw [← hk_split, mul_comm (k.gcd W)]
          exact Nat.mul_dvd_mul (Nat.dvd_gcd h2 (Nat.gcd_dvd_right _ _))
            (Nat.dvd_gcd h1 (Nat.gcd_dvd_right _ _))
      let A := (Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦
        k.gcd W ∣ (M * d * n + a) * (M * d * n + a - 1) ∧ k.gcd P_med ∣ M * d * n + a
      rw [Finset.card_eq_sum_card_image (twoRegimeF M d a W P_med) A, Nat.cast_sum]
      have himg : ((Finset.Icc 1 ⌊y⌋₊).image (twoRegimeF M d a W P_med)).filter (k ∣ ·) =
          A.image (twoRegimeF M d a W P_med) := by
        ext m; simp only [A, Finset.mem_filter, Finset.mem_image]
        exact ⟨fun ⟨⟨n, hn, hFn⟩, hk⟩ ↦ ⟨n, ⟨hn, (hiff n).mp (hFn ▸ hk)⟩, hFn⟩,
          fun ⟨n, ⟨hn, hk⟩, hFn⟩ ↦ ⟨⟨n, hn, hFn⟩, hFn ▸ (hiff n).mpr hk⟩⟩
      rw [himg]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      obtain ⟨n₀, hn₀, hFn₀⟩ := Finset.mem_image.mp hm
      have hk₀ := (Finset.mem_filter.mp hn₀).2
      congr 1; congr 1; ext n; simp only [A, Finset.mem_filter]
      exact ⟨fun ⟨hn, hFn⟩ ↦ ⟨⟨hn, (hiff n).mp (hFn ▸ hFn₀ ▸ (hiff n₀).mpr hk₀)⟩, hFn⟩,
        fun ⟨⟨hn, _⟩, hFn⟩ ↦ ⟨hn, hFn⟩⟩
    let S_k := (Finset.range k).filter fun x : ℕ ↦
      k.gcd W ∣ (M * d * x + a) * (M * d * x + a - 1) ∧ k.gcd P_med ∣ M * d * x + a
    have hSk_card : S_k.card = 2 ^ (k.gcd W).primeFactors.card :=
      card_two_regime_roots hW_sq hPm_sq hWPm hcop_P_Md ha_pos hkP
    have hfiber : ((Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦
        k.gcd W ∣ (M * d * n + a) * (M * d * n + a - 1) ∧ k.gcd P_med ∣ M * d * n + a).card =
        ∑ r ∈ S_k, ((Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦ n % k = r).card := by
      have hmaps : ∀ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n : ℕ ↦
          k.gcd W ∣ (M * d * n + a) * (M * d * n + a - 1) ∧ k.gcd P_med ∣ M * d * n + a),
          n % k ∈ S_k := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨_, h1, h2⟩
        have hmod : ∀ {g : ℕ}, g ∣ k →
            (g ∣ M * d * n + a → g ∣ M * d * (n % k) + a) ∧
            (g ∣ (M * d * n + a) * (M * d * n + a - 1) →
              g ∣ (M * d * (n % k) + a) * (M * d * (n % k) + a - 1)) := by
          intro g hgk
          have hcon : M * d * (n % k) + a ≡ M * d * n + a [MOD g] :=
            (((Nat.mod_modEq n k).of_dvd hgk).mul_left (M * d)).add_right a
          have hcon2 : M * d * (n % k) + a - 1 ≡ M * d * n + a - 1 [MOD g] := by
            have h' : M * d * (n % k) + (a - 1) ≡ M * d * n + (a - 1) [MOD g] :=
              (((Nat.mod_modEq n k).of_dvd hgk).mul_left (M * d)).add_right (a - 1)
            simpa only [show M * d * (n % k) + a - 1 = M * d * (n % k) + (a - 1) by omega,
              show M * d * n + a - 1 = M * d * n + (a - 1) by omega] using h'
          exact ⟨(Nat.ModEq.dvd_iff hcon dvd_rfl).mpr,
            (Nat.ModEq.dvd_iff (hcon.mul hcon2) dvd_rfl).mpr⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hk1),
          (hmod (Nat.gcd_dvd_left _ _)).2 h1, (hmod (Nat.gcd_dvd_left _ _)).1 h2⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      congr 1; ext n; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hnI, _⟩, hnr⟩; exact ⟨hnI, hnr⟩
      · rintro ⟨hnI, hnr⟩
        rcases Finset.mem_filter.mp hr with ⟨_, h1, h2⟩
        have hmod : ∀ {g : ℕ}, g ∣ k →
            (g ∣ M * d * r + a → g ∣ M * d * n + a) ∧
            (g ∣ (M * d * r + a) * (M * d * r + a - 1) →
              g ∣ (M * d * n + a) * (M * d * n + a - 1)) := by
          intro g hgk
          have hcon : M * d * r + a ≡ M * d * n + a [MOD g] := by
            rw [← hnr]; exact (((Nat.mod_modEq n k).of_dvd hgk).mul_left (M * d)).add_right a
          have hcon2 : M * d * r + a - 1 ≡ M * d * n + a - 1 [MOD g] := by
            have h' : M * d * r + (a - 1) ≡ M * d * n + (a - 1) [MOD g] := by
              rw [← hnr]; exact (((Nat.mod_modEq n k).of_dvd hgk).mul_left (M * d)).add_right (a - 1)
            simpa only [show M * d * r + a - 1 = M * d * r + (a - 1) by omega,
              show M * d * n + a - 1 = M * d * n + (a - 1) by omega] using h'
          exact ⟨(Nat.ModEq.dvd_iff hcon dvd_rfl).mp,
            (Nat.ModEq.dvd_iff (hcon.mul hcon2) dvd_rfl).mp⟩
        exact ⟨⟨hnI, (hmod (Nat.gcd_dvd_left _ _)).2 h1, (hmod (Nat.gcd_dvd_left _ _)).1 h2⟩, hnr⟩
    rw [BoundingSieve.rem, hmult_eq, hfiber, Nat.cast_sum]
    have hmain_eq : s.nu k * s.totalMass = ∑ _r ∈ S_k, (y / (k : ℝ)) := by
      dsimp only [s, twoRegimeSieve, twoRegimeNu]; simp only [ArithmeticFunction.coe_mk, hk0, ↓reduceIte]
      rw [Finset.sum_const, nsmul_eq_mul, hSk_card]; push_cast; ring
    rw [hmain_eq, ← Finset.sum_sub_distrib]
    calc |∑ r ∈ S_k, ((((Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦ n % k = r).card : ℝ) - y / (k : ℝ))|
        ≤ ∑ r ∈ S_k, |(((Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦ n % k = r).card : ℝ) - y / (k : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ S_k, (1 : ℝ) := Finset.sum_le_sum fun r hr ↦
          abs_card_Icc_mod_sub_div_le_one hy_pos.le hk1 (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
      _ = (2 : ℝ) ^ (k.gcd W).primeFactors.card := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, hSk_card]; push_cast; rfl
  have hterm : ∀ d₁ ∈ s.prodPrimes.divisors.filter (· ≤ R),
      ∀ d₂ ∈ s.prodPrimes.divisors.filter (· ≤ R),
        |s.rem (d₁.lcm d₂)| ≤ (d₁.divisors.card : ℝ) * (d₂.divisors.card : ℝ) := by
    intro d₁ hd₁ d₂ hd₂
    have hd₁P := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1
    have hd₂P := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1
    refine (hrem_k _ (Nat.lcm_dvd hd₁P hd₂P)).trans ?_
    have hpf_sub : ((d₁.lcm d₂).gcd W).primeFactors ⊆ d₁.primeFactors ∪ d₂.primeFactors := by
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hpd := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left _ _)
      rcases hp'.dvd_mul.mp (hpd.trans (Nat.lcm_dvd_mul d₁ d₂)) with h1 | h2
      · exact Finset.mem_union_left _
          (Nat.mem_primeFactors.mpr ⟨hp', h1, ne_zero_of_dvd_ne_zero hP_sq.ne_zero hd₁P⟩)
      · exact Finset.mem_union_right _
          (Nat.mem_primeFactors.mpr ⟨hp', h2, ne_zero_of_dvd_ne_zero hP_sq.ne_zero hd₂P⟩)
    have hcard_le : ((d₁.lcm d₂).gcd W).primeFactors.card ≤
        d₁.primeFactors.card + d₂.primeFactors.card :=
      (Finset.card_le_card hpf_sub).trans (Finset.card_union_le _ _)
    have h1 : (2 : ℝ) ^ ((d₁.lcm d₂).gcd W).primeFactors.card ≤
        (2 : ℝ) ^ (d₁.primeFactors.card + d₂.primeFactors.card) :=
      pow_le_pow_right₀ one_le_two hcard_le
    rw [pow_add] at h1
    exact h1.trans (mul_le_mul
      (by exact_mod_cast two_pow_primeFactors_le_divisors (hP_sq.squarefree_of_dvd hd₁P))
      (by exact_mod_cast two_pow_primeFactors_le_divisors (hP_sq.squarefree_of_dvd hd₂P))
      (by positivity) (by positivity))
  have hsub : s.prodPrimes.divisors.filter (· ≤ R) ⊆ Finset.Icc 1 R := fun k hk ↦
    Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (Finset.mem_filter.mp hk).1,
      (Finset.mem_filter.mp hk).2⟩
  set S_div := s.prodPrimes.divisors.filter (· ≤ R)
  have hsum1 : (∑ d₁ ∈ S_div, ∑ d₂ ∈ S_div, |s.rem (d₁.lcm d₂)|) ≤
      (∑ k ∈ S_div, (k.divisors.card : ℝ)) ^ 2 := by
    calc (∑ d₁ ∈ S_div, ∑ d₂ ∈ S_div, |s.rem (d₁.lcm d₂)|)
        ≤ ∑ d₁ ∈ S_div, ∑ d₂ ∈ S_div, (d₁.divisors.card : ℝ) * (d₂.divisors.card : ℝ) :=
          Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum fun d₂ hd₂ ↦ hterm d₁ hd₁ d₂ hd₂
      _ = (∑ k ∈ S_div, (k.divisors.card : ℝ)) ^ 2 := by rw [sq, Finset.sum_mul_sum]
  have hsum2 : (∑ k ∈ S_div, (k.divisors.card : ℝ)) ≤ (R : ℝ) * (Real.log (R : ℝ) + 1) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _).trans
      (sum_Icc_card_divisors_le R)
  exact hsum1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hsum2 2)

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (t : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ t = ∏ i ∈ s, (f i) ^ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u hau ih =>
    rw [Finset.prod_insert hau, Finset.prod_insert hau,
      Real.mul_rpow (hf a (Finset.mem_insert_self a u))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u hau ih =>
    rw [Finset.prod_insert hau, Finset.prod_insert hau]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a u))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a u)).trans (hfg a (Finset.mem_insert_self a u)))

private lemma twoRegimeSieve_selbergSum_ge {M b d a P_med R R₁ : ℕ} {y δ : ℝ}
    (hM : 1 ≤ M) (h2M : 2 ∣ M) (hd_prime : d.Prime) (hcop_dM : d.Coprime M)
    (hb3 : 3 ≤ b) (hR₁ : 2 ≤ R₁) (hδ1 : δ < 1)
    (hPm_sq : Squarefree P_med) (hWPm : (siftProd M b).Coprime P_med)
    (hcop_P_Md : (siftProd M b * P_med).Coprime (M * d))
    (hPm_pf : ∀ {p : ℕ}, p ∈ P_med.primeFactors ↔ p.Prime ∧ b < p ∧ p ≤ R ∧ p ≠ d)
    (hrank_pt : (R₁ : ℝ) ^ (-(1 / Real.log (b : ℝ))) *
      Real.exp (6 * (Real.log (b : ℝ) + 1)) ≤ δ) :
    let s := twoRegimeSieve (d := d) (a := a) h2M hPm_sq hWPm y
    (1 - δ) * (((M.totient : ℝ) * ((d : ℝ) - 1)) / (((M : ℝ) * d) * siftDensity M b)) *
      Real.log (((R / R₁ : ℕ) : ℝ) + 1) ≤ s.selbergSum R := by
  intro s
  set W := siftProd M b
  set P := W * P_med
  set R₂ := R / R₁
  have hW_sq : Squarefree W := siftProd_squarefree M b
  have hMd_pos : 0 < M * d := Nat.mul_pos hM hd_prime.pos
  have hMd_posR : (0 : ℝ) < (M : ℝ) * d := mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hd_prime.pos)
  have hselbergTerms_W : ∀ e : ℕ, e ∣ W →
      s.selbergTerms e = ∏ p ∈ e.primeFactors, ((2 : ℝ) / ((p : ℝ) - 2)) := fun e he ↦ by
    have he0 : e ≠ 0 := ne_zero_of_dvd_ne_zero hW_sq.ne_zero he
    have he_eq : (e : ℝ) = ∏ p ∈ e.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (hW_sq.squarefree_of_dvd he)]
    have hnu_e : s.nu e = ∏ p ∈ e.primeFactors, ((2 : ℝ) / (p : ℝ)) := by
      dsimp only [s, twoRegimeSieve, twoRegimeNu]
      simp only [ArithmeticFunction.coe_mk, he0, ↓reduceIte]
      rw [show siftProd M b = W from rfl, Nat.gcd_eq_left he, he_eq,
        ← Finset.prod_const (b := (2 : ℝ)), ← Finset.prod_div_distrib]
    rw [BoundingSieve.selbergTerms_apply, hnu_e, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hpW : p ∣ W := (Nat.dvd_of_mem_primeFactors hp).trans he
    have h3 : (3 : ℝ) ≤ p := by
      exact_mod_cast three_le_of_mem_primeFactors_siftProd h2M
        (Nat.mem_primeFactors.mpr ⟨hpP, hpW, hW_sq.ne_zero⟩)
    have hnu_p : s.nu p = 2 / (p : ℝ) := by
      dsimp only [s, twoRegimeSieve, twoRegimeNu]
      simp only [ArithmeticFunction.coe_mk, hpP.ne_zero, ↓reduceIte]
      rw [Nat.gcd_eq_left hpW, hpP.primeFactors, Finset.card_singleton, pow_one]
    rw [hnu_p]
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp
  have hselbergTerms_Pm : ∀ r : ℕ, r ∣ P_med →
      s.selbergTerms r = ∏ p ∈ r.primeFactors, (1 / ((p : ℝ) - 1)) := fun r hr ↦ by
    have hr0 : r ≠ 0 := ne_zero_of_dvd_ne_zero hPm_sq.ne_zero hr
    have hr_eq : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (hPm_sq.squarefree_of_dvd hr)]
    have hnu_r : s.nu r = ∏ p ∈ r.primeFactors, ((1 : ℝ) / (p : ℝ)) := by
      dsimp only [s, twoRegimeSieve, twoRegimeNu]
      simp only [ArithmeticFunction.coe_mk, hr0, ↓reduceIte]
      rw [show siftProd M b = W from rfl, (hWPm.symm.coprime_dvd_left hr).gcd_eq_one,
        Nat.primeFactors_one, Finset.card_empty, pow_zero, hr_eq]
      simp [one_div, Finset.prod_inv_distrib]
    rw [BoundingSieve.selbergTerms_apply, hnu_r, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hpPm : p ∣ P_med := (Nat.dvd_of_mem_primeFactors hp).trans hr
    have hnotW : ¬ p ∣ W := fun h ↦ hpP.ne_one (Nat.eq_one_of_dvd_coprimes hWPm h hpPm)
    have hnu_p : s.nu p = 1 / (p : ℝ) := by
      dsimp only [s, twoRegimeSieve, twoRegimeNu]
      simp only [ArithmeticFunction.coe_mk, hpP.ne_zero, ↓reduceIte]
      rw [(hpP.coprime_iff_not_dvd.mpr hnotW).gcd_eq_one, Nat.primeFactors_one,
        Finset.card_empty, pow_zero]
    rw [hnu_p]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have hselberg_fac :
      (∑ e ∈ W.divisors with e ≤ R₁, s.selbergTerms e) *
        (∑ r ∈ P_med.divisors with r ≤ R₂, s.selbergTerms r) ≤ s.selbergSum R := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product', BoundingSieve.selbergSum_def]
    set S_prod := (W.divisors.filter (· ≤ R₁)) ×ˢ (P_med.divisors.filter (· ≤ R₂))
    have hinj : Set.InjOn (fun x : ℕ × ℕ ↦ x.1 * x.2) (S_prod : Set (ℕ × ℕ)) := by
      intro x hx y hy hxy; dsimp only at hxy
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hx) with ⟨hx1, hx2⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hy) with ⟨hy1, hy2⟩
      have hgcd : ∀ {e r : ℕ}, e ∣ W → r ∣ P_med → (e * r).gcd W = e := fun he hr ↦ by
        rw [Nat.gcd_comm, (hWPm.symm.coprime_dvd_left hr).gcd_mul_right_cancel_right,
          Nat.gcd_comm, Nat.gcd_eq_left he]
      have hx1_eq : x.1 = y.1 := by
        rw [← hgcd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hx1).1)
              (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hx2).1),
            ← hgcd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hy1).1)
              (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hy2).1), hxy]
      exact Prod.ext hx1_eq
        (mul_left_cancel₀ (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hx1).1).ne' (hx1_eq ▸ hxy))
    have hmul_eq : (∑ x ∈ S_prod, s.selbergTerms x.1 * s.selbergTerms x.2) =
        ∑ x ∈ S_prod, s.selbergTerms (x.1 * x.2) :=
      Finset.sum_congr rfl fun x hx ↦ (s.selbergTerms_isMultiplicative.map_mul_of_coprime
        ((hWPm.coprime_dvd_left (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).1)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).1))).symm
    change (∑ x ∈ S_prod, s.selbergTerms x.1 * s.selbergTerms x.2) ≤ _
    rw [hmul_eq, ← Finset.sum_image hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k hk _ ↦
      (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk).1)).le
    rcases Finset.mem_image.mp hk with ⟨⟨e, r⟩, her, rfl⟩
    rcases Finset.mem_product.mp her with ⟨he, hr⟩
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨mul_dvd_mul
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1)
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1), s.prodPrimes_squarefree.ne_zero⟩, ?_⟩
    calc e * r ≤ R₁ * R₂ := Nat.mul_le_mul (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hr).2
      _ ≤ R := Nat.mul_div_le R R₁
  set PW : ℝ := ∏ p ∈ W.primeFactors, ((p : ℝ) / ((p : ℝ) - 2))
  have hPW_pos : 0 < PW := Finset.prod_pos fun p hp ↦ by
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast three_le_of_mem_primeFactors_siftProd h2M hp
    have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity
  have hfull_W : ∑ e ∈ W.divisors, s.selbergTerms e = PW := by
    rw [Finset.sum_congr rfl fun e he ↦ hselbergTerms_W e (Nat.dvd_of_mem_divisors he),
      sq_divisors_prod_expand _ hW_sq]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast three_le_of_mem_primeFactors_siftProd h2M hp
    have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp; ring
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  set t : ℝ := 1 / Real.log (b : ℝ)
  have ht_pos : 0 < t := one_div_pos.mpr hlogb_pos
  have htail_W : (∑ e ∈ W.divisors with R₁ < e, s.selbergTerms e) ≤ δ * PW := by
    have h1 : (∑ e ∈ W.divisors with R₁ < e, s.selbergTerms e) ≤
        (R₁ : ℝ) ^ (-t) * ∑ e ∈ W.divisors, s.selbergTerms e * (e : ℝ) ^ t := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun e he ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e he _ ↦
          mul_nonneg (by positivity)
            (mul_nonneg (s.selbergTerms_pos ((Nat.dvd_of_mem_divisors he).trans (dvd_mul_right W P_med))).le
              (by positivity)))
      rcases Finset.mem_filter.mp he with ⟨heW, heR⟩
      have hR₁_pos : (0 : ℝ) < R₁ := by exact_mod_cast (by omega : 0 < R₁)
      have he_gt : (R₁ : ℝ) ≤ (e : ℝ) := by exact_mod_cast heR.le
      have hpow1 : (1 : ℝ) ≤ (R₁ : ℝ) ^ (-t) * (e : ℝ) ^ t := by
        rw [Real.rpow_neg hR₁_pos.le, ← div_eq_inv_mul, one_le_div (by positivity)]
        exact Real.rpow_le_rpow hR₁_pos.le he_gt ht_pos.le
      have hst_nn := (s.selbergTerms_pos ((Nat.dvd_of_mem_divisors heW).trans (dvd_mul_right W P_med))).le
      calc s.selbergTerms e = 1 * s.selbergTerms e := (one_mul _).symm
        _ ≤ ((R₁ : ℝ) ^ (-t) * (e : ℝ) ^ t) * s.selbergTerms e :=
            mul_le_mul_of_nonneg_right hpow1 hst_nn
        _ = (R₁ : ℝ) ^ (-t) * (s.selbergTerms e * (e : ℝ) ^ t) := by ring
    have h2 : (∑ e ∈ W.divisors, s.selbergTerms e * (e : ℝ) ^ t) =
        ∏ p ∈ W.primeFactors, (1 + (2 : ℝ) * (p : ℝ) ^ t / ((p : ℝ) - 2)) := by
      have hterm : ∀ e ∈ W.divisors, s.selbergTerms e * (e : ℝ) ^ t =
          ∏ p ∈ e.primeFactors, ((2 : ℝ) * (p : ℝ) ^ t / ((p : ℝ) - 2)) := fun e he ↦ by
        have heW := Nat.dvd_of_mem_divisors he
        rw [hselbergTerms_W e heW]
        have he_eq : (e : ℝ) = ∏ p ∈ e.primeFactors, (p : ℝ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (hW_sq.squarefree_of_dvd heW)]
        rw [he_eq, finset_prod_rpow _ _ _ (fun p _ ↦ Nat.cast_nonneg p),
          ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun p _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, sq_divisors_prod_expand _ hW_sq]
    have h3 : (∏ p ∈ W.primeFactors, (1 + (2 : ℝ) * (p : ℝ) ^ t / ((p : ℝ) - 2))) ≤
        PW * Real.exp (6 * (Real.log (b : ℝ) + 1)) := by
      have hPW_fac : (∏ p ∈ W.primeFactors, (1 + (2 : ℝ) * (p : ℝ) ^ t / ((p : ℝ) - 2))) ≤
          PW * ∏ p ∈ W.primeFactors, Real.exp (6 / ((p : ℝ) - 2)) := by
        dsimp only [PW]; rw [← Finset.prod_mul_distrib]
        refine prod_le_prod_real W.primeFactors _ _ (fun p hp ↦ by
          have h3p : (3 : ℝ) ≤ p := by exact_mod_cast three_le_of_mem_primeFactors_siftProd h2M hp
          have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
          positivity) fun p hp ↦ ?_
        have h3p : (3 : ℝ) ≤ p := by exact_mod_cast three_le_of_mem_primeFactors_siftProd h2M hp
        have hpb : (p : ℝ) ≤ b := by exact_mod_cast (mem_primeFactors_siftProd.mp hp).2.1
        have hp2_pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
        have hpt : (p : ℝ) ^ t ≤ 3 := by
          rw [Real.rpow_def_of_pos (by linarith)]
          have hle1 : Real.log (p : ℝ) * t ≤ 1 := by
            dsimp only [t]; rw [mul_one_div, div_le_one hlogb_pos]
            exact Real.log_le_log (by linarith) hpb
          exact (Real.exp_le_exp.mpr hle1).trans (by linarith [Real.exp_one_lt_d9])
        have hexp_ge : 1 + 6 / ((p : ℝ) - 2) ≤ Real.exp (6 / ((p : ℝ) - 2)) := by
          linarith [Real.add_one_le_exp (6 / ((p : ℝ) - 2))]
        have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 2) := by rw [one_le_div hp2_pos]; linarith
        calc 1 + 2 * (p : ℝ) ^ t / ((p : ℝ) - 2)
            ≤ 1 + 6 / ((p : ℝ) - 2) := by gcongr; linarith
          _ ≤ ((p : ℝ) / ((p : ℝ) - 2)) * (1 + 6 / ((p : ℝ) - 2)) :=
              le_mul_of_one_le_left (by positivity) hp_ge1
          _ ≤ ((p : ℝ) / ((p : ℝ) - 2)) * Real.exp (6 / ((p : ℝ) - 2)) :=
              mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      refine hPW_fac.trans (mul_le_mul_of_nonneg_left ?_ hPW_pos.le)
      rw [← Real.exp_sum]; refine Real.exp_le_exp.mpr ?_
      have hinj : Set.InjOn (fun p : ℕ ↦ p - 2) (W.primeFactors : Set ℕ) := fun a ha c hc hac ↦ by
        have := three_le_of_mem_primeFactors_siftProd h2M ha
        have := three_le_of_mem_primeFactors_siftProd h2M hc
        dsimp only at hac; omega
      have hsub : W.primeFactors.image (fun p : ℕ ↦ p - 2) ⊆ Finset.Icc 1 b := fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
        have := three_le_of_mem_primeFactors_siftProd h2M hp
        have := (mem_primeFactors_siftProd.mp hp).2.1
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsum_eq : (∑ p ∈ W.primeFactors, 6 / ((p : ℝ) - 2)) =
          ∑ k ∈ W.primeFactors.image (fun p : ℕ ↦ p - 2), 6 * ((k : ℝ)⁻¹) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp3 := three_le_of_mem_primeFactors_siftProd h2M hp
        have hc : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by exact_mod_cast Nat.cast_sub (by omega)
        rw [hc, div_eq_mul_inv]
      have hsum_le : (∑ p ∈ W.primeFactors, 6 / ((p : ℝ) - 2)) ≤
          6 * ∑ k ∈ Finset.Icc 1 b, ((k : ℝ)⁻¹) := by
        rw [hsum_eq, Finset.mul_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      linarith [sum_Icc_inv_le_log_add_one b]
    calc (∑ e ∈ W.divisors with R₁ < e, s.selbergTerms e)
        ≤ (R₁ : ℝ) ^ (-t) * ∑ e ∈ W.divisors, s.selbergTerms e * (e : ℝ) ^ t := h1
      _ = (R₁ : ℝ) ^ (-t) * ∏ p ∈ W.primeFactors, (1 + (2 : ℝ) * (p : ℝ) ^ t / ((p : ℝ) - 2)) := by
          rw [h2]
      _ ≤ (R₁ : ℝ) ^ (-t) * (PW * Real.exp (6 * (Real.log (b : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ((R₁ : ℝ) ^ (-t) * Real.exp (6 * (Real.log (b : ℝ) + 1))) * PW := by ring
      _ ≤ δ * PW := mul_le_mul_of_nonneg_right hrank_pt hPW_pos.le
  have hfirst_W : (1 - δ) * PW ≤ ∑ e ∈ W.divisors with e ≤ R₁, s.selbergTerms e := by
    have hpart : (∑ e ∈ W.divisors with e ≤ R₁, s.selbergTerms e) +
        (∑ e ∈ W.divisors with R₁ < e, s.selbergTerms e) = ∑ e ∈ W.divisors, s.selbergTerms e := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h1 h2)]
      congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun h ↦ ?_⟩
      rcases le_or_gt e R₁ with hle | hgt
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, hgt⟩
    linarith [hfull_W, htail_W]
  set Q : ℕ := M * d * W
  have hQ1 : 1 ≤ Q := Nat.mul_pos hMd_pos (siftProd_pos M b)
  have hcop_Pm_Q : P_med.Coprime Q :=
    (hcop_P_Md.coprime_dvd_left (dvd_mul_left P_med W)).mul_right hWPm.symm
  have hPm_all : ∀ p : ℕ, p.Prime → p ≤ R₂ → ¬ p ∣ Q → p ∣ P_med := fun p hp hpR₂ hpQ ↦ by
    have hpM : ¬ p ∣ M := fun h ↦ hpQ (h.trans ((dvd_mul_right M d).trans (dvd_mul_right _ W)))
    have hpd : p ≠ d := fun h ↦ hpQ (h ▸ ((dvd_mul_left d M).trans (dvd_mul_right _ W)))
    have hp_gt_b : b < p := by
      by_contra! hle
      exact hpQ ((Nat.dvd_of_mem_primeFactors (mem_primeFactors_siftProd.mpr ⟨hp, hle, hpM⟩)).trans
        (dvd_mul_left W (M * d)))
    exact Nat.dvd_of_mem_primeFactors (hPm_pf.mpr ⟨hp, hp_gt_b, hpR₂.trans (Nat.div_le_self R R₁), hpd⟩)
  have hsecond_raw := harmonic_lower_med hQ1 hPm_sq hcop_Pm_Q hPm_all
  have hsecond_eq : (∑ r ∈ P_med.divisors with r ≤ R₂, ∏ p ∈ r.primeFactors, (1 / ((p : ℝ) - 1))) =
      ∑ r ∈ P_med.divisors with r ≤ R₂, s.selbergTerms r :=
    Finset.sum_congr rfl fun r hr ↦ (hselbergTerms_Pm r (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1)).symm
  rw [hsecond_eq] at hsecond_raw
  have hcop_Md_W : (M * d).Coprime W := (hcop_P_Md.coprime_dvd_left (dvd_mul_right W P_med)).symm
  have hQ_tot : (Q.totient : ℝ) / (Q : ℝ) =
      ((M.totient : ℝ) / (M : ℝ)) * (((d : ℝ) - 1) / (d : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) := by
    dsimp only [Q]
    rw [Nat.totient_mul hcop_Md_W, Nat.totient_mul hcop_dM.symm, Nat.totient_prime hd_prime]
    have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by exact_mod_cast Nat.cast_sub hd_prime.one_le
    push_cast; rw [hd_cast]; ring
  have hPW_cancel : PW * ((W.totient : ℝ) / (W : ℝ)) = (siftDensity M b)⁻¹ := by
    have hW_tot : (W.totient : ℝ) / (W : ℝ) = ∏ p ∈ W.primeFactors, (((p : ℝ) - 1) / (p : ℝ)) := by
      have h1 := prod_primeFactors_inv_one_sub_inv_eq_div_totient (siftProd_pos M b)
      have hinv := congrArg Inv.inv h1
      rw [inv_div, Finset.prod_inv_distrib, inv_inv] at hinv
      rw [← hinv]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast three_le_of_mem_primeFactors_siftProd h2M hp
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      field_simp
    rw [hW_tot]; dsimp only [PW, siftDensity]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast three_le_of_mem_primeFactors_siftProd h2M hp
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
    have hp11 : (p : ℝ) - 1 - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast hQ1
  have hQt_pos : (0 : ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ1
  have hsecond_pos : ((Q.totient : ℝ) / (Q : ℝ)) * Real.log ((R₂ : ℝ) + 1) ≤
      ∑ r ∈ P_med.divisors with r ≤ R₂, s.selbergTerms r := by
    have h1 := mul_le_mul_of_nonneg_left hsecond_raw (div_nonneg hQt_pos.le hQ_pos.le)
    have hcancel : ((Q.totient : ℝ) / (Q : ℝ)) * ((Q : ℝ) / (Q.totient : ℝ)) = 1 := by field_simp
    rwa [← mul_assoc, hcancel, one_mul] at h1
  have hV_pos : 0 < siftDensity M b := siftDensity_pos h2M
  have hfirst_nn : 0 ≤ ∑ e ∈ W.divisors with e ≤ R₁, s.selbergTerms e :=
    (mul_nonneg (by linarith : 0 ≤ 1 - δ) hPW_pos.le).trans hfirst_W
  have hmul := mul_le_mul hfirst_W hsecond_pos
    (mul_nonneg (div_nonneg hQt_pos.le hQ_pos.le)
      (Real.log_nonneg (by linarith : (1 : ℝ) ≤ (R₂ : ℝ) + 1)))
    hfirst_nn
  refine le_trans ?_ (hmul.trans hselberg_fac)
  rw [hQ_tot]
  have hMd0 : (M : ℝ) * d ≠ 0 := hMd_posR.ne'
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_prime.ne_zero
  have hV0 : siftDensity M b ≠ 0 := hV_pos.ne'
  apply le_of_eq
  calc (1 - δ) * ((M.totient : ℝ) * ((d : ℝ) - 1) / ((M : ℝ) * d * siftDensity M b)) *
        Real.log ((R₂ : ℝ) + 1)
      = (1 - δ) * (((M.totient : ℝ) / (M : ℝ)) * (((d : ℝ) - 1) / (d : ℝ)) *
          (siftDensity M b)⁻¹) * Real.log ((R₂ : ℝ) + 1) := by field_simp
    _ = (1 - δ) * (((M.totient : ℝ) / (M : ℝ)) * (((d : ℝ) - 1) / (d : ℝ)) *
          (PW * ((W.totient : ℝ) / (W : ℝ)))) * Real.log ((R₂ : ℝ) + 1) := by rw [hPW_cancel]
    _ = (1 - δ) * PW *
          ((M.totient : ℝ) / (M : ℝ) * (((d : ℝ) - 1) / (d : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) *
            Real.log ((R₂ : ℝ) + 1)) := by ring

/-- Pointwise Selberg bound for a fixed modulus `M`, residue `u₀`, prime `d > b`, and
parameters `R, R₁` with `1 ≤ R / R₁`. -/
private theorem goldfeld_selberg_pointwise {M u₀ b d R R₁ : ℕ} {X δ : ℝ}
    (hM : 1 ≤ M) (h2M : 2 ∣ M) (hd_prime : d.Prime)
    (hb3 : 3 ≤ b) (hMb : M ≤ b) (hbd : b < d) (hbR : b < R) (hR₁ : 2 ≤ R₁)
    (hR₂ : 1 ≤ R / R₁) (hX : 0 < X)
    (hδ1 : δ < 1)
    (hrank_pt : (R₁ : ℝ) ^ (-(1 / Real.log (b : ℝ))) *
      Real.exp (6 * (Real.log (b : ℝ) + 1)) ≤ δ) :
    let W := siftProd M b
    let R₂ := R / R₁
    (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
        q.Prime ∧ q % M = u₀ % M ∧ d ∣ q - 1 ∧ (q - 1).Coprime W).card : ℝ) ≤
      (1 / (1 - δ)) * (siftDensity M b / ((M.totient : ℝ) * ((d : ℝ) - 1))) *
        (X / Real.log ((R₂ : ℝ) + 1)) +
      (R : ℝ) + 1 + ((R : ℝ) * (Real.log (R : ℝ) + 1)) ^ 2 := by
  intro W R₂
  set y : ℝ := X / ((M : ℝ) * d)
  have hMd_pos : 0 < M * d := Nat.mul_pos hM hd_prime.pos
  have hMd_posR : (0 : ℝ) < (M : ℝ) * d := mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hd_prime.pos)
  have hy_pos : 0 < y := div_pos hX hMd_posR
  have hcop_dM : d.Coprime M := (hd_prime.coprime_iff_not_dvd).mpr fun hdM ↦
    (show M < d by omega).not_ge (Nat.le_of_dvd hM hdM)
  let cr := Nat.chineseRemainder hcop_dM.symm (u₀ % M) 1
  set a : ℕ := cr.val % (M * d)
  have ha_lt : a < M * d := Nat.mod_lt _ hMd_pos
  have ha_modM : a % M = u₀ % M := by
    have h1 : a ≡ cr.val [MOD M] := (Nat.mod_modEq cr.val (M * d)).of_dvd (dvd_mul_right M d)
    have h3 := h1.trans cr.property.1
    change a % M = (u₀ % M) % M at h3; rwa [Nat.mod_mod] at h3
  have ha_modd : a % d = 1 := by
    have h1 : a ≡ cr.val [MOD d] := (Nat.mod_modEq cr.val (M * d)).of_dvd (dvd_mul_left d M)
    have h3 := h1.trans cr.property.2
    change a % d = 1 % d at h3; rwa [Nat.mod_eq_of_lt hd_prime.one_lt] at h3
  have ha_pos : 1 ≤ a := by
    by_contra! ha0; have : a = 0 := by omega
    rw [this, Nat.zero_mod] at ha_modd; omega
  set P_med : ℕ := ∏ p ∈ (Finset.Ioc b R).filter (fun p : ℕ ↦ p.Prime ∧ p ≠ d), p
  set P : ℕ := W * P_med
  have hW_sq : Squarefree W := siftProd_squarefree M b
  have hPm_sq : Squarefree P_med := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hne ↦ Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Finset.mem_filter.mp hp).2.1
        (Finset.mem_filter.mp hq).2.1).mpr hne))
    (fun p hp ↦ (Finset.mem_filter.mp hp).2.1.squarefree)
  have hPm_pf : ∀ {p : ℕ}, p ∈ P_med.primeFactors ↔ p.Prime ∧ b < p ∧ p ≤ R ∧ p ≠ d := by
    intro p; constructor
    · intro hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp' (Nat.dvd_of_mem_primeFactors hp)
      rcases Finset.mem_filter.mp hq with ⟨hqI, hqP, hqd⟩
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp' hqP).mp hpq
      subst heq; exact ⟨hp', (Finset.mem_Ioc.mp hqI).1, (Finset.mem_Ioc.mp hqI).2, hqd⟩
    · rintro ⟨hp, hbp, hpR, hpd⟩
      refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hPm_sq.ne_zero⟩
      exact Finset.dvd_prod_of_mem id
        (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hbp, hpR⟩, hp, hpd⟩)
  have hWPm : W.Coprime P_med := Nat.coprime_of_dvd fun p hp hpW hpP ↦ by
    have h1 := (mem_primeFactors_siftProd.mp (Nat.mem_primeFactors.mpr ⟨hp, hpW, hW_sq.ne_zero⟩)).2.1
    have h2 := (hPm_pf.mp (Nat.mem_primeFactors.mpr ⟨hp, hpP, hPm_sq.ne_zero⟩)).2.1
    omega
  have hcop_P_Md : P.Coprime (M * d) := by
    refine Nat.coprime_of_dvd fun p hp hpP hpMd ↦ ?_
    rcases hp.dvd_mul.mp hpP with hpW | hpPm
    · have hW' := mem_primeFactors_siftProd.mp (Nat.mem_primeFactors.mpr ⟨hp, hpW, hW_sq.ne_zero⟩)
      rcases hp.dvd_mul.mp hpMd with hpM | hpd
      · exact hW'.2.2 hpM
      · have heq : p = d := (Nat.prime_dvd_prime_iff_eq hp hd_prime).mp hpd; omega
    · have hP' := hPm_pf.mp (Nat.mem_primeFactors.mpr ⟨hp, hpPm, hPm_sq.ne_zero⟩)
      rcases hp.dvd_mul.mp hpMd with hpM | hpd
      · have : p ≤ M := Nat.le_of_dvd hM hpM; omega
      · exact hP'.2.2.2 ((Nat.prime_dvd_prime_iff_eq hp hd_prime).mp hpd)
  let s := twoRegimeSieve (d := d) (a := a) h2M hPm_sq hWPm y
  have hcount_le :
      (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
          q.Prime ∧ q % M = u₀ % M ∧ d ∣ q - 1 ∧ (q - 1).Coprime W).card : ℝ) ≤
        (R : ℝ) + 1 + s.siftedSum := by
    set T := (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
      q.Prime ∧ q % M = u₀ % M ∧ d ∣ q - 1 ∧ (q - 1).Coprime W
    set T_small := T.filter fun q ↦ q ≤ R ∨ q = a
    set T_big := T.filter fun q ↦ ¬ (q ≤ R ∨ q = a)
    have hT_sub : T = T_small ∪ T_big := by
      ext q; simp only [T_small, T_big, Finset.mem_union, Finset.mem_filter]; tauto
    have hsmall_card : T_small.card ≤ R + 1 := by
      refine (Finset.card_le_card (t := Finset.Icc 1 R ∪ {a}) fun q hq ↦ ?_).trans
        ((Finset.card_union_le _ _).trans (by simp))
      rcases Finset.mem_filter.mp hq with ⟨hqT, hqle | rfl⟩
      · exact Finset.mem_union_left _
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hqT).1).1, hqle⟩)
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self a)
    have hsifted_eq : s.siftedSum =
        (((Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦ (twoRegimeF M d a W P_med n).Coprime P).card : ℝ) := by
      rw [BoundingSieve.siftedSum_eq_finset_siftedSum, Finset.siftedSum_def]
      rw [Finset.card_eq_sum_card_image (twoRegimeF M d a W P_med)
        ((Finset.Icc 1 ⌊y⌋₊).filter fun n ↦ (twoRegimeF M d a W P_med n).Coprime P), Nat.cast_sum]
      refine Finset.sum_congr ?_ fun m hm ↦ ?_
      · ext m
        simp only [s, twoRegimeSieve, Finset.mem_filter, Finset.mem_image, W, P]
        constructor
        · rintro ⟨⟨n, hn, hFn⟩, hc⟩
          exact ⟨n, ⟨hn, hFn ▸ (Nat.coprime_iff_gcd_eq_one.mpr hc).symm⟩, hFn⟩
        · rintro ⟨n, ⟨hn, hc⟩, hFn⟩
          exact ⟨⟨n, hn, hFn⟩, Nat.coprime_iff_gcd_eq_one.mp (hFn ▸ hc.symm)⟩
      · obtain ⟨n₀, hn₀, hFn₀⟩ := Finset.mem_image.mp hm
        have hc₀ := (Finset.mem_filter.mp hn₀).2
        dsimp only [s, twoRegimeSieve]
        congr 1; congr 1; ext n; simp only [Finset.mem_filter, W, P]
        exact ⟨fun ⟨hn, hFn⟩ ↦ ⟨⟨hn, hFn ▸ hFn₀ ▸ hc₀⟩, hFn⟩, fun ⟨⟨hn, _⟩, hFn⟩ ↦ ⟨hn, hFn⟩⟩
    have hrecover : ∀ q, q.Prime → q % M = u₀ % M → d ∣ q - 1 →
        M * d * ((q - a) / (M * d)) + a = q := fun q hqP hqM hqd ↦ by
      have hqmod_d : q % d = 1 := by
        obtain ⟨k, hk⟩ := hqd
        have : q = d * k + 1 := by have := hqP.one_le; omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hd_prime.one_lt]
      have hcon : q ≡ a [MOD M * d] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop_dM.symm).mp
          ⟨by change q % M = a % M; rw [hqM, ha_modM],
           by change q % d = a % d; rw [hqmod_d, ha_modd]⟩
      have hqmod_Md : q % (M * d) = a := by
        change q % (M * d) = a % (M * d) at hcon
        rwa [Nat.mod_eq_of_lt ha_lt] at hcon
      have haq : a ≤ q := by have := Nat.mod_le q (M * d); omega
      have hdvd : M * d ∣ q - a := ⟨q / (M * d), by have := Nat.div_add_mod q (M * d); omega⟩
      rw [Nat.mul_div_cancel' hdvd]; omega
    have hbig_le : T_big.card ≤
        ((Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦ (twoRegimeF M d a W P_med n).Coprime P).card := by
      refine Finset.card_le_card_of_injOn (fun q ↦ (q - a) / (M * d)) (fun q hq ↦ ?_)
        (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
      · rcases Finset.mem_filter.mp hq with ⟨hqT, hnot⟩
        rcases Finset.mem_filter.mp hqT with ⟨hqI, hqP, hqM, hqd, hqW⟩
        have hqR : R < q := by omega
        have hqnea : q ≠ a := by omega
        have hq_eq := hrecover q hqP hqM hqd
        have hn1 : 1 ≤ (q - a) / (M * d) := by
          by_contra! h0
          rw [Nat.lt_one_iff.mp h0, mul_zero, zero_add] at hq_eq
          exact hqnea hq_eq.symm
        have hny : (q - a) / (M * d) ≤ ⌊y⌋₊ := by
          refine Nat.le_floor ?_
          rw [le_div_iff₀ hMd_posR]
          have hqX : (q : ℝ) ≤ X :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp hqI).2).trans (Nat.floor_le hX.le)
          have hle_nat : ((q - a) / (M * d)) * (M * d) ≤ q :=
            (Nat.div_mul_le_self (q - a) (M * d)).trans (Nat.sub_le q a)
          have hleR : (((q - a) / (M * d) : ℕ) : ℝ) * ((M : ℝ) * d) ≤ (q : ℝ) := by
            exact_mod_cast hle_nat
          linarith
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hny⟩, ?_⟩
        dsimp only [twoRegimeF]; rw [hq_eq]
        have hcop_q_Pm : q.Coprime P_med := Nat.coprime_of_dvd fun p hp hpq hpPm ↦ by
          have hpR := (hPm_pf.mp (Nat.mem_primeFactors.mpr ⟨hp, hpPm, hPm_sq.ne_zero⟩)).2.2.1
          have heq := (Nat.prime_dvd_prime_iff_eq hp hqP).mp hpq; omega
        have hcop_q_W : q.Coprime W := Nat.coprime_of_dvd fun p hp hpq hpW ↦ by
          have hpb := (mem_primeFactors_siftProd.mp (Nat.mem_primeFactors.mpr ⟨hp, hpW, hW_sq.ne_zero⟩)).2.1
          have heq := (Nat.prime_dvd_prime_iff_eq hp hqP).mp hpq; omega
        rw [hcop_q_Pm.gcd_eq_one, (hcop_q_W.mul_left hqW).gcd_eq_one, one_mul]
        exact Nat.coprime_one_left P
      · rcases Finset.mem_filter.mp hq₁ with ⟨hqT₁, _⟩
        rcases Finset.mem_filter.mp hq₂ with ⟨hqT₂, _⟩
        rcases Finset.mem_filter.mp hqT₁ with ⟨_, hqP₁, hqM₁, hqd₁, _⟩
        rcases Finset.mem_filter.mp hqT₂ with ⟨_, hqP₂, hqM₂, hqd₂, _⟩
        dsimp only at heq
        rw [← hrecover q₁ hqP₁ hqM₁ hqd₁, ← hrecover q₂ hqP₂ hqM₂ hqd₂, heq]
    rw [hsifted_eq]
    have hle : T.card ≤ (R + 1) +
        ((Finset.Icc 1 ⌊y⌋₊).filter fun n ↦ (twoRegimeF M d a W P_med n).Coprime P).card := by
      rw [hT_sub]; exact (Finset.card_union_le _ _).trans (Nat.add_le_add hsmall_card hbig_le)
    exact_mod_cast hle
  have hselberg := s.siftedSum_le_div_selbergSum_add (z := R) (by omega)
  have herr_double := twoRegimeSieve_double_rem_le (R := R) h2M hPm_sq hWPm hcop_P_Md ha_pos hy_pos
  have hselberg_low := twoRegimeSieve_selbergSum_ge (a := a) (y := y) hM h2M hd_prime hcop_dM
    hb3 hR₁ hδ1 hPm_sq hWPm hcop_P_Md hPm_pf hrank_pt
  have hR₂_ge1 : (1 : ℝ) ≤ R₂ := by exact_mod_cast hR₂
  have hlogR₂_pos : 0 < Real.log ((R₂ : ℝ) + 1) := Real.log_pos (by linarith)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd_prime.two_le
    linarith
  have hMt_pos : (0 : ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr hM
  have hV_pos : 0 < siftDensity M b := siftDensity_pos h2M
  have hlow_pos : 0 < (1 - δ) *
      (((M.totient : ℝ) * ((d : ℝ) - 1)) / (((M : ℝ) * d) * siftDensity M b)) *
      Real.log ((R₂ : ℝ) + 1) := by
    have : 0 < 1 - δ := by linarith
    positivity
  have hmain_le : s.totalMass / s.selbergSum R ≤
      (1 / (1 - δ)) * (siftDensity M b / ((M.totient : ℝ) * ((d : ℝ) - 1))) *
        (X / Real.log ((R₂ : ℝ) + 1)) := by
    have hdiv := div_le_div_of_nonneg_left hy_pos.le hlow_pos hselberg_low
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_prime.ne_zero
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsimp : y / ((1 - δ) *
          (((M.totient : ℝ) * ((d : ℝ) - 1)) / (((M : ℝ) * d) * siftDensity M b)) *
          Real.log ((R₂ : ℝ) + 1)) =
        (1 / (1 - δ)) * (siftDensity M b / ((M.totient : ℝ) * ((d : ℝ) - 1))) *
          (X / Real.log ((R₂ : ℝ) + 1)) := by
      dsimp only [y]; field_simp
    exact hdiv.trans_eq hsimp
  linarith [hcount_le, hselberg, herr_double, hmain_le]

/-! ### 4. Uniform Asymptotic $(2 + \varepsilon)$ Goldfeld–Selberg Upper Bound -/

private lemma eventually_pow_log {M : ℕ} {α δ : ℝ} (h1α : 0 < 1 - α) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop,
      (Real.log X) ^ 2 ≤ X ^ ((1 - α) / 4) ∧
      (M : ℝ) ≤ (Real.log X) ^ 2 / 2 ∧
      4 ≤ (Real.log X) ^ 2 ∧
      (M : ℝ) ≤ X ^ ((1 - α) / 4) ∧
      (8 : ℝ) ≤ X ^ ((1 - α) * δ / 8) ∧
      Real.exp 20 ≤ X := by
  have h1 := (isLittleO_log_rpow_rpow_atTop 2 (by positivity : 0 < (1 - α) / 4)).bound zero_lt_one
  filter_upwards [h1,
    (Real.tendsto_log_atTop.comp tendsto_id).eventually (eventually_ge_atTop (max 20 (2 * (M : ℝ) + 4))),
    (tendsto_rpow_atTop (by positivity : 0 < (1 - α) / 4)).eventually (eventually_ge_atTop (M : ℝ)),
    (tendsto_rpow_atTop (by positivity : 0 < (1 - α) * δ / 8)).eventually (eventually_ge_atTop (8 : ℝ)),
    eventually_ge_atTop (Real.exp 20)] with X h1 hlog hMpow h8pow hexp
  have hX1 : 1 < X := lt_of_lt_of_le (by linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (show (1 : ℝ) ≤ 20 by norm_num)]) hexp
  have hlpos : 0 < Real.log X := Real.log_pos hX1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at h1
  have hlog20 : 20 ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
  have hlogM : 2 * (M : ℝ) + 4 ≤ Real.log X := (le_max_right _ _).trans hlog
  refine ⟨by simpa [Real.rpow_two] using h1, ?_, ?_, hMpow, h8pow, hexp⟩
  · nlinarith
  · nlinarith

private lemma eventually_rankin {α δ : ℝ} (h1α : 0 < 1 - α) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop,
      Real.exp (6 * (Real.log ((Real.log X) ^ 2) + 1) -
        (δ * (1 - α) / 8) * Real.log X / Real.log ((Real.log X) ^ 2)) ≤ δ := by
  have hll : Tendsto (fun X : ℝ ↦ Real.log ((Real.log X) ^ 2) / Real.log X) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    have h3 : Tendsto (fun X : ℝ ↦ 2 * (Real.log (Real.log X) / (Real.log X) ^ (1 : ℝ))) atTop (𝓝 0) := by
      simpa using (h1.comp Real.tendsto_log_atTop).const_mul 2
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
    have hlog1 : 1 < Real.log X := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hX
    rw [Real.log_pow, Real.rpow_one]; push_cast; ring
  have hsq : Tendsto (fun X : ℝ ↦ (Real.log ((Real.log X) ^ 2)) ^ 2 / Real.log X) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    have h3 : Tendsto (fun X : ℝ ↦ 4 * ((Real.log (Real.log X)) ^ (2 : ℝ) / (Real.log X) ^ (1 : ℝ))) atTop (𝓝 0) := by
      simpa using (h1.comp Real.tendsto_log_atTop).const_mul 4
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
    have hlog1 : 1 < Real.log X := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hX
    rw [Real.log_pow, Real.rpow_two, Real.rpow_one]; push_cast; ring
  filter_upwards [hsq.eventually (eventually_lt_nhds (by positivity : 0 < (δ * (1 - α) / 64))),
    hll.eventually (eventually_lt_nhds (by positivity : 0 < (δ * (1 - α) / (64 * (6 + |Real.log δ| + 1))))),
    eventually_gt_atTop (Real.exp 10)] with X hsqX hllX hX
  have hlog10 : 10 < Real.log X := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hX
  have hlogb_pos : 0 < Real.log ((Real.log X) ^ 2) := Real.log_pos (by nlinarith)
  have h1 : (Real.log ((Real.log X) ^ 2)) ^ 2 < (δ * (1 - α) / 64) * Real.log X :=
    (div_lt_iff₀ (by linarith)).mp hsqX
  have h2 : Real.log ((Real.log X) ^ 2) <
      (δ * (1 - α) / (64 * (6 + |Real.log δ| + 1))) * Real.log X :=
    (div_lt_iff₀ (by linarith)).mp hllX
  have h3 : (6 + |Real.log δ| + 1) * Real.log ((Real.log X) ^ 2) <
      (δ * (1 - α) / 64) * Real.log X := by
    have hpos : 0 < 6 + |Real.log δ| + 1 := by positivity
    calc (6 + |Real.log δ| + 1) * Real.log ((Real.log X) ^ 2)
        < (6 + |Real.log δ| + 1) * ((δ * (1 - α) / (64 * (6 + |Real.log δ| + 1))) * Real.log X) :=
          mul_lt_mul_of_pos_left h2 hpos
      _ = (δ * (1 - α) / 64) * Real.log X := by field_simp
  have h6 : 6 * (Real.log ((Real.log X) ^ 2) + 1) - Real.log δ ≤
      (δ * (1 - α) / 8) * Real.log X / Real.log ((Real.log X) ^ 2) := by
    rw [le_div_iff₀ hlogb_pos]
    have hneg : -Real.log δ ≤ |Real.log δ| := neg_le_abs (Real.log δ)
    have hbound : (6 * (Real.log ((Real.log X) ^ 2) + 1) - Real.log δ) *
        Real.log ((Real.log X) ^ 2) ≤
        6 * (Real.log ((Real.log X) ^ 2)) ^ 2 +
          (6 + |Real.log δ| + 1) * Real.log ((Real.log X) ^ 2) := by
      nlinarith
    have hpos_prod : 0 < δ * (1 - α) * Real.log X := mul_pos (mul_pos hδ h1α) (by linarith)
    linarith
  exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hδ)

private lemma eventually_rem {M : ℕ} (hM : 1 ≤ M) {ε cV α δ : ℝ}
    (hε : 0 < ε) (hcV : 0 < cV) (h1α : 0 < 1 - α) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop,
      4 * (Real.log X) ^ 3 * Real.log ((Real.log X) ^ 2) ≤
        (ε / 2) * (cV / (M : ℝ)) * X ^ ((1 - α) * δ / 4) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := (isLittleO_log_rpow_rpow_atTop 4 (by positivity : 0 < (1 - α) * δ / 4)).bound
    (div_pos (mul_pos (half_pos hε) (div_pos hcV hMpos)) (by norm_num : (0 : ℝ) < 8))
  filter_upwards [h1, eventually_gt_atTop (Real.exp 10)] with X h1 hX
  have hX_pos : 0 < X := (Real.exp_pos 10).trans hX
  have hlog10 : 10 < Real.log X := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hX
  have hlogX_pos : 0 < Real.log X := by linarith
  have hlogb_le : Real.log ((Real.log X) ^ 2) ≤ 2 * Real.log X := by
    rw [Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos hlogX_pos]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlogX_pos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hX_pos.le _)] at h1
  have hpow4 : (Real.log X) ^ (4 : ℝ) = (Real.log X) ^ 4 := by norm_cast
  rw [hpow4] at h1
  have h4mul : 4 * (Real.log X) ^ 3 * Real.log ((Real.log X) ^ 2) ≤ 8 * (Real.log X) ^ 4 := by
    have := mul_le_mul_of_nonneg_left hlogb_le (by positivity : 0 ≤ 4 * (Real.log X) ^ 3)
    linarith
  linarith

private lemma goldfeld_selberg_err_le {M b d R : ℕ} {X y ε δ cV α : ℝ}
    (hM : 1 ≤ M) (h2M : 2 ∣ M) (hd_prime : d.Prime)
    (hε : 0 < ε) (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 32) (h1α : 0 < 1 - α) (hcV : 0 < cV)
    (hX1 : 1 < X) (hlogX : 20 ≤ Real.log X) (h4_le_b : 4 ≤ (Real.log X) ^ 2)
    (hlogb_pos : 0 < Real.log (b : ℝ)) (hlogb_le : Real.log (b : ℝ) ≤ Real.log ((Real.log X) ^ 2))
    (hy_eq : y = X / ((M : ℝ) * d)) (hy_ge_half : X ^ ((1 - α) / 2) ≤ y)
    (hy_pos : 0 < y) (hlogy_pos : 0 < Real.log y) (hlogy_le : Real.log y ≤ Real.log X)
    (hR_ge_4 : 4 ≤ R) (hR_le_real : (R : ℝ) ≤ y ^ ((1 - δ) / 2))
    (hVlow : cV / Real.log (b : ℝ) ≤ siftDensity M b)
    (hrem : 4 * (Real.log X) ^ 3 * Real.log ((Real.log X) ^ 2) ≤
      (ε / 2) * (cV / (M : ℝ)) * X ^ ((1 - α) * δ / 4)) :
    (R : ℝ) + 1 + ((R : ℝ) * (Real.log (R : ℝ) + 1)) ^ 2 ≤
      (ε / 2) * (siftDensity M b / ((M.totient : ℝ) * ((d : ℝ) - 1))) * (X / Real.log y) := by
  have hX_pos : 0 < X := zero_lt_one.trans hX1
  have hMd_posR : (0 : ℝ) < (M : ℝ) * d := mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hd_prime.pos)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd_prime.two_le
    linarith
  have hMt_pos : (0 : ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr hM
  have hV_pos : 0 < siftDensity M b := siftDensity_pos h2M
  have hR_log : Real.log (R : ℝ) + 1 ≤ Real.log X := by
    have h1 : Real.log (R : ℝ) ≤ ((1 - δ) / 2) * Real.log y := by
      have := Real.log_le_log (by exact_mod_cast (by omega : 0 < R)) hR_le_real
      rwa [Real.log_rpow hy_pos] at this
    have h2 : ((1 - δ) / 2) * Real.log y ≤ (1 / 2) * Real.log X :=
      mul_le_mul (by linarith) hlogy_le hlogy_pos.le (by norm_num)
    linarith
  have hR2 : (R : ℝ) ^ 2 ≤ y ^ (1 - δ) := by
    calc (R : ℝ) ^ 2 ≤ (y ^ ((1 - δ) / 2)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le_real 2
      _ = (y ^ ((1 - δ) / 2)) ^ (2 : ℕ) := rfl
      _ = y ^ (1 - δ) := by
          rw [← Real.rpow_natCast (y ^ ((1 - δ) / 2)) 2, ← Real.rpow_mul hy_pos.le,
            show ((1 - δ) / 2) * ((2 : ℕ) : ℝ) = 1 - δ by push_cast; ring]
  have hLHS : (R : ℝ) + 1 + ((R : ℝ) * (Real.log (R : ℝ) + 1)) ^ 2 ≤
      4 * y ^ (1 - δ) * (Real.log X) ^ 2 := by
    have hR1_le : (R : ℝ) + 1 ≤ 2 * (R : ℝ) ^ 2 := by
      have h4R : (4 : ℝ) ≤ R := by exact_mod_cast hR_ge_4
      have hRsq : (R : ℝ) ≤ (R : ℝ) ^ 2 := by
        rw [sq]; exact le_mul_of_one_le_right (by linarith) (by linarith)
      linarith
    have hsq : ((R : ℝ) * (Real.log (R : ℝ) + 1)) ^ 2 ≤ y ^ (1 - δ) * (Real.log X) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul hR2 (pow_le_pow_left₀ (by positivity) hR_log 2) (by positivity) (by positivity)
    have hy_mul : 2 * y ^ (1 - δ) ≤ 2 * y ^ (1 - δ) * (Real.log X) ^ 2 :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  have hV_ge : cV / Real.log ((Real.log X) ^ 2) ≤ siftDensity M b :=
    (div_le_div_of_nonneg_left hcV.le hlogb_pos hlogb_le).trans hVlow
  have hyδ_ge : X ^ ((1 - α) * δ / 4) ≤ y ^ δ := by
    have h1αδ : 0 < (1 - α) * δ := mul_pos h1α hδ
    have hexp : (1 - α) * δ / 4 ≤ ((1 - α) / 2) * δ := by linarith
    calc X ^ ((1 - α) * δ / 4)
        ≤ X ^ (((1 - α) / 2) * δ) := Real.rpow_le_rpow_of_exponent_le hX1.le hexp
      _ = (X ^ ((1 - α) / 2)) ^ δ := Real.rpow_mul hX_pos.le ((1 - α) / 2) δ
      _ ≤ y ^ δ := Real.rpow_le_rpow (Real.rpow_nonneg hX_pos.le _) hy_ge_half hδ.le
  have hlogb2_pos : 0 < Real.log ((Real.log X) ^ 2) := Real.log_pos (by linarith)
  have hRHS_ge : (ε / 2) * (cV / ((M : ℝ) * Real.log ((Real.log X) ^ 2))) * (y / Real.log X) ≤
      (ε / 2) * (siftDensity M b / ((M.totient : ℝ) * ((d : ℝ) - 1))) * (X / Real.log y) := by
    have hMt_le : (M.totient : ℝ) ≤ M := by exact_mod_cast Nat.totient_le M
    have hd1_le : (d : ℝ) - 1 ≤ d := by linarith
    have hfrac : cV / ((M : ℝ) * Real.log ((Real.log X) ^ 2)) * y ≤
        siftDensity M b / ((M.totient : ℝ) * ((d : ℝ) - 1)) * X := by
      rw [hy_eq]
      have h1 : cV / ((M : ℝ) * Real.log ((Real.log X) ^ 2)) * (X / ((M : ℝ) * d)) ≤
          (cV / Real.log ((Real.log X) ^ 2)) / ((M : ℝ) * d) * X := by
        have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
        have hMsq : (M : ℝ) * d ≤ (M : ℝ) * ((M : ℝ) * d) := le_mul_of_one_le_left hMd_posR.le hM1
        calc cV / ((M : ℝ) * Real.log ((Real.log X) ^ 2)) * (X / ((M : ℝ) * d))
            = (cV / Real.log ((Real.log X) ^ 2)) * X / ((M : ℝ) * ((M : ℝ) * d)) := by ring
          _ ≤ (cV / Real.log ((Real.log X) ^ 2)) * X / ((M : ℝ) * d) :=
              div_le_div_of_nonneg_left (by positivity) hMd_posR hMsq
          _ = (cV / Real.log ((Real.log X) ^ 2)) / ((M : ℝ) * d) * X := by ring
      refine h1.trans ?_
      have h2 : (M.totient : ℝ) * ((d : ℝ) - 1) ≤ (M : ℝ) * d :=
        mul_le_mul hMt_le hd1_le hd1_pos.le (Nat.cast_nonneg M)
      have hdiv_le : (cV / Real.log ((Real.log X) ^ 2)) / ((M : ℝ) * d) ≤
          siftDensity M b / ((M.totient : ℝ) * ((d : ℝ) - 1)) :=
        div_le_div₀ hV_pos.le hV_ge (mul_pos hMt_pos hd1_pos) h2
      exact mul_le_mul_of_nonneg_right hdiv_le hX_pos.le
    calc (ε / 2) * (cV / ((M : ℝ) * Real.log ((Real.log X) ^ 2))) * (y / Real.log X)
        = (ε / 2) * (cV / ((M : ℝ) * Real.log ((Real.log X) ^ 2)) * y) / Real.log X := by ring
      _ ≤ (ε / 2) * (siftDensity M b / ((M.totient : ℝ) * ((d : ℝ) - 1)) * X) / Real.log y :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hfrac (half_pos hε).le) hlogy_pos hlogy_le
      _ = (ε / 2) * (siftDensity M b / ((M.totient : ℝ) * ((d : ℝ) - 1))) * (X / Real.log y) := by ring
  refine hLHS.trans (le_trans ?_ hRHS_ge)
  have hkey : 4 * (Real.log X) ^ 3 * Real.log ((Real.log X) ^ 2) ≤ (ε / 2) * (cV / (M : ℝ)) * y ^ δ :=
    hrem.trans (mul_le_mul_of_nonneg_left hyδ_ge (by positivity))
  have hsplit_y : y ^ (1 - δ) * y ^ δ = y := by
    rw [← Real.rpow_add hy_pos, sub_add_cancel, Real.rpow_one]
  have hmul : 4 * (Real.log X) ^ 3 * Real.log ((Real.log X) ^ 2) * y ^ (1 - δ) ≤
      (ε / 2) * (cV / (M : ℝ)) * y := by
    calc 4 * (Real.log X) ^ 3 * Real.log ((Real.log X) ^ 2) * y ^ (1 - δ)
        ≤ (ε / 2) * (cV / (M : ℝ)) * y ^ δ * y ^ (1 - δ) :=
          mul_le_mul_of_nonneg_right hkey (by positivity)
      _ = (ε / 2) * (cV / (M : ℝ)) * (y ^ (1 - δ) * y ^ δ) := by ring
      _ = (ε / 2) * (cV / (M : ℝ)) * y := by rw [hsplit_y]
  have hdenom_pos : 0 < Real.log ((Real.log X) ^ 2) * Real.log X :=
    mul_pos hlogb2_pos (by linarith)
  rw [show (ε / 2) * (cV / ((M : ℝ) * Real.log ((Real.log X) ^ 2))) * (y / Real.log X) =
      ((ε / 2) * (cV / (M : ℝ)) * y) / (Real.log ((Real.log X) ^ 2) * Real.log X) by ring,
    le_div_iff₀ hdenom_pos]
  linarith

/-- Uniform $(2 + \varepsilon)$ two-regime Selberg upper bound for primes `q ≤ X` with
`q % M = u₀ % M`, `d ∣ q - 1`, and `(q - 1).Coprime (siftProd M b)` where `b = ⌊(log X)^2⌋₊`. -/
theorem goldfeld_selberg_upper {M u₀ : ℕ} (hM : 1 ≤ M) (h2M : 2 ∣ M)
    {ε α : ℝ} (hε : 0 < ε) (hα2 : α < 1) :
    ∀ᶠ X : ℝ in Filter.atTop,
      let b := ⌊(Real.log X) ^ 2⌋₊
      ∀ d : ℕ, d.Prime → (b : ℝ) < (d : ℝ) → (d : ℝ) ≤ X ^ α →
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
            q.Prime ∧ q % M = u₀ % M ∧ d ∣ q - 1 ∧ (q - 1).Coprime (siftProd M b)).card : ℝ) ≤
          (2 + ε) * (siftDensity M b / ((M.totient : ℝ) * ((d : ℝ) - 1))) *
            (X / Real.log (X / ((M : ℝ) * d))) := by
  obtain ⟨cV, hcV, hVlow⟩ := siftDensity_lower
  set δ : ℝ := min (ε / 32) (1 / 32)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le : δ ≤ 1 / 32 := min_le_right _ _
  have h1δ : 0 < 1 - δ := by linarith
  have h12δ : 0 < 1 - 2 * δ := by linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα2
  filter_upwards [eventually_pow_log (M := M) h1α hδ, eventually_rankin h1α hδ,
    eventually_rem hM hε hcV h1α hδ] with X hpl hrank hrem
  rcases hpl with ⟨hlog_le_pow, hM_le_b, h4_le_b, hM_le_pow, h8pow, hexp20⟩
  have h4pow : (4 : ℝ) ≤ X ^ ((1 - α) * δ / 8) := by linarith
  intro b d hd_prime hbd hdX
  have hX1 : 1 < X := lt_of_lt_of_le (by linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (show (1 : ℝ) ≤ 20 by norm_num)]) hexp20
  have hX_pos : 0 < X := zero_lt_one.trans hX1
  have hlogX : 20 ≤ Real.log X := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp20
  have hb3 : 3 ≤ b := Nat.le_floor (by push_cast; linarith)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb_le_log2 : (b : ℝ) ≤ (Real.log X) ^ 2 := Nat.floor_le (by positivity)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlogb_le : Real.log (b : ℝ) ≤ Real.log ((Real.log X) ^ 2) := Real.log_le_log hb_pos hb_le_log2
  have hMb : M ≤ b := Nat.le_floor (by linarith)
  have hbd_nat : b < d := by exact_mod_cast hbd
  have hMposR : (0 : ℝ) < M := by exact_mod_cast hM
  have hdposR : (0 : ℝ) < d := by exact_mod_cast hd_prime.pos
  have hMd_posR : (0 : ℝ) < (M : ℝ) * d := mul_pos hMposR hdposR
  set y : ℝ := X / ((M : ℝ) * d)
  have hy_ge_pow : X ^ ((1 - α) * 3 / 4) ≤ y := by
    dsimp only [y]; rw [le_div_iff₀ hMd_posR]
    calc X ^ ((1 - α) * 3 / 4) * ((M : ℝ) * d)
        ≤ X ^ ((1 - α) * 3 / 4) * (X ^ ((1 - α) / 4) * X ^ α) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hM_le_pow hdX (Nat.cast_nonneg d) (by positivity))
            (by positivity)
      _ = X ^ ((1 - α) * 3 / 4 + (1 - α) / 4 + α) := by
          rw [← mul_assoc, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      _ = X := by rw [show (1 - α) * 3 / 4 + (1 - α) / 4 + α = 1 by ring, Real.rpow_one]
  have hy_ge_half : X ^ ((1 - α) / 2) ≤ y :=
    (Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)).trans hy_ge_pow
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_ge_half
  have hlogy_ge : ((1 - α) / 2) * Real.log X ≤ Real.log y := by
    have := Real.log_le_log (by positivity) hy_ge_half; rwa [Real.log_rpow hX_pos] at this
  have hlogy_pos : 0 < Real.log y := lt_of_lt_of_le (by positivity) hlogy_ge
  have hlogy_le : Real.log y ≤ Real.log X :=
    Real.log_le_log hy_pos (div_le_self hX_pos.le (by exact_mod_cast (show 1 ≤ M * d by nlinarith [hd_prime.pos])))
  set R_real : ℝ := y ^ ((1 - δ) / 2)
  set R : ℕ := ⌊R_real⌋₊
  have hR_real_ge_pow : X ^ ((1 - α) * 3 / 8 * (1 - δ)) ≤ R_real := by
    dsimp only [R_real]
    calc X ^ ((1 - α) * 3 / 8 * (1 - δ))
        = (X ^ ((1 - α) * 3 / 4)) ^ ((1 - δ) / 2) := by rw [← Real.rpow_mul hX_pos.le]; ring_nf
      _ ≤ y ^ ((1 - δ) / 2) := Real.rpow_le_rpow (by positivity) hy_ge_pow (by linarith)
  have h1αδ : 0 < (1 - α) * δ := mul_pos h1α hδ
  have hexp_split : (1 - α) / 4 + (1 - α) * δ / 8 ≤ (1 - α) * 3 / 8 * (1 - δ) := by
    have hmul : (1 - α) * δ ≤ (1 - α) * (1 / 32) :=
      mul_le_mul_of_nonneg_left hδ_le h1α.le
    linarith
  have hR_real_ge_4b : 4 * (Real.log X) ^ 2 ≤ R_real := by
    have hsplit : X ^ ((1 - α) / 4) * X ^ ((1 - α) * δ / 8) ≤ R_real := by
      rw [← Real.rpow_add hX_pos]
      exact (Real.rpow_le_rpow_of_exponent_le hX1.le hexp_split).trans hR_real_ge_pow
    have hmul := mul_le_mul hlog_le_pow h4pow (by norm_num) (by positivity)
    linarith
  have hbR : b < R := by
    have h1 : (b : ℝ) + 1 ≤ R_real := by linarith
    have h2 : b + 1 ≤ R := Nat.le_floor (by push_cast; linarith)
    omega
  have hR_ge_4 : 4 ≤ R := by omega
  have hR_ge_half : R_real / 2 ≤ (R : ℝ) := by
    have := Nat.lt_floor_add_one R_real; linarith
  have hR_le_real : (R : ℝ) ≤ R_real := Nat.floor_le (by positivity)
  set R₁ : ℕ := ⌊(R : ℝ) ^ δ⌋₊
  set R₂ : ℕ := R / R₁
  have hR_ge_X : X ^ ((1 - α) / 4) ≤ (R : ℝ) := by
    have h1 : X ^ ((1 - α) / 4) * 2 ≤ R_real := by
      have h3 : X ^ ((1 - α) / 4) * X ^ ((1 - α) * δ / 8) ≤ R_real := by
        rw [← Real.rpow_add hX_pos]
        exact (Real.rpow_le_rpow_of_exponent_le hX1.le hexp_split).trans hR_real_ge_pow
      have h2 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ X ^ ((1 - α) * δ / 8) by linarith)
        (Real.rpow_nonneg hX_pos.le ((1 - α) / 4))
      linarith
    linarith
  have hRpowδ_ge : X ^ ((1 - α) * δ / 6) ≤ (R : ℝ) ^ δ := by
    have hexp : (1 - α) * δ / 6 ≤ ((1 - α) / 4) * δ := by linarith
    calc X ^ ((1 - α) * δ / 6)
        ≤ X ^ (((1 - α) / 4) * δ) := Real.rpow_le_rpow_of_exponent_le hX1.le hexp
      _ = (X ^ ((1 - α) / 4)) ^ δ := Real.rpow_mul hX_pos.le ((1 - α) / 4) δ
      _ ≤ (R : ℝ) ^ δ := Real.rpow_le_rpow (Real.rpow_nonneg hX_pos.le _) hR_ge_X hδ.le
  have hR₁_ge_2 : 2 ≤ R₁ := Nat.le_floor <| by
    push_cast
    have hexp : (1 - α) * δ / 8 ≤ (1 - α) * δ / 6 := by linarith
    exact le_trans (by linarith) (h4pow.trans
      ((Real.rpow_le_rpow_of_exponent_le hX1.le hexp).trans hRpowδ_ge))
  have hR₁_le : (R₁ : ℝ) ≤ (R : ℝ) ^ δ := Nat.floor_le (by positivity)
  have hR₁_ge_half : (R : ℝ) ^ δ / 2 ≤ (R₁ : ℝ) := by
    have := Nat.lt_floor_add_one ((R : ℝ) ^ δ)
    have hexp : (1 - α) * δ / 8 ≤ (1 - α) * δ / 6 := by linarith
    have h4 : (4 : ℝ) ≤ (R : ℝ) ^ δ := h4pow.trans
      ((Real.rpow_le_rpow_of_exponent_le hX1.le hexp).trans hRpowδ_ge)
    linarith
  have hR₁_ge_X : X ^ ((1 - α) * δ / 8) ≤ (R₁ : ℝ) := by
    have h2 : (2 : ℝ) ≤ X ^ ((1 - α) * δ / 24) := by
      have h3 : (2 : ℝ) ^ (3 : ℕ) ≤ (X ^ ((1 - α) * δ / 24)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast (X ^ ((1 - α) * δ / 24)) 3, ← Real.rpow_mul hX_pos.le]
        have : (1 - α) * δ / 24 * ((3 : ℕ) : ℝ) = (1 - α) * δ / 8 := by push_cast; ring
        rw [this]
        have h42 : (2 : ℝ) ^ (3 : ℕ) = 8 := by norm_num
        linarith
      by_contra! hlt
      have : (X ^ ((1 - α) * δ / 24)) ^ 3 < (2 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hlt (Real.rpow_nonneg hX_pos.le _) (by decide)
      linarith
    have hmul : 2 * X ^ ((1 - α) * δ / 8) ≤ X ^ ((1 - α) * δ / 6) := by
      have := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hX_pos.le ((1 - α) * δ / 8))
      rw [← Real.rpow_add hX_pos,
        show (1 - α) * δ / 24 + (1 - α) * δ / 8 = (1 - α) * δ / 6 by ring] at this
      exact this
    linarith
  have hrank_pt : (R₁ : ℝ) ^ (-(1 / Real.log (b : ℝ))) * Real.exp (6 * (Real.log (b : ℝ) + 1)) ≤ δ := by
    have hR₁_pos : (0 : ℝ) < R₁ := by exact_mod_cast (by omega : 0 < R₁)
    rw [Real.rpow_def_of_pos hR₁_pos, ← Real.exp_add]
    refine (Real.exp_le_exp.mpr ?_).trans hrank
    have hlogR₁ : ((1 - α) * δ / 8) * Real.log X ≤ Real.log (R₁ : ℝ) := by
      have := Real.log_le_log (by positivity) hR₁_ge_X; rwa [Real.log_rpow hX_pos] at this
    have hdiv_le : ((δ * (1 - α) / 8) * Real.log X) / Real.log ((Real.log X) ^ 2) ≤
        Real.log (R₁ : ℝ) * (1 / Real.log (b : ℝ)) := by
      rw [mul_one_div]
      exact (div_le_div_of_nonneg_left (by positivity) hlogb_pos hlogb_le).trans
        (div_le_div_of_nonneg_right (by linarith) hlogb_pos.le)
    linarith
  have hR₁_le_R : R₁ ≤ R := by
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
    have hpow : (R : ℝ) ^ δ ≤ (R : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)).trans_eq (Real.rpow_one _)
    exact_mod_cast (hR₁_le.trans hpow)
  have hR₂_ge_1 : 1 ≤ R / R₁ := Nat.div_pos hR₁_le_R (by omega)
  have hpt := goldfeld_selberg_pointwise (u₀ := u₀) hM h2M hd_prime hb3 hMb hbd_nat hbR hR₁_ge_2
    hR₂_ge_1 hX_pos (by linarith) hrank_pt
  -- Bound log (R₂ + 1) ≥ ((1 - δ)(1 - 2δ)/2) * log y:
  have hlogR₂_ge : ((1 - δ) * (1 - 2 * δ) / 2) * Real.log y ≤ Real.log ((R₂ : ℝ) + 1) := by
    have hR₂_gt : (R : ℝ) / (R₁ : ℝ) < (R₂ : ℝ) + 1 := by
      have h1 := Nat.div_add_mod R R₁; have h2 := Nat.mod_lt R (by omega : 0 < R₁)
      have hR₁_pos : (0 : ℝ) < R₁ := by exact_mod_cast (by omega : 0 < R₁)
      have hR_lt : R < (R₂ + 1) * R₁ := by
        dsimp only [R₂]; rw [add_mul, one_mul, mul_comm (R / R₁) R₁]; omega
      rw [div_lt_iff₀ hR₁_pos]
      exact_mod_cast hR_lt
    have hR_div_ge : R_real ^ (1 - δ) / 2 ≤ (R : ℝ) / (R₁ : ℝ) := by
      have h1 : (R : ℝ) ^ (1 - δ) ≤ (R : ℝ) / (R₁ : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < R₁) : (0 : ℝ) < R₁)]
        calc (R : ℝ) ^ (1 - δ) * (R₁ : ℝ)
            ≤ (R : ℝ) ^ (1 - δ) * (R : ℝ) ^ δ := mul_le_mul_of_nonneg_left hR₁_le (by positivity)
          _ = (R : ℝ) := by rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < R)), sub_add_cancel, Real.rpow_one]
      have h2 : R_real ^ (1 - δ) / 2 ≤ (R : ℝ) ^ (1 - δ) := by
        calc R_real ^ (1 - δ) / 2
            ≤ (R_real / 2) ^ (1 - δ) := by
              rw [Real.div_rpow (by positivity) two_pos.le]
              refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
              exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 1 - δ ≤ 1)).trans_eq (Real.rpow_one 2)
          _ ≤ (R : ℝ) ^ (1 - δ) := Real.rpow_le_rpow (by positivity) hR_ge_half (by linarith)
      exact h2.trans h1
    have hR_pow_ge : y ^ ((1 - δ) * (1 - 2 * δ) / 2) ≤ R_real ^ (1 - δ) / 2 := by
      have h2_le : (2 : ℝ) ≤ y ^ ((1 - δ) * δ / 2) := by
        refine (show (2 : ℝ) ≤ X ^ ((1 - α) * δ / 8) by linarith).trans ?_
        have hexp2 : (1 - α) * δ / 8 ≤ (1 - α) / 2 * ((1 - δ) * δ / 2) := by
          have h1 : (1 / 8 : ℝ) ≤ (1 - δ) / 4 := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 h1αδ.le
          linarith
        calc X ^ ((1 - α) * δ / 8)
            ≤ X ^ ((1 - α) / 2 * ((1 - δ) * δ / 2)) :=
              Real.rpow_le_rpow_of_exponent_le hX1.le hexp2
          _ = (X ^ ((1 - α) / 2)) ^ ((1 - δ) * δ / 2) :=
              Real.rpow_mul hX_pos.le ((1 - α) / 2) ((1 - δ) * δ / 2)
          _ ≤ y ^ ((1 - δ) * δ / 2) := Real.rpow_le_rpow (by positivity) hy_ge_half (by positivity)
      rw [le_div_iff₀ two_pos]
      exact (mul_le_mul_of_nonneg_left h2_le (by positivity)).trans_eq (by
        rw [← Real.rpow_add hy_pos]; dsimp only [R_real]; rw [← Real.rpow_mul hy_pos.le]; ring_nf)
    have hlog := Real.log_le_log (by positivity) (hR_pow_ge.trans (hR_div_ge.trans hR₂_gt.le))
    rwa [Real.log_rpow hy_pos] at hlog
  -- Combine main term + remainder term.
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd_prime.two_le
    linarith
  have hMt_pos : (0 : ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr hM
  have hV_pos : 0 < siftDensity M b := siftDensity_pos h2M
  have hmain_le :
      (1 / (1 - δ)) * (siftDensity M b / ((M.totient : ℝ) * ((d : ℝ) - 1))) *
        (X / Real.log ((R₂ : ℝ) + 1)) ≤
      (2 + ε / 2) * (siftDensity M b / ((M.totient : ℝ) * ((d : ℝ) - 1))) * (X / Real.log y) := by
    have h1 : X / Real.log ((R₂ : ℝ) + 1) ≤
        (2 / ((1 - δ) * (1 - 2 * δ))) * (X / Real.log y) := by
      have hpos : 0 < ((1 - δ) * (1 - 2 * δ) / 2) * Real.log y := by positivity
      exact (div_le_div_of_nonneg_left hX_pos.le hpos hlogR₂_ge).trans_eq (by field_simp)
    have hcoeff : (1 / (1 - δ)) * (2 / ((1 - δ) * (1 - 2 * δ))) ≤ 2 + ε / 2 := by
      have hden_pos : 0 < (1 - δ) ^ 2 * (1 - 2 * δ) := by positivity
      rw [show (1 / (1 - δ)) * (2 / ((1 - δ) * (1 - 2 * δ))) = 2 / ((1 - δ) ^ 2 * (1 - 2 * δ)) by
          field_simp,
        div_le_iff₀ hden_pos]
      have hδ_ε : δ ≤ ε / 32 := min_le_left _ _
      have hden_ge : 1 - 4 * δ ≤ (1 - δ) ^ 2 * (1 - 2 * δ) := by
        have h1 : 2 * δ ≤ 5 := by linarith
        have h2 : 0 ≤ δ ^ 2 * (5 - 2 * δ) := mul_nonneg (sq_nonneg δ) (by linarith)
        have heq : (1 - δ) ^ 2 * (1 - 2 * δ) - (1 - 4 * δ) = δ ^ 2 * (5 - 2 * δ) := by ring
        linarith
      have hmul_ε : (ε / 2) * (4 * δ) ≤ ε / 16 := by
        have := mul_le_mul_of_nonneg_left (show 4 * δ ≤ 1 / 8 by linarith) (by linarith : 0 ≤ ε / 2)
        linarith
      have hlin : 2 ≤ (2 + ε / 2) * (1 - 4 * δ) := by
        have heq : (2 + ε / 2) * (1 - 4 * δ) = 2 + ε / 2 - 8 * δ - (ε / 2) * (4 * δ) := by ring
        linarith
      exact hlin.trans (mul_le_mul_of_nonneg_left hden_ge (by linarith))
    calc (1 / (1 - δ)) * (siftDensity M b / ((M.totient : ℝ) * ((d : ℝ) - 1))) *
          (X / Real.log ((R₂ : ℝ) + 1))
        ≤ (1 / (1 - δ)) * (siftDensity M b / ((M.totient : ℝ) * ((d : ℝ) - 1))) *
            ((2 / ((1 - δ) * (1 - 2 * δ))) * (X / Real.log y)) := by
            have : 0 ≤ 1 - δ := by linarith
            gcongr
      _ = ((1 / (1 - δ)) * (2 / ((1 - δ) * (1 - 2 * δ)))) *
            (siftDensity M b / ((M.totient : ℝ) * ((d : ℝ) - 1))) * (X / Real.log y) := by ring
      _ ≤ (2 + ε / 2) * (siftDensity M b / ((M.totient : ℝ) * ((d : ℝ) - 1))) * (X / Real.log y) := by
            gcongr
  have herr_le : (R : ℝ) + 1 + ((R : ℝ) * (Real.log (R : ℝ) + 1)) ^ 2 ≤
      (ε / 2) * (siftDensity M b / ((M.totient : ℝ) * ((d : ℝ) - 1))) * (X / Real.log y) :=
    goldfeld_selberg_err_le hM h2M hd_prime hε hδ hδ_le h1α hcV hX1 hlogX h4_le_b hlogb_pos
      hlogb_le rfl hy_ge_half hy_pos hlogy_pos hlogy_le hR_ge_4 hR_le_real (hVlow M b h2M hb3) hrem
  linarith [hpt, hmain_le, herr_le]

end MersennePrimes.Goldfeld
