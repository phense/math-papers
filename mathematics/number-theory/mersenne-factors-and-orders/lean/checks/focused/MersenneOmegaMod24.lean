module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-! A lower bound on the product of admissible factors from congruences modulo 24. -/

public section

open scoped BigOperators
open Finset Real

namespace MersennePrimes.Round18B

/-! ### 1. Round 18B Theorem 18B-2: Sharp Mod-24 Pointwise Bound on `ω(M_p)` -/

/-- Exact mod-24 admissibility condition on `k = (q - 1) / (2 * p)` for a prime divisor `q ∣ 2^p - 1`. -/
@[expose] def AllowedK (p k : ℕ) : Prop :=
  1 ≤ k ∧ ((2 * p * k + 1) % 8 = 1 ∨ (2 * p * k + 1) % 8 = 7) ∧ (2 * p * k + 1) % 3 ≠ 0

instance (p k : ℕ) : Decidable (AllowedK p k) := by
  unfold AllowedK; infer_instance

/-- Every prime divisor `q ∣ 2 ^ p - 1` (`p ≥ 5` prime) satisfies `2 * p ∣ q - 1` and
`AllowedK p ((q - 1) / (2 * p))`. -/
private lemma factor_mod24_allowed {p q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hq : q.Prime) (hdvd : q ∣ 2 ^ p - 1) :
    2 * p ∣ q - 1 ∧ AllowedK p ((q - 1) / (2 * p)) := by
  have h1le : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by omega)
  have hq_odd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | hodd
    · have : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
      omega
    · exact hodd
  have : Fact q.Prime := ⟨hq⟩
  have h2p : (2 : ZMod q) ^ p = 1 := by
    have h0 : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hord_dvd : orderOf (2 : ZMod q) ∣ p := orderOf_dvd_of_pow_eq_one h2p
  have hord_ne1 : orderOf (2 : ZMod q) ≠ 1 := by
    intro h1'
    have h2eq1 : (2 : ZMod q) = 1 := by simpa [h1'] using pow_orderOf_eq_one (2 : ZMod q)
    have h10 : (1 : ZMod q) = 0 := by linear_combination h2eq1
    exact one_ne_zero h10
  have hord_eq : orderOf (2 : ZMod q) = p :=
    (hp.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
  have hq_ge3 : 3 ≤ q := by have := hq.two_le; omega
  have hq_ne2 : q ≠ 2 := by omega
  have h2ne : (2 : ZMod q) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp h0); omega
  have hp_dvd : p ∣ q - 1 := hord_eq ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)
  have h2_dvd : 2 ∣ q - 1 := ⟨(q - 1) / 2, by omega⟩
  have hcop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
    have := ((Nat.dvd_prime hp).mp h).resolve_left (by decide); omega
  have h2p_dvd : 2 * p ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  set k := (q - 1) / (2 * p)
  have hq_eq : q = 2 * p * k + 1 := by
    have hmul : 2 * p * k = q - 1 := Nat.mul_div_cancel' h2p_dvd
    have hq1 : 1 ≤ q := hq.one_lt.le
    omega
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by
    rw [hk0, mul_zero] at hq_eq; omega
  -- Show `(2 / q) = 1`, hence `q % 8 = 1 ∨ q % 8 = 7`:
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h2sq : IsSquare (2 : ZMod q) := by
    refine ⟨(2 : ZMod q) ^ ((p + 1) / 2), ?_⟩
    rw [← pow_add, show (p + 1) / 2 + (p + 1) / 2 = p + 1 by omega, pow_succ, h2p, one_mul]
  have hleg : legendreSym q 2 = 1 := by
    have hne : ((2 : ℤ) : ZMod q) ≠ 0 := by simpa using h2ne
    exact (legendreSym.eq_one_iff q hne).mpr (by simpa using h2sq)
  have hq_mod8 : q % 8 = 1 ∨ q % 8 = 7 := by
    rw [legendreSym.at_two hq_ne2] at hleg
    have hq8 : (q : ZMod 8) = ((q % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod q 8).symm
    have hrem : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
    rcases hrem with h1 | h3 | h5 | h7
    · exact Or.inl h1
    · exfalso; rw [hq8, h3] at hleg; revert hleg; decide
    · exfalso; rw [hq8, h5] at hleg; revert hleg; decide
    · exact Or.inr h7
  -- Show `q % 3 ≠ 0` since `q = 2*p*k + 1 ≥ 11 > 3` and `q` is prime:
  have hq_mod3 : q % 3 ≠ 0 := fun h0 ↦ by
    have h3dvd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    have := ((Nat.dvd_prime hq).mp h3dvd).resolve_left (by decide)
    omega
  refine ⟨h2p_dvd, hk1, ?_, ?_⟩
  · rwa [← hq_eq]
  · rwa [← hq_eq]

/-- `AllowedK p k` depends only on `p % 12` and `k % 12` (for `1 ≤ k`). -/
private lemma allowedK_iff_mod12 {p k : ℕ} (hk : 1 ≤ k) :
    AllowedK p k ↔ ((2 * (p % 12) * (k % 12) + 1) % 8 = 1 ∨
      (2 * (p % 12) * (k % 12) + 1) % 8 = 7) ∧
      (2 * (p % 12) * (k % 12) + 1) % 3 ≠ 0 := by
  unfold AllowedK
  have h8 : (2 * p * k + 1) % 8 = (2 * (p % 12) * (k % 12) + 1) % 8 := by
    have hp4 : p % 4 = (p % 12) % 4 := by omega
    have hk4 : k % 4 = (k % 12) % 4 := by omega
    have hmul : (p * k) % 4 = ((p % 12) * (k % 12)) % 4 := by
      rw [Nat.mul_mod, hp4, hk4, ← Nat.mul_mod]
    have h2mul : (2 * p * k) % 8 = (2 * (p % 12) * (k % 12)) % 8 := by
      rw [mul_assoc, mul_assoc]; omega
    omega
  have h3 : (2 * p * k + 1) % 3 = (2 * (p % 12) * (k % 12) + 1) % 3 := by
    have hp3 : p % 3 = (p % 12) % 3 := by omega
    have hk3 : k % 3 = (k % 12) % 3 := by omega
    have hmul : (p * k) % 3 = ((p % 12) * (k % 12)) % 3 := by
      rw [Nat.mul_mod, hp3, hk3, ← Nat.mul_mod]
    rw [mul_assoc, mul_assoc]
    omega
  rw [h8, h3]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hk, h⟩⟩

/-- Finite check on every block of length `r ≤ 12` and every residue `p₀ ∈ {1, 5, 7, 11}`. -/
private lemma allowedK_block_le :
    ∀ p₀ ∈ ({1, 5, 7, 11} : Finset ℕ), ∀ r ∈ Finset.Icc 0 12,
      ((Finset.Icc 1 r).filter fun k ↦
        ((2 * p₀ * (k % 12) + 1) % 8 = 1 ∨ (2 * p₀ * (k % 12) + 1) % 8 = 7) ∧
        (2 * p₀ * (k % 12) + 1) % 3 ≠ 0).card ≤ (r + 2) / 3 := by
  decide

/-- Period-12 counting lemma: for every prime `p ≥ 5` and every `m : ℕ`,
at most `(m + 2) / 3` integers in `[1, m]` satisfy `AllowedK p`. -/
private lemma card_allowedK_Icc_le {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℕ) :
    ((Finset.Icc 1 m).filter (AllowedK p)).card ≤ (m + 2) / 3 := by
  have hp12 : p % 12 ∈ ({1, 5, 7, 11} : Finset ℕ) := by
    have h2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have h3 : p % 3 ≠ 0 := fun h0 ↦ by
      have := ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by decide)
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  -- Prove by strong induction on `m`: base `m ≤ 12`, step `m = n + 12`.
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm12 : m ≤ 12
    · have heq : (Finset.Icc 1 m).filter (AllowedK p) =
          (Finset.Icc 1 m).filter fun k ↦
            ((2 * (p % 12) * (k % 12) + 1) % 8 = 1 ∨ (2 * (p % 12) * (k % 12) + 1) % 8 = 7) ∧
            (2 * (p % 12) * (k % 12) + 1) % 3 ≠ 0 := by
        refine Finset.filter_congr fun k hk ↦ ?_
        exact allowedK_iff_mod12 (Finset.mem_Icc.mp hk).1
      rw [heq]
      exact allowedK_block_le (p % 12) hp12 m (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hm12⟩)
    · push Not at hm12
      set n := m - 12
      have hmn : m = n + 12 := by omega
      have hsplit : Finset.Icc 1 m = Finset.Icc 1 n ∪ Finset.Icc (n + 1) (n + 12) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint ((Finset.Icc 1 n).filter (AllowedK p))
          ((Finset.Icc (n + 1) (n + 12)).filter (AllowedK p)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk1).1).2
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk2).1).1
        omega
      have hblock_card : ((Finset.Icc (n + 1) (n + 12)).filter (AllowedK p)).card ≤ 4 := by
        -- Biject `k ↦ (k - 1) % 12 + 1` onto `Icc 1 12` preserving `k % 12`!
        let g : ℕ → ℕ := fun k ↦ (k - 1) % 12 + 1
        have hsub : ((Finset.Icc (n + 1) (n + 12)).filter (AllowedK p)).image g ⊆
            (Finset.Icc 1 12).filter fun j ↦
              ((2 * (p % 12) * (j % 12) + 1) % 8 = 1 ∨ (2 * (p % 12) * (j % 12) + 1) % 8 = 7) ∧
              (2 * (p % 12) * (j % 12) + 1) % 3 ≠ 0 := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
          have hkI := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
          have hkA := (allowedK_iff_mod12 (by omega : 1 ≤ k)).mp (Finset.mem_filter.mp hk).2
          have hg_mod : g k % 12 = k % 12 := by dsimp [g]; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [g]; omega, by dsimp [g]; omega⟩, ?_⟩
          rwa [hg_mod]
        have hinj : Set.InjOn g (((Finset.Icc (n + 1) (n + 12)).filter (AllowedK p)) : Set ℕ) := by
          intro a ha b hb hab
          have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
          have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
          dsimp [g] at hab
          omega
        calc ((Finset.Icc (n + 1) (n + 12)).filter (AllowedK p)).card
            = (((Finset.Icc (n + 1) (n + 12)).filter (AllowedK p)).image g).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((Finset.Icc 1 12).filter fun j ↦
                ((2 * (p % 12) * (j % 12) + 1) % 8 = 1 ∨ (2 * (p % 12) * (j % 12) + 1) % 8 = 7) ∧
                (2 * (p % 12) * (j % 12) + 1) % 3 ≠ 0).card := Finset.card_le_card hsub
          _ ≤ (12 + 2) / 3 := allowedK_block_le (p % 12) hp12 12 (by decide)
      have hih : ((Finset.Icc 1 n).filter (AllowedK p)).card ≤ (n + 2) / 3 := ih n (by omega)
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
      omega

/-- Product lower bound on any finite set `T` of `AllowedK p`-admissible integers:
`∏ j ∈ Finset.range T.card, (3 * j + 1) ≤ ∏ x ∈ T, x`. -/
private lemma prod_three_mul_add_one_le {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (T : Finset ℕ) (hT : ∀ x ∈ T, AllowedK p x) :
    ∏ j ∈ Finset.range T.card, (3 * j + 1) ≤ ∏ x ∈ T, x := by
  induction hn : T.card generalizing T with
  | zero => rw [Finset.card_eq_zero.mp hn]; simp
  | succ w ih =>
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    set m := T.max' hne
    have hm_mem : m ∈ T := Finset.max'_mem T hne
    have hsub : T ⊆ (Finset.Icc 1 m).filter (AllowedK p) := fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hT x hx).1, Finset.le_max' T x hx⟩, hT x hx⟩
    have hm_ge : 3 * w + 1 ≤ m := by
      have h1 := le_trans (Finset.card_le_card hsub) (card_allowedK_Icc_le hp hp5 m)
      omega
    have herase_card : (T.erase m).card = w := by
      rw [Finset.card_erase_of_mem hm_mem, hn]; omega
    have ih' : ∏ j ∈ Finset.range w, (3 * j + 1) ≤ ∏ x ∈ T.erase m, x :=
      ih (T.erase m) (fun x hx ↦ hT x (Finset.mem_of_mem_erase hx)) herase_card
    rw [Finset.prod_range_succ, mul_comm, ← Finset.mul_prod_erase T (fun x ↦ x) hm_mem]
    exact Nat.mul_le_mul hm_ge ih'

/-- **Round 18B Theorem 18B-2 (`mersenne_omega_mod24_bound`):**
For EVERY prime `p ≥ 5`, writing `w = (2 ^ p - 1).primeFactors.card`,
`(2 * p) ^ w * ∏ j ∈ Finset.range w, (3 * j + 1) < 2 ^ p`. -/
theorem mersenne_omega_mod24_bound {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (2 * p) ^ (2 ^ p - 1).primeFactors.card *
      (∏ j ∈ Finset.range (2 ^ p - 1).primeFactors.card, (3 * j + 1)) < 2 ^ p := by
  set S := (2 ^ p - 1).primeFactors
  have hMp_pos : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := le_self_pow₀ (by omega) hp.ne_zero
    omega
  have hprod_le : ∏ q ∈ S, q ≤ 2 ^ p - 1 :=
    Nat.le_of_dvd hMp_pos (Nat.prod_primeFactors_dvd (2 ^ p - 1))
  let k : ℕ → ℕ := fun q ↦ (q - 1) / (2 * p)
  have hk_prop : ∀ q ∈ S, q = 2 * p * k q + 1 ∧ AllowedK p (k q) := fun q hq ↦ by
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hdvd : q ∣ 2 ^ p - 1 := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨h2p, hall⟩ := factor_mod24_allowed hp hp5 hqP hdvd
    have hmul : 2 * p * k q = q - 1 := Nat.mul_div_cancel' h2p
    have hq1 : 1 ≤ q := hqP.one_lt.le
    exact ⟨by omega, hall⟩
  have hk_inj : Set.InjOn k (S : Set ℕ) := fun a ha b hb hab ↦ by
    have ha' := (hk_prop a (Finset.mem_coe.mp ha)).1
    have hb' := (hk_prop b (Finset.mem_coe.mp hb)).1
    rw [ha', hb', hab]
  have hK_card : (S.image k).card = S.card := Finset.card_image_of_injOn hk_inj
  have hK_prod : ∏ j ∈ Finset.range S.card, (3 * j + 1) ≤ ∏ x ∈ S.image k, x := by
    rw [← hK_card]
    refine prod_three_mul_add_one_le hp hp5 (S.image k) fun x hx ↦ ?_
    rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
    exact (hk_prop q hq).2
  have hprod_ge : (2 * p) ^ S.card * (∏ j ∈ Finset.range S.card, (3 * j + 1)) ≤ ∏ q ∈ S, q := by
    calc (2 * p) ^ S.card * (∏ j ∈ Finset.range S.card, (3 * j + 1))
        ≤ (2 * p) ^ S.card * ∏ x ∈ S.image k, x := Nat.mul_le_mul_left _ hK_prod
      _ = (2 * p) ^ S.card * ∏ q ∈ S, k q := by rw [Finset.prod_image hk_inj]
      _ = (∏ _q ∈ S, (2 * p)) * ∏ q ∈ S, k q := by rw [Finset.prod_const]
      _ = ∏ q ∈ S, (2 * p * k q) := (Finset.prod_mul_distrib).symm
      _ ≤ ∏ q ∈ S, q := by
          gcongr with q hq
          have := (hk_prop q hq).1; omega
  omega

end MersennePrimes.Round18B
