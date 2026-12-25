module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# Control C6 (Fermat Pépin Parity-Breaking Twin), Mersenne–3 Coprimality, & Ultraproduct Divisibility
(Round 15, Attack 1 Theorem 1D.1 & Attack 4 Theorems W2-B, W4-B)

Formalizes three sharp unconditional structural results from Round 15 under standard Lean axioms:

1. **C6 Fermat Pépin Parity-Breaking Twin (`fermat_pepin_gcd`, `pepin_pairwise_coprime`,
   `pepin_prime_divisor_ge_six_fermat_sub_five`):**
   For `F_n = 2^(2^n) + 1` and `Q_n = (3^(2^(2^n - 1)) + 1) / 2` (`n ≥ 1`):
   - `Q_n` is odd and pairwise coprime (`Nat.Coprime (Q_m) (Q_n)` for `1 ≤ m < n`);
   - `Nat.gcd (F_n) (Q_n) = if (F_n).Prime then F_n else 1` (exact C6 twin of `gcd(M_p, S_{p-2})`);
   - Whenever `F_n` is composite, every prime divisor `q ∣ Q_n` satisfies `6 * F_n - 5 ≤ q`.
2. **Unconditional Mersenne–Base-3 Coprimality (`mersenne_coprime_three_pow_sub_one` &
   `sophie_germain_dvd_gcd_two_three`):**
   - For every odd prime `p ≥ 3`, if `2^p - 1` is prime then `Nat.Coprime (2^p - 1) (3^p - 1)`
     (via `(3 / M_p) = -1` and `p ∣ (M_p - 1) / 2`);
   - Conversely, every Sophie Germain prime `p > 3` with `p % 4 = 3` and `(2p + 1).Prime`
     satisfies `(2p + 1) ∣ Nat.gcd (2^p - 1) (3^p - 1)`, refuting C5 whenever infinitely many
     `gcd(2^p - 1, 3^p - 1) > 1` occur.
3. **Infinite Multiplicative Divisibility of `2` in `ZMod (2^p - 1)` (`mersenne_two_is_kth_power`):**
   For every `k ≥ 1` and every prime `p > k`, there exists `x : ZMod (2^p - 1)` with `x^k = 2`
   (the exact first-order `L_ring(2)` sentence separating `M_p` from C1, C2, and C6 Fermat!).
-/

public section

namespace MersennePrimes.FermatPepinTwin

private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma legendreSym_three_one : legendreSym 3 1 = 1 := by simp

private lemma legendreSym_three_two : legendreSym 3 2 = -1 := by
  rw [legendreSym.at_two (by decide)]
  decide

/-! ### 1. C6 Fermat Control — Exact Pépin Parity-Breaking Twin `Q_n` -/

/-- `n`-th Fermat number `F_n = 2^(2^n) + 1`. -/
@[expose] def fermat (n : ℕ) : ℕ := 2 ^ (2 ^ n) + 1

/-- `n`-th Pépin witness `Q_n = (3^(2^(2^n - 1)) + 1) / 2` (`n ≥ 1`). -/
@[expose] def pepin (n : ℕ) : ℕ := (3 ^ (2 ^ (2 ^ n - 1)) + 1) / 2

private lemma two_dvd_three_pow_add_one (e : ℕ) : 2 ∣ 3 ^ e + 1 := by
  have hodd : 3 ^ e % 2 = 1 := by
    rw [Nat.pow_mod]; norm_num
  omega

theorem two_mul_pepin (n : ℕ) : 2 * pepin n = 3 ^ (2 ^ (2 ^ n - 1)) + 1 :=
  Nat.mul_div_cancel' (two_dvd_three_pow_add_one _)

/-- `Q_n` is odd for every `n ≥ 1`. -/
theorem pepin_odd {n : ℕ} (hn : 1 ≤ n) : Odd (pepin n) := by
  have h2n : 2 ≤ 2 ^ n := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
  have he_even : 2 ∣ 2 ^ (2 ^ n - 1) := dvd_pow_self 2 (by omega)
  obtain ⟨m, hm⟩ := he_even
  have hmod4 : 3 ^ (2 ^ (2 ^ n - 1)) % 4 = 1 := by
    rw [hm, pow_mul, Nat.pow_mod]
    norm_num
  have h2q := two_mul_pepin n
  rw [Nat.odd_iff]
  omega

/-- For `1 ≤ m < n`, `2 * pepin m ∣ 3^(2^(2^n - 1)) - 1`, hence `pepin m` and `pepin n` are coprime. -/
theorem pepin_pairwise_coprime {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    Nat.Coprime (pepin m) (pepin n) := by
  have hlt : 2 ^ m - 1 < 2 ^ n - 1 := by
    have h1 : 2 ^ m < 2 ^ n := Nat.pow_lt_pow_right (by decide) hmn
    have h2 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
    omega
  set A := 2 ^ (2 ^ m - 1)
  set B := 2 ^ (2 ^ n - 1)
  have h2A_dvd_B : 2 * A ∣ B := by
    have hstep : 2 * A = 2 ^ ((2 ^ m - 1) + 1) := by rw [pow_succ']
    rw [hstep]
    exact Nat.pow_dvd_pow 2 hlt
  obtain ⟨t, ht⟩ := h2A_dvd_B
  -- 3^A + 1 divides 3^(2A) - 1, which divides 3^(2A*t) - 1 = 3^B - 1
  have h1 : 3 ^ A + 1 ∣ 3 ^ (2 * A) - 1 := by
    have hsq : 3 ^ (2 * A) - 1 = (3 ^ A + 1) * (3 ^ A - 1) := by
      have hge1 : 1 ≤ 3 ^ A := Nat.one_le_pow _ _ (by decide)
      have hge2 : 1 ≤ 3 ^ (2 * A) := Nat.one_le_pow _ _ (by decide)
      zify [hge1, hge2]
      rw [two_mul, pow_add]
      ring
    exact ⟨3 ^ A - 1, hsq⟩
  have h2 : 3 ^ (2 * A) - 1 ∣ 3 ^ B - 1 := by
    conv_rhs => rw [ht, pow_mul]
    exact Nat.sub_one_dvd_pow_sub_one (3 ^ (2 * A)) t
  have hdvd_sub : 2 * pepin m ∣ 3 ^ B - 1 := by
    rw [two_mul_pepin m]
    exact dvd_trans h1 h2
  -- So gcd(pepin m, pepin n) divides (3^B + 1) - (3^B - 1) = 2, and pepin m is odd!
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd (pepin m) (pepin n)
  have hg_m : g ∣ pepin m := Nat.gcd_dvd_left _ _
  have hg_n : g ∣ pepin n := Nat.gcd_dvd_right _ _
  have hg_sub : g ∣ 3 ^ B - 1 := dvd_trans (dvd_trans hg_m (dvd_mul_left _ 2)) hdvd_sub
  have hg_add : g ∣ 3 ^ B + 1 := by
    rw [← two_mul_pepin n]
    exact dvd_trans hg_n (dvd_mul_left _ 2)
  have hg_two : g ∣ 2 := by
    have hdiff : (3 ^ B + 1) - (3 ^ B - 1) = 2 := by
      have hge1 : 1 ≤ 3 ^ B := Nat.one_le_pow _ _ (by decide)
      omega
    rw [← hdiff]
    exact Nat.dvd_sub hg_add hg_sub
  have hg_odd : Odd g := by
    obtain ⟨c, hc⟩ := hg_m
    have hodd := pepin_odd hm
    rw [hc] at hodd
    exact (Nat.odd_mul.mp hodd).1
  rcases (Nat.dvd_prime Nat.prime_two).mp hg_two with h1' | h2'
  · exact h1'
  · exfalso; rw [h2'] at hg_odd; exact (by decide : ¬ Odd 2) hg_odd

/-- Every prime divisor `q ∣ pepin n` (`n ≥ 1`) satisfies `2^(2^n) ∣ q - 1` and `q ≥ F_n`.
Moreover, if `q ≠ F_n` then `6 * F_n - 5 ≤ q`. -/
theorem pepin_prime_divisor_structure {n q : ℕ} (hn : 1 ≤ n) (hq : q.Prime) (hdvd : q ∣ pepin n) :
    2 ^ (2 ^ n) ∣ q - 1 ∧ fermat n ≤ q ∧ (q ≠ fermat n → 6 * fermat n - 5 ≤ q) := by
  have : Fact q.Prime := ⟨hq⟩
  have hq_odd : q ≠ 2 := by
    intro h2; subst h2
    have := pepin_odd hn
    obtain ⟨c, hc⟩ := hdvd
    rw [hc] at this; exact (by decide : ¬ Odd 2) (Nat.odd_mul.mp this).1
  have hq_ne3 : q ≠ 3 := by
    intro h3; subst h3
    have h2q := two_mul_pepin n
    have h3dvd : 3 ∣ 3 ^ (2 ^ (2 ^ n - 1)) + 1 := by
      rw [← h2q]; exact dvd_trans hdvd (dvd_mul_left _ 2)
    have h3p : 3 ∣ 3 ^ (2 ^ (2 ^ n - 1)) := dvd_pow_self 3 (by positivity)
    have : 3 ∣ 1 := (Nat.dvd_add_right h3p).mp h3dvd
    have := Nat.le_of_dvd (by decide) this; omega
  set E := 2 ^ (2 ^ n - 1)
  have h2E : 2 * E = 2 ^ (2 ^ n) := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
    rw [← pow_succ', Nat.sub_add_cancel h1]
  have h3E_neg1 : (3 : ZMod q) ^ E = -1 := by
    have hdiv : q ∣ 3 ^ E + 1 := by
      rw [← two_mul_pepin n]; exact dvd_trans hdvd (dvd_mul_left _ 2)
    have hz : ((3 ^ E + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hneg1_ne1 : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h20 : ((2 : ℕ) : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 = 0 := by linear_combination -h
      exact_mod_cast this
    have := (Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp h20)
    have := hq.two_le; omega
  have h3pow_1 : (3 : ZMod q) ^ (2 ^ (2 ^ n)) = 1 := by
    rw [← h2E, mul_comm, pow_mul, h3E_neg1]; norm_num
  have hord : orderOf (3 : ZMod q) = 2 ^ (2 ^ n) := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
    have hsub : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel h1
    rw [← hsub]
    refine orderOf_eq_prime_pow (p := 2) (n := 2 ^ n - 1) ?_ (by rw [hsub]; exact h3pow_1)
    change (3 : ZMod q) ^ E ≠ 1
    rw [h3E_neg1]; exact hneg1_ne1
  have h3ne0 : (3 : ZMod q) ≠ 0 := by
    intro h0
    have := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp ((ZMod.natCast_eq_zero_iff 3 q).mp h0)
    have := hq.two_le; omega
  have hdvd_q1 : 2 ^ (2 ^ n) ∣ q - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h3ne0)
  obtain ⟨k, hk⟩ := hdvd_q1
  have hk_pos : 1 ≤ k := by
    by_contra! hk0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk
    have := hq.two_le; omega
  have hq_eq : q = 1 + k * 2 ^ (2 ^ n) := by
    rw [mul_comm] at hk
    have := hq.two_le; omega
  have hferm_le : fermat n ≤ q := by
    unfold fermat; nlinarith
  refine ⟨⟨k, hk⟩, hferm_le, fun hne ↦ ?_⟩
  have h2n_ge2 : 2 ≤ 2 ^ n := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
  have h4_dvd : 4 ∣ 2 ^ (2 ^ n) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_dvd_pow 2 h2n_ge2
  have hq_mod4 : q % 4 = 1 := by
    obtain ⟨t, ht⟩ := h4_dvd
    have hq_eq' : q = 1 + 4 * (k * t) := by rw [hq_eq, ht]; ring
    omega
  have hpow_mod3 : 2 ^ (2 ^ n) % 3 = 1 := by
    have hev : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    obtain ⟨m, hm⟩ := hev
    rw [hm, pow_mul, Nat.pow_mod]; norm_num
  have hleg_eq : legendreSym q 3 = legendreSym 3 q := by
    have hrec := legendreSym.quadratic_reciprocity (p := q) (q := 3) hq_odd (by decide) hq_ne3
    have hpow_even : Even (q / 2 * (3 / 2)) := ⟨q / 4, by omega⟩
    rw [hpow_even.neg_one_pow] at hrec
    norm_num at hrec
    have h3q_vals : legendreSym 3 q = 1 ∨ legendreSym 3 q = -1 :=
      legendreSym.eq_one_or_neg_one (p := 3) (a := (q : ℤ)) (by
        intro h0
        have : 3 ∣ q := by
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd (q : ℤ) 3).mp h0
          exact_mod_cast this
        exact hq_ne3 ((Nat.prime_dvd_prime_iff_eq (by decide) hq).mp this |>.symm))
    rcases h3q_vals with h | h <;> rw [h] at hrec <;> linarith
  have hEuler : (legendreSym q 3 : ZMod q) = (3 : ZMod q) ^ (q / 2) := by
    simpa using legendreSym.eq_pow q 3
  have hq2 : q / 2 = E * k := by
    have hq1 : q - 1 = 2 * (E * k) := by rw [hk, ← h2E]; ring
    have := hq.two_le; omega
  have hEuler_val : (legendreSym q 3 : ZMod q) = (-1 : ZMod q) ^ k := by
    rw [hEuler, hq2, pow_mul, h3E_neg1]
  have hk_ge6 : 6 ≤ k := by
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · -- k = 2j even: (3 / q) = +1 → q % 3 = 1 → k % 3 = 0 → j ≥ 3 → k ≥ 6
      have hleg1 : legendreSym q 3 = 1 := by
        have hz : (legendreSym q 3 : ZMod q) = 1 := by
          rw [hEuler_val, hj, ← two_mul, pow_mul]; norm_num
        rcases legendreSym.eq_one_or_neg_one (p := q) (a := (3 : ℤ)) (by simpa using h3ne0) with h | h
        · exact h
        · exfalso; rw [h] at hz; exact hneg1_ne1 (by simpa using hz)
      have hleg3 : legendreSym 3 q = 1 := hleg_eq.symm.trans hleg1
      have hq_mod3 : q % 3 = 1 := by
        have hq3_ne : q % 3 ≠ 0 := fun h0 ↦ hq_ne3 ((Nat.prime_dvd_prime_iff_eq (by decide) hq).mp
          (Nat.dvd_of_mod_eq_zero h0) |>.symm)
        have hq3_ne2 : q % 3 ≠ 2 := by
          intro h2
          have hval : legendreSym 3 q = -1 := by
            rw [legendreSym.mod 3 q]
            have hmodZ : (q : ℤ) % ((3 : ℕ) : ℤ) = 2 := by norm_num; omega
            rw [hmodZ]; exact legendreSym_three_two
          omega
        omega
      have hk_mod3 : k % 3 = 0 := by
        have h1 : q % 3 = (1 + k * 2 ^ (2 ^ n)) % 3 := by rw [hq_eq]
        rw [Nat.add_mod, Nat.mul_mod, hpow_mod3] at h1
        omega
      omega
    · -- k = 2j + 1 odd: (3 / q) = -1 → q % 3 = 2 → k % 3 = 1; since q ≠ F_n, k ≠ 1 so k ≥ 7 ≥ 6
      have hlegm1 : legendreSym q 3 = -1 := by
        have hz : (legendreSym q 3 : ZMod q) = -1 := by
          rw [hEuler_val, hj, pow_succ, pow_mul]; norm_num
        rcases legendreSym.eq_one_or_neg_one (p := q) (a := (3 : ℤ)) (by simpa using h3ne0) with h | h
        · exfalso; rw [h] at hz; exact hneg1_ne1 (by simpa using hz.symm)
        · exact h
      have hleg3 : legendreSym 3 q = -1 := hleg_eq.symm.trans hlegm1
      have hq_mod3 : q % 3 = 2 := by
        have hq3_ne : q % 3 ≠ 0 := fun h0 ↦ hq_ne3 ((Nat.prime_dvd_prime_iff_eq (by decide) hq).mp
          (Nat.dvd_of_mod_eq_zero h0) |>.symm)
        have hq3_ne1 : q % 3 ≠ 1 := by
          intro h1
          have hval : legendreSym 3 q = 1 := by
            rw [legendreSym.mod 3 q]
            have hmodZ : (q : ℤ) % ((3 : ℕ) : ℤ) = 1 := by norm_num; omega
            rw [hmodZ]; exact legendreSym_three_one
          omega
        omega
      have hk_mod3 : k % 3 = 1 := by
        have h1 : q % 3 = (1 + k * 2 ^ (2 ^ n)) % 3 := by rw [hq_eq]
        rw [Nat.add_mod, Nat.mul_mod, hpow_mod3] at h1
        omega
      have hk_ne1 : k ≠ 1 := by
        intro hk1'
        apply hne
        rw [hq_eq, hk1', one_mul, fermat, add_comm]
      omega
  unfold fermat
  have hmul : 6 * 2 ^ (2 ^ n) ≤ k * 2 ^ (2 ^ n) := Nat.mul_le_mul_right _ hk_ge6
  omega

/-- Exact C6 Fermat parity-breaking GCD dichotomy (Theorem 1D.1):
`Nat.gcd (fermat n) (pepin n) = if (fermat n).Prime then fermat n else 1` for all `n ≥ 1`. -/
theorem fermat_pepin_gcd {n : ℕ} (hn : 1 ≤ n) :
    Nat.gcd (fermat n) (pepin n) = if (fermat n).Prime then fermat n else 1 := by
  split_ifs with hprime
  · have : Fact (fermat n).Prime := ⟨hprime⟩
    have h2n_ge2 : 2 ≤ 2 ^ n := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
    have h4_dvd : 4 ∣ 2 ^ (2 ^ n) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_dvd_pow 2 h2n_ge2
    have hF_odd : fermat n ≠ 2 := by
      unfold fermat; obtain ⟨t, ht⟩ := h4_dvd; omega
    have hF_mod4 : fermat n % 4 = 1 := by
      unfold fermat; obtain ⟨t, ht⟩ := h4_dvd; omega
    have hpow_mod3 : 2 ^ (2 ^ n) % 3 = 1 := by
      have hev : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      obtain ⟨m, hm⟩ := hev
      rw [hm, pow_mul, Nat.pow_mod]; norm_num
    have hF_mod3 : fermat n % 3 = 2 := by unfold fermat; omega
    have hF_ne3 : fermat n ≠ 3 := by omega
    have hleg : legendreSym (fermat n) 3 = -1 := by
      have hrec := legendreSym.quadratic_reciprocity (p := fermat n) (q := 3) hF_odd (by decide) hF_ne3
      have hpow_even : Even (fermat n / 2 * (3 / 2)) := ⟨fermat n / 4, by omega⟩
      rw [hpow_even.neg_one_pow] at hrec
      norm_num at hrec
      have hleg3 : legendreSym 3 (fermat n) = -1 := by
        rw [legendreSym.mod 3 (fermat n)]
        have hmodZ : (fermat n : ℤ) % ((3 : ℕ) : ℤ) = 2 := by norm_num; omega
        rw [hmodZ]; exact legendreSym_three_two
      rw [hleg3] at hrec; linarith
    have hEuler : (3 : ZMod (fermat n)) ^ (fermat n / 2) = -1 := by
      have h := legendreSym.eq_pow (fermat n) 3
      rw [hleg] at h; simpa using h.symm
    have hhalf : fermat n / 2 = 2 ^ (2 ^ n - 1) := by
      unfold fermat
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
      have h2E : 2 * 2 ^ (2 ^ n - 1) = 2 ^ (2 ^ n) := by
        rw [← pow_succ', Nat.sub_add_cancel h1]
      omega
    rw [hhalf] at hEuler
    have hdvd_2Q : fermat n ∣ 2 * pepin n := by
      rw [two_mul_pepin n, ← ZMod.natCast_eq_zero_iff]
      push_cast; rw [hEuler]; ring
    have hcop2 : Nat.Coprime (fermat n) 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦
        hF_odd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h2 |>.symm)).symm
    have hdvd_Q : fermat n ∣ pepin n := hcop2.dvd_of_dvd_mul_left hdvd_2Q
    exact Nat.gcd_eq_left hdvd_Q
  · -- If F_n is composite, any prime q ∣ gcd(F_n, Q_n) has q ≥ F_n, contradicting q < F_n!
    by_contra hne1
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
    have hq_F : q ∣ fermat n := dvd_trans hqdvd (Nat.gcd_dvd_left _ _)
    have hq_Q : q ∣ pepin n := dvd_trans hqdvd (Nat.gcd_dvd_right _ _)
    have hge := (pepin_prime_divisor_structure hn hq hq_Q).2.1
    have hle := Nat.le_of_dvd (by unfold fermat; positivity) hq_F
    have heq : q = fermat n := le_antisymm hle hge
    exact hprime (heq ▸ hq)

theorem pepin_prime_divisor_ge_six_fermat_sub_five {n q : ℕ} (hn : 1 ≤ n)
    (hcomp : ¬ (fermat n).Prime) (hq : q.Prime) (hdvd : q ∣ pepin n) :
    6 * fermat n - 5 ≤ q :=
  (pepin_prime_divisor_structure hn hq hdvd).2.2 fun heq ↦ hcomp (heq ▸ hq)

/-! ### 2. Unconditional Mersenne–Base-3 Coprimality (Theorem W4-B) -/

/-- If `M_p = 2^p - 1` (`p ≥ 3` prime) is prime, then `gcd(2^p - 1, 3^p - 1) = 1` unconditionally. -/
theorem mersenne_coprime_three_pow_sub_one {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hMp : (2 ^ p - 1).Prime) :
    Nat.Coprime (2 ^ p - 1) (3 ^ p - 1) := by
  have : Fact (2 ^ p - 1).Prime := ⟨hMp⟩
  have hp_odd : Odd p := Nat.odd_iff.mpr ((hp.eq_two_or_odd).resolve_left (by omega))
  have h8 : 8 ∣ 2 ^ p := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 hp3
  have h2p_ge8 : 8 ≤ 2 ^ p := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hp3)
  have hM_mod4 : (2 ^ p - 1) % 4 = 3 := by obtain ⟨t, ht⟩ := h8; omega
  have hM_odd : 2 ^ p - 1 ≠ 2 := by omega
  have hM_mod3 : (2 ^ p - 1) % 3 = 1 := by
    obtain ⟨m, hm⟩ := hp_odd
    have h2p : 2 ^ p % 3 = 2 := by
      rw [hm, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    omega
  have hM_ne3 : 2 ^ p - 1 ≠ 3 := by omega
  -- Quadratic reciprocity: (3 / M_p) = - (M_p / 3) = - (1 / 3) = -1
  have hleg : legendreSym (2 ^ p - 1) 3 = -1 := by
    have hrec := legendreSym.quadratic_reciprocity (p := 2 ^ p - 1) (q := 3) hM_odd (by decide) hM_ne3
    have hpow_odd : Odd ((2 ^ p - 1) / 2 * (3 / 2)) := ⟨(2 ^ p - 1) / 4, by omega⟩
    rw [hpow_odd.neg_one_pow] at hrec
    have hleg3 : legendreSym 3 ((2 ^ p - 1 : ℕ) : ℤ) = 1 := by
      rw [legendreSym.mod 3 ((2 ^ p - 1 : ℕ) : ℤ)]
      have hmodZ : ((2 ^ p - 1 : ℕ) : ℤ) % ((3 : ℕ) : ℤ) = 1 := by
        rw [← Int.natCast_emod, hM_mod3]; rfl
      rw [hmodZ]; exact legendreSym_three_one
    rw [hleg3, show ((3 : ℕ) : ℤ) = 3 from rfl] at hrec
    linarith
  have hEuler : (3 : ZMod (2 ^ p - 1)) ^ ((2 ^ p - 1) / 2) = -1 := by
    have h := legendreSym.eq_pow (2 ^ p - 1) 3
    rw [hleg] at h; simpa using h.symm
  -- By Fermat's Little Theorem, p ∣ 2^(p-1) - 1 = (2^p - 1) / 2
  have hp_dvd_half : p ∣ (2 ^ p - 1) / 2 := by
    have : Fact p.Prime := ⟨hp⟩
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
      omega
    have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
    have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
    have hdvd : p ∣ 2 ^ (p - 1) - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, hflt, sub_self]
    have hhalf_eq : (2 ^ p - 1) / 2 = 2 ^ (p - 1) - 1 := by
      have h2p : 2 ^ p = 2 * 2 ^ (p - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      omega
    rw [hhalf_eq]; exact hdvd
  -- If M_p ∣ 3^p - 1, then 3^p = 1 in ZMod M_p, forcing 3^((M_p - 1)/2) = 1, contradicting -1!
  refine (hMp.coprime_iff_not_dvd).mpr fun hdvd3 ↦ ?_
  have h3p_eq1 : (3 : ZMod (2 ^ p - 1)) ^ p = 1 := by
    have h1 : 1 ≤ 3 ^ p := Nat.one_le_pow _ _ (by decide)
    have hz : ((3 ^ p - 1 : ℕ) : ZMod (2 ^ p - 1)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd3
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hz
    exact hz
  obtain ⟨k, hk⟩ := hp_dvd_half
  rw [hk, pow_mul, h3p_eq1, one_pow] at hEuler
  have h20 : ((2 : ℕ) : ZMod (2 ^ p - 1)) = 0 := by
    have : (1 : ZMod (2 ^ p - 1)) + 1 = 0 := by linear_combination hEuler
    exact_mod_cast this
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 (2 ^ p - 1)).mp h20)
  omega

/-- Conversely, every Sophie Germain prime `p > 3` with `p % 4 = 3` and `(2p + 1).Prime`
satisfies `(2p + 1) ∣ Nat.gcd (2^p - 1) (3^p - 1)`. -/
theorem sophie_germain_dvd_gcd_two_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hp4 : p % 4 = 3) (hq : (2 * p + 1).Prime) :
    2 * p + 1 ∣ Nat.gcd (2 ^ p - 1) (3 ^ p - 1) := by
  set q := 2 * p + 1
  have : Fact q.Prime := ⟨hq⟩
  have hq_odd : q ≠ 2 := by omega
  have hq_ne3 : q ≠ 3 := by omega
  have hp_mod3 : p % 3 = 2 := by
    have hp_ne3 : p % 3 ≠ 0 := fun h0 ↦ by
      have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hq_ne3' : q % 3 ≠ 0 := fun h0 ↦ by
      have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    omega
  have hq_mod8 : q % 8 = 7 := by omega
  have hq_mod2 : q % 2 = 1 := by omega
  have hq_mod3 : q % 3 = 2 := by omega
  have hhalf : q / 2 = p := by omega
  -- (2 / q) = +1 since q ≡ 7 (mod 8) → 2^p ≡ 1 (mod q)
  have hleg2 : legendreSym q 2 = 1 := by
    rw [legendreSym.at_two hq_odd, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hq_mod8, hq_mod2]
  have h2p : (2 : ZMod q) ^ p = 1 := by
    have h := legendreSym.eq_pow q 2
    rw [hleg2, hhalf] at h; simpa using h.symm
  have hdvd2 : q ∣ 2 ^ p - 1 := by
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by decide)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, h2p, sub_self]
  -- (3 / q) = -(q / 3) = -(2 / 3) = +1 since q ≡ 23 (mod 24) → 3^p ≡ 1 (mod q)
  have hleg3 : legendreSym q 3 = 1 := by
    have hrec := legendreSym.quadratic_reciprocity (p := q) (q := 3) hq_odd (by decide) hq_ne3
    have hpow_odd : Odd (q / 2 * (3 / 2)) := ⟨q / 4, by omega⟩
    rw [hpow_odd.neg_one_pow] at hrec
    norm_num at hrec
    have hleg3q : legendreSym 3 q = -1 := by
      rw [legendreSym.mod 3 q]
      have hmodZ : (q : ℤ) % ((3 : ℕ) : ℤ) = 2 := by norm_num; omega
      rw [hmodZ]; exact legendreSym_three_two
    rw [hleg3q] at hrec; linarith
  have h3p : (3 : ZMod q) ^ p = 1 := by
    have h := legendreSym.eq_pow q 3
    rw [hleg3, hhalf] at h; simpa using h.symm
  have hdvd3 : q ∣ 3 ^ p - 1 := by
    have h1 : 1 ≤ 3 ^ p := Nat.one_le_pow _ _ (by decide)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, h3p, sub_self]
  exact Nat.dvd_gcd hdvd2 hdvd3

/-! ### 3. Infinite Multiplicative Divisibility of `2` in `ZMod (2^p - 1)` (Theorem W2-B) -/

/-- For every `k ≥ 1` and every prime `p > k`, `2` is a `k`-th power in `ZMod (2^p - 1)`
unconditionally (separating Mersenne from C1 BaseFour, C2 BaseMinusFour, and C6 Fermat!). -/
theorem mersenne_two_is_kth_power {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hkp : k < p) :
    ∃ x : ZMod (2 ^ p - 1), x ^ k = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  let u : ℕ := ((k : ZMod p)⁻¹).val
  have hku_mod : (k * u) % p = 1 := by
    have hk_ne : (k : ZMod p) ≠ 0 := by
      intro h0
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k p).mp h0)
      omega
    have h1 : ((k * u : ℕ) : ZMod p) = 1 := by
      push_cast; simp only [u, ZMod.natCast_zmod_val, mul_inv_cancel₀ hk_ne]
    have := congr_arg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_one] at this
    exact this
  have ht_ge1 : 1 ≤ k * u := by
    by_contra! h0
    have ht0 : k * u = 0 := by omega
    rw [ht0, Nat.zero_mod] at hku_mod
    exact Nat.zero_ne_one hku_mod
  have hdiv : k * u = p * (k * u / p) + 1 := by
    rw [← hku_mod]; exact (Nat.div_add_mod (k * u) p).symm
  have hku_eq : k * u = 1 + p * (k * u / p) := by omega
  set m := k * u / p
  have h2p_eq1 : (2 : ZMod (2 ^ p - 1)) ^ p = 1 := by
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by decide)
    have hz : ((2 ^ p - 1 : ℕ) : ZMod (2 ^ p - 1)) = 0 := ZMod.natCast_self _
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hz
    exact hz
  refine ⟨(2 : ZMod (2 ^ p - 1)) ^ u, ?_⟩
  rw [← pow_mul, mul_comm u k, hku_eq, pow_add, pow_one, pow_mul, h2p_eq1, one_pow, mul_one]

#print axioms pepin_odd
#print axioms pepin_pairwise_coprime
#print axioms pepin_prime_divisor_structure
#print axioms fermat_pepin_gcd
#print axioms pepin_prime_divisor_ge_six_fermat_sub_five
#print axioms mersenne_coprime_three_pow_sub_one
#print axioms sophie_germain_dvd_gcd_two_three
#print axioms mersenne_two_is_kth_power

end MersennePrimes.FermatPepinTwin
