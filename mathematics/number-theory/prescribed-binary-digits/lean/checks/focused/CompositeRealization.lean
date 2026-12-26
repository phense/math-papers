module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Three distinct residue classes and the limit on the combined lengths of the digit blocks. -/

public section
noncomputable section
namespace MersennePrimes.CompositeRealization

theorem omega3_residue_classes_valid {p B : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hB : 5 ≤ B) :
    ∃ a₁ a₂ a₃ : ℕ,
      Nat.Coprime a₁ (2 ^ B * (3 * p)) ∧
      Nat.Coprime a₂ (2 ^ B * (3 * p)) ∧
      Nat.Coprime a₃ (2 ^ B * (3 * p)) ∧
      a₁ % 32 = 7 ∧ a₂ % 32 = 23 ∧ a₃ % 32 = 31 ∧
      a₁ % 24 = 7 ∧ a₂ % 24 = 7 ∧ a₃ % 24 = 7 ∧
      a₁ ≡ 1 [MOD 2 * p] ∧ a₂ ≡ 1 [MOD 2 * p] ∧ a₃ ≡ 1 [MOD 2 * p] ∧
      a₁ * a₂ * a₃ ≡ 2 ^ B - 1 [MOD 2 ^ B] := by
  have hcop2_3p : Nat.Coprime (2 ^ B) (3 * p) := by
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    have h3p_odd : Odd (3 * p) := (by decide : Odd 3).mul hp_odd
    exact (Nat.coprime_two_left.mpr h3p_odd).pow_left B
  have hcop161 : Nat.Coprime 161 (2 ^ B) :=
    ((Nat.coprime_two_right.mpr (by decide : Odd 161)).pow_right B)
  have h2B_pos : 0 < 2 ^ B := by positivity
  have : NeZero (2 ^ B) := ⟨h2B_pos.ne'⟩
  let u161 : (ZMod (2 ^ B))ˣ := ZMod.unitOfCoprime 161 hcop161
  let b3 : ℕ := (-((u161⁻¹ : (ZMod (2 ^ B))ˣ) : ZMod (2 ^ B))).val
  have hb3_mul : 7 * 23 * b3 ≡ 2 ^ B - 1 [MOD 2 ^ B] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have h1 : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by norm_num)
    rw [Nat.cast_sub h1, ZMod.natCast_self, zero_sub, Nat.cast_one]
    have h161 : ((7 * 23 : ℕ) : ZMod (2 ^ B)) = (u161 : ZMod (2 ^ B)) := by
      simp [u161, ZMod.coe_unitOfCoprime]
    rw [Nat.cast_mul, h161]
    have hb3_cast : (b3 : ZMod (2 ^ B)) = -((u161⁻¹ : (ZMod (2 ^ B))ˣ) : ZMod (2 ^ B)) := by
      simp [b3]
    rw [hb3_cast, mul_neg, Units.mul_inv]
  have hb3_mod32 : b3 % 32 = 31 := by
    have h32_dvd : 32 ∣ 2 ^ B := by simpa using Nat.pow_dvd_pow 2 hB
    have hmod32 : 7 * 23 * b3 ≡ 2 ^ B - 1 [MOD 32] := hb3_mul.of_dvd h32_dvd
    have h161_32 : 7 * 23 ≡ 1 [MOD 32] := by decide
    have h2B_32 : 2 ^ B - 1 ≡ 31 [MOD 32] := by
      obtain ⟨t, ht⟩ := h32_dvd
      have ht1 : 1 ≤ t := by
        have : 32 ≤ 2 ^ B := by calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
        omega
      rw [ht]; change (32 * t - 1) % 32 = 31 % 32; omega
    have hstep : b3 ≡ 31 [MOD 32] := by
      calc b3 = 1 * b3 := (one_mul b3).symm
        _ ≡ (7 * 23) * b3 [MOD 32] := h161_32.symm.mul_right b3
        _ ≡ 2 ^ B - 1 [MOD 32] := hmod32
        _ ≡ 31 [MOD 32] := h2B_32
    simpa [Nat.ModEq] using hstep
  obtain ⟨a₁, ha1_2, ha1_3p⟩ := Nat.chineseRemainder hcop2_3p 7 1
  obtain ⟨a₂, ha2_2, ha2_3p⟩ := Nat.chineseRemainder hcop2_3p 23 1
  obtain ⟨a₃, ha3_2, ha3_3p⟩ := Nat.chineseRemainder hcop2_3p b3 1
  have h32_dvd : 32 ∣ 2 ^ B := by simpa using Nat.pow_dvd_pow 2 hB
  have ha1_32 : a₁ % 32 = 7 := by
    have := ha1_2.of_dvd h32_dvd; simpa [Nat.ModEq] using this
  have ha2_32 : a₂ % 32 = 23 := by
    have := ha2_2.of_dvd h32_dvd; simpa [Nat.ModEq] using this
  have ha3_32 : a₃ % 32 = 31 := by
    have := (ha3_2.of_dvd h32_dvd); change a₃ % 32 = b3 % 32 at this; omega
  have hmod24 : ∀ a : ℕ, a % 32 % 8 = 7 → a ≡ 1 [MOD 3 * p] → a % 24 = 7 := by
    intro a h8 h3p
    have hmod8 : a % 8 = 7 := by omega
    have hmod3 : a % 3 = 1 := by
      have := h3p.of_dvd (dvd_mul_right 3 p); simpa [Nat.ModEq] using this
    omega
  have hmod2p : ∀ a : ℕ, a % 32 % 2 = 1 → a ≡ 1 [MOD 3 * p] → a ≡ 1 [MOD 2 * p] := by
    intro a hodd h3p
    have hcop2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    refine (Nat.modEq_and_modEq_iff_modEq_mul hcop2p).mp ⟨?_, h3p.of_dvd (dvd_mul_left p 3)⟩
    change a % 2 = 1 % 2; omega
  have hcop_gen : ∀ a : ℕ, a % 32 % 2 = 1 → a ≡ 1 [MOD 3 * p] → Nat.Coprime a (2 ^ B * (3 * p)) := by
    intro a hodd h3p
    refine Nat.Coprime.mul_right ?_ ?_
    · exact (Nat.coprime_two_right.mpr ⟨a / 2, by omega⟩).pow_right B
    · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
      have hrem : a % (3 * p) = 1 := by
        have hgt : 1 < 3 * p := by omega
        have := h3p; change a % (3 * p) = 1 % (3 * p) at this
        rwa [Nat.mod_eq_of_lt hgt] at this
      rw [hrem]; simp
  refine ⟨a₁, a₂, a₃,
    hcop_gen a₁ (by omega) ha1_3p,
    hcop_gen a₂ (by omega) ha2_3p,
    hcop_gen a₃ (by omega) ha3_3p,
    ha1_32, ha2_32, ha3_32,
    hmod24 a₁ (by omega) ha1_3p,
    hmod24 a₂ (by omega) ha2_3p,
    hmod24 a₃ (by omega) ha3_3p,
    hmod2p a₁ (by omega) ha1_3p,
    hmod2p a₂ (by omega) ha2_3p,
    hmod2p a₃ (by omega) ha3_3p, ?_⟩
  calc a₁ * a₂ * a₃ ≡ 7 * 23 * b3 [MOD 2 ^ B] := (ha1_2.mul ha2_2).mul ha3_2
    _ ≡ 2 ^ B - 1 [MOD 2 ^ B] := hb3_mul

/-! ### Divisibility at every prime power determines the number -/

theorem exact_mersenne_order_top_bit_forces_eq {p N : ℕ} (hp : 1 ≤ p)
    (hord : ∀ q e : ℕ, q.Prime → q ^ e ∣ N → 2 ^ p ≡ 1 [MOD q ^ e])
    (hlo : 2 ^ (p - 1) < N) (hhi : N ≤ 2 ^ p - 1) :
    N = 2 ^ p - 1 := by
  have hN_pos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hlo
  have hM_pos : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := by calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
    omega
  have hN_dvd : N ∣ 2 ^ p - 1 := by
    rw [← Nat.factorization_le_iff_dvd hN_pos.ne' hM_pos.ne']
    intro q
    by_cases hq : q.Prime
    · have ha_mod : 2 ^ p ≡ 1 [MOD q ^ (N.factorization q)] :=
        hord q (N.factorization q) hq (Nat.ordProj_dvd N q)
      have ha_dvd_M : q ^ (N.factorization q) ∣ 2 ^ p - 1 := by
        have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by norm_num)
        have hsub_int := Nat.modEq_iff_dvd.mp ha_mod.symm
        have hcast : ((2 ^ p - 1 : ℕ) : ℤ) = (2 ^ p : ℕ) - (1 : ℕ) := by
          rw [Nat.cast_sub h1]
        rw [← hcast] at hsub_int
        exact Int.ofNat_dvd.mp hsub_int
      exact (hq.pow_dvd_iff_le_factorization hM_pos.ne').mp ha_dvd_M
    · rw [Nat.factorization_eq_zero_of_not_prime N hq]; exact Nat.zero_le _
  obtain ⟨k, hk⟩ := hN_dvd
  have h2p_eq : 2 ^ p = 2 * 2 ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
  rcases k with _ | _ | k'
  · simp at hk; omega
  · simp at hk; exact hk.symm
  · have h2N : 2 ^ p < 2 * N := by omega
    have hle : 2 * N ≤ N * (k' + 1 + 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left N (by omega)
    omega

theorem composite_bit_budget_le {p B T N : ℕ} (hp : 1 ≤ p) (hT : T ≤ p)
    (hlo : 2 ^ p - 2 ^ (p - T) < N) (hhi : N < 2 ^ p - 1)
    (hbot : N ≡ 2 ^ B - 1 [MOD 2 ^ B]) :
    B + T ≤ p - 1 ∧
      (2 ^ (p - 1) < N → ∃ q e : ℕ, q.Prime ∧ q ^ e ∣ N ∧ ¬ (2 ^ p ≡ 1 [MOD q ^ e])) := by
  have hdvd : 2 ^ B ∣ (2 ^ p - 1) - N := by
    have hdiff_mod : 2 ^ p - 1 ≡ N [MOD 2 ^ B] := by
      have h1 : 2 ^ p - 1 ≡ 2 ^ B - 1 [MOD 2 ^ B] := by
        by_cases hBp : B ≤ p
        · obtain ⟨t, ht⟩ := Nat.pow_dvd_pow 2 hBp
          have h2B1 : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by norm_num)
          have h2p1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by norm_num)
          rw [Nat.modEq_iff_dvd]
          have hdiff : ((2 ^ B - 1 : ℕ) : ℤ) - ((2 ^ p - 1 : ℕ) : ℤ) =
              ((2 ^ B : ℕ) : ℤ) * (1 - (t : ℤ)) := by
            rw [Nat.cast_sub h2B1, Nat.cast_sub h2p1, ht, Nat.cast_mul]; ring
          rw [hdiff]; exact dvd_mul_right _ _
        · exfalso
          have hlt : 2 ^ p < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) (by omega)
          have hN_lt : N < 2 ^ B := by omega
          have h2B_lt : 2 ^ B - 1 < 2 ^ B := by
            have : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by norm_num); omega
          change N % 2 ^ B = (2 ^ B - 1) % 2 ^ B at hbot
          rw [Nat.mod_eq_of_lt hN_lt, Nat.mod_eq_of_lt h2B_lt] at hbot
          omega
      exact h1.trans hbot.symm
    have hsub := Nat.modEq_iff_dvd.mp hdiff_mod.symm
    have hcast : (((2 ^ p - 1) - N : ℕ) : ℤ) = ((2 ^ p - 1 : ℕ) : ℤ) - (N : ℤ) := by
      rw [Nat.cast_sub hhi.le]
    rw [← hcast] at hsub
    exact Int.ofNat_dvd.mp hsub
  have hpos : 0 < (2 ^ p - 1) - N := by omega
  have hle : 2 ^ B ≤ (2 ^ p - 1) - N := Nat.le_of_dvd hpos hdvd
  have hlt : 2 ^ B < 2 ^ (p - T) := by omega
  have hB_lt : B < p - T := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
  refine ⟨by omega, fun hN_half ↦ ?_⟩
  by_contra hall
  push Not at hall
  have heq := exact_mersenne_order_top_bit_forces_eq hp hall hN_half hhi.le
  omega

end MersennePrimes.CompositeRealization

/- An example with five specified binary digits at each end. -/
set_option maxHeartbeats 2000000 in
theorem MersennePrimes.example41 :
    Nat.Prime 41 ∧ Nat.Prime 1476001 ∧ Nat.Prime 1467391 ∧
    1476001 % (3 * 41) = 1 ∧ 1467391 % (3 * 41) = 1 ∧
    1476001 % 32 = 1 ∧ 1467391 % 32 = 31 ∧
    1476001 % 24 = 1 ∧ 1467391 % 24 = 7 ∧
    1476001 * 1467391 = (2165870583391 : ℕ) ∧
    2165870583391 % (2 ^ 5) = 2 ^ 5 - 1 ∧
    2 ^ 41 - 2 ^ 36 < (2165870583391 : ℕ) ∧
    (2165870583391 : ℕ) < 2 ^ 41 - 1 := by
  norm_num
