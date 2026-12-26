module

public import checks.focused.ShortIntervalLinnik
public import checks.focused.CompositeRealization
import Mathlib.Tactic

/-! Balanced squarefree products with prescribed leading and trailing blocks.
Each construction gives one family of pairwise coprime integers. -/

public section
noncomputable section
namespace MersennePrimes.LinearBitRealization

open Filter Finset Real Topology
open MersennePrimes.ShortIntervalLinnik MersennePrimes.CompositeRealization

/-! ### Prime supply for Lemma 3 -/

private lemma log_sq_le_sixteen_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 16 * x ^ (1 / 2 : ℝ) := by
  have hxpos : 0 < x := by linarith
  have h1 : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (1 / 4 : ℝ))
    rw [Real.log_rpow hxpos] at h
    linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hsq := pow_le_pow_left₀ hlog_nn h1 2
  have heq : (4 * x ^ (1 / 4 : ℝ)) ^ 2 = 16 * x ^ (1 / 2 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hxpos.le]
    norm_num
  linarith

private lemma mul_log_sq_le_self {M x : ℝ} (hM : 0 < M) (hx : max 1 ((16 * M) ^ 2) ≤ x) :
    M * (Real.log x) ^ 2 ≤ x := by
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := by linarith
  have hsq : (16 * M) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have h16M : 16 * M ≤ x ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast (16 * M) 2, ← Real.rpow_mul (by positivity)] at h
    norm_num at h
    exact h
  calc M * (Real.log x) ^ 2
      ≤ M * (16 * x ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left (log_sq_le_sixteen_sqrt hx1) hM.le
    _ = (16 * M) * x ^ (1 / 2 : ℝ) := by ring
    _ ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right h16M (by positivity)
    _ = x := by rw [← Real.rpow_add hxpos]; norm_num

/-- **Lemma 3.** Suppose that eventually `2 ≤ k p ≤ C_k * log p`. For some `α₀ > 0`
and every sufficiently large prime `p`, put `B = T = ⌊α₀ * p / k p⌋₊`, `Q = 3 * p * 2^B`,
`X = 2^(p / k p)` and `Δ = k p * 2^T`. Each reduced class modulo `Q` contains at least
`p^2` primes in `(X - X / Δ, X]`. -/
theorem linear_bit_prime_supply (k : ℕ → ℕ) (C_k : ℝ) (hCk : 0 < C_k) (N₀ : ℕ)
    (hk_lo : ∀ p : ℕ, N₀ ≤ p → 2 ≤ k p)
    (hk_hi : ∀ p : ℕ, N₀ ≤ p → (k p : ℝ) ≤ C_k * Real.log (p : ℝ)) :
    ∃ (α₀ : ℝ) (P₀ : ℕ), 0 < α₀ ∧ α₀ ≤ 1 / 40 ∧ 5 ≤ P₀ ∧
      ∀ p : ℕ, P₀ ≤ p → p.Prime →
        let B : ℕ := ⌊α₀ * (p : ℝ) / (k p : ℝ)⌋₊
        let T : ℕ := ⌊α₀ * (p : ℝ) / (k p : ℝ)⌋₊
        let Q : ℕ := 2 ^ B * (3 * p)
        let X : ℝ := (2 : ℝ) ^ ((p : ℝ) / (k p : ℝ))
        let Δ : ℝ := (k p : ℝ) * (2 : ℝ) ^ T
        5 ≤ B ∧ 1 ≤ T ∧ T ≤ p ∧ 8 * k p < 2 ^ B ∧
        ∀ a : ℕ, Nat.Coprime a Q →
          p ^ 2 ≤ ((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
            X - X / Δ < (q : ℝ) ∧ (q : ℝ) ≤ X ∧ q.Prime ∧ q ≡ a [MOD Q]).card := by
  obtain ⟨L, Q₀, hL10, hQ₀4, hLinnik⟩ := effective_shortInterval_linnik
  set α₀ : ℝ := 1 / (4 * L)
  have hα₀_pos : 0 < α₀ := by dsimp only [α₀]; positivity
  have hα₀_le : α₀ ≤ 1 / 40 := by
    dsimp only [α₀]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set M_const : ℝ := max (16 * C_k / α₀)
    (max (16 * C_k ^ 2 / α₀)
      (2 * L * C_k * (|Real.log (3 * C_k)| + 2) / Real.log 2 + 1))
  have hM_pos : 0 < M_const := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set P₀ : ℕ := max (max N₀ (max Q₀ 10)) (⌈(16 * M_const) ^ 2⌉₊ + 1)
  have hP₀_ge5 : 5 ≤ P₀ := by
    have : 10 ≤ P₀ := le_trans (le_trans (le_max_right Q₀ 10) (le_max_right N₀ _)) (le_max_left _ _)
    omega
  refine ⟨α₀, P₀, hα₀_pos, hα₀_le, hP₀_ge5, fun p hpP hp ↦ ?_⟩
  have hpN₀ : N₀ ≤ p := le_trans (le_max_left N₀ _) (le_trans (le_max_left _ _) hpP)
  have hpQ₀ : Q₀ ≤ p := le_trans (le_trans (le_max_left Q₀ 10) (le_max_right N₀ _))
    (le_trans (le_max_left _ _) hpP)
  have hp10 : 10 ≤ p := le_trans (le_trans (le_max_right Q₀ 10) (le_max_right N₀ _))
    (le_trans (le_max_left _ _) hpP)
  have hpR : (10 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp10
  have hppos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp_ge1 : 1 ≤ Real.log (p : ℝ) := by
    have he : Real.exp 1 ≤ (p : ℝ) := le_trans (by linarith [Real.exp_one_lt_d9]) hpR
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hlogp_pos : 0 < Real.log (p : ℝ) := by linarith
  have hM_logsq : M_const * (Real.log (p : ℝ)) ^ 2 ≤ (p : ℝ) := by
    refine mul_log_sq_le_self hM_pos (max_le (by linarith) ?_)
    have hceil : ⌈(16 * M_const) ^ 2⌉₊ ≤ p := by
      have := le_trans (le_max_right (max N₀ (max Q₀ 10)) _) hpP
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hk2 : 2 ≤ k p := hk_lo p hpN₀
  have hk_pos : (0 : ℝ) < (k p : ℝ) := by exact_mod_cast (show 0 < k p by omega)
  have hk_le : (k p : ℝ) ≤ C_k * Real.log (p : ℝ) := hk_hi p hpN₀
  set B : ℕ := ⌊α₀ * (p : ℝ) / (k p : ℝ)⌋₊
  set Q : ℕ := 2 ^ B * (3 * p)
  set X : ℝ := (2 : ℝ) ^ ((p : ℝ) / (k p : ℝ))
  set Δ : ℝ := (k p : ℝ) * (2 : ℝ) ^ B
  have hB_ge_ratio : α₀ * (p : ℝ) / (C_k * Real.log (p : ℝ)) ≤ α₀ * (p : ℝ) / (k p : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hk_pos hk_le
  have h16_le : (16 : ℝ) ≤ α₀ * (p : ℝ) / (C_k * Real.log (p : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 16 * C_k / α₀ ≤ M_const := le_max_left _ _
    have h2 : (16 * C_k / α₀) * (Real.log (p : ℝ)) ^ 2 ≤ (p : ℝ) :=
      (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hM_logsq
    have h3 : Real.log (p : ℝ) ≤ (Real.log (p : ℝ)) ^ 2 := by nlinarith
    have h4 : (16 * C_k / α₀) * Real.log (p : ℝ) ≤ (p : ℝ) :=
      (mul_le_mul_of_nonneg_left h3 (by positivity)).trans h2
    have h5 := mul_le_mul_of_nonneg_left h4 hα₀_pos.le
    rw [show α₀ * ((16 * C_k / α₀) * Real.log (p : ℝ)) = 16 * (C_k * Real.log (p : ℝ)) by
      field_simp [hα₀_pos.ne']] at h5
    exact h5
  have hB5 : 5 ≤ B := Nat.le_floor (by norm_num; linarith)
  have hB1 : 1 ≤ B := by omega
  have hB_le_p : B ≤ p := by
    have h1 : (B : ℝ) ≤ α₀ * (p : ℝ) / (k p : ℝ) := Nat.floor_le (by positivity)
    have h2 : α₀ * (p : ℝ) / (k p : ℝ) ≤ (p : ℝ) := by
      rw [div_le_iff₀ hk_pos]
      have hk2R : (2 : ℝ) ≤ (k p : ℝ) := by exact_mod_cast hk2
      nlinarith
    exact_mod_cast h1.trans h2
  have h8k_lt : 8 * k p < 2 ^ B := by
    have hB_gt : 8 * (k p : ℝ) < (B : ℝ) := by
      have h1 : 16 * C_k ^ 2 / α₀ ≤ M_const :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have h2 : (16 * C_k ^ 2 / α₀) * (Real.log (p : ℝ)) ^ 2 ≤ (p : ℝ) :=
        (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hM_logsq
      have h3 : 16 * (C_k * Real.log (p : ℝ)) ≤ α₀ * (p : ℝ) / (C_k * Real.log (p : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have h4 := mul_le_mul_of_nonneg_left h2 hα₀_pos.le
        rw [show α₀ * (16 * C_k ^ 2 / α₀ * Real.log (p : ℝ) ^ 2) =
          16 * (C_k * Real.log (p : ℝ)) * (C_k * Real.log (p : ℝ)) by
          field_simp [hα₀_pos.ne']] at h4
        exact h4
      have hfl : α₀ * (p : ℝ) / (k p : ℝ) - 1 < (B : ℝ) := Nat.sub_one_lt_floor _
      have hB_ge : 16 * (k p : ℝ) ≤ α₀ * (p : ℝ) / (k p : ℝ) := by
        calc 16 * (k p : ℝ) ≤ 16 * (C_k * Real.log (p : ℝ)) := by linarith
          _ ≤ α₀ * (p : ℝ) / (C_k * Real.log (p : ℝ)) := h3
          _ ≤ α₀ * (p : ℝ) / (k p : ℝ) := hB_ge_ratio
      have hk2R : (2 : ℝ) ≤ (k p : ℝ) := by exact_mod_cast hk2
      linarith
    have hlt_nat : 8 * k p < B := by exact_mod_cast hB_gt
    exact hlt_nat.trans Nat.lt_two_pow_self
  refine ⟨hB5, hB1, hB_le_p, h8k_lt, fun a hcop ↦ ?_⟩
  have hQ_ge : Q₀ ≤ Q := by
    have h1 : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
    dsimp only [Q]; nlinarith
  have hΔ_ge2 : (2 : ℝ) ≤ Δ := by
    dsimp only [Δ]
    have h2B : (1 : ℝ) ≤ (2 : ℝ) ^ B := by exact_mod_cast (Nat.one_le_pow B 2 (by decide))
    have hk2R : (2 : ℝ) ≤ (k p : ℝ) := by exact_mod_cast hk2
    nlinarith
  -- Key bound: (3 * p * k(p)) ^ L ≤ 2 ^ ((p / k(p)) / 2)
  have h3pk_pow : ((3 : ℝ) * (p : ℝ) * (k p : ℝ)) ^ L ≤ (2 : ℝ) ^ (((p : ℝ) / (k p : ℝ)) / 2) := by
    have h3pk_pos : 0 < (3 : ℝ) * (p : ℝ) * (k p : ℝ) := by positivity
    rw [Real.rpow_def_of_pos h3pk_pos, Real.rpow_def_of_pos two_pos]
    apply Real.exp_le_exp.mpr
    have hlog_p_le : Real.log (p : ℝ) ≤ (p : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hppos]
    have h3pk_le : (3 : ℝ) * (p : ℝ) * (k p : ℝ) ≤ (3 * C_k) * (p : ℝ) ^ 2 := by
      calc (3 : ℝ) * (p : ℝ) * (k p : ℝ) ≤ (3 : ℝ) * (p : ℝ) * (C_k * Real.log (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hk_le (by positivity)
        _ ≤ (3 : ℝ) * (p : ℝ) * (C_k * (p : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_p_le hCk.le) (by positivity)
        _ = (3 * C_k) * (p : ℝ) ^ 2 := by ring
    have hlog_3pk : Real.log ((3 : ℝ) * (p : ℝ) * (k p : ℝ)) ≤
        (|Real.log (3 * C_k)| + 2) * Real.log (p : ℝ) := by
      have h1 := Real.log_le_log h3pk_pos h3pk_le
      have hrhs : Real.log ((3 * C_k) * (p : ℝ) ^ 2) =
          Real.log (3 * C_k) + 2 * Real.log (p : ℝ) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
      have habs : Real.log (3 * C_k) ≤ |Real.log (3 * C_k)| := le_abs_self _
      nlinarith [abs_nonneg (Real.log (3 * C_k))]
    have hM3 : 2 * L * C_k * (|Real.log (3 * C_k)| + 2) / Real.log 2 ≤ M_const := by
      have h1 : 2 * L * C_k * (|Real.log (3 * C_k)| + 2) / Real.log 2 + 1 ≤ M_const :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have hkey : (2 * L * C_k * (|Real.log (3 * C_k)| + 2) / Real.log 2) * (Real.log (p : ℝ)) ^ 2 ≤
        (p : ℝ) := (mul_le_mul_of_nonneg_right hM3 (by positivity)).trans hM_logsq
    have hstep1 : L * ((|Real.log (3 * C_k)| + 2) * Real.log (p : ℝ)) ≤
        Real.log 2 * (((p : ℝ) / (C_k * Real.log (p : ℝ))) / 2) := by
      have hdiv := (div_le_iff₀ hlog2_pos).mp (show (2 * L * C_k * (|Real.log (3 * C_k)| + 2) *
          (Real.log (p : ℝ)) ^ 2) / Real.log 2 ≤ (p : ℝ) by
        calc _ = (2 * L * C_k * (|Real.log (3 * C_k)| + 2) / Real.log 2) *
              (Real.log (p : ℝ)) ^ 2 := by ring
          _ ≤ (p : ℝ) := hkey)
      rw [mul_div_assoc', mul_div_assoc', le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
      linarith
    have hstep2 : Real.log 2 * (((p : ℝ) / (C_k * Real.log (p : ℝ))) / 2) ≤
        Real.log 2 * (((p : ℝ) / (k p : ℝ)) / 2) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hppos.le hk_pos hk_le) (by norm_num))
        hlog2_pos.le
    calc Real.log ((3 : ℝ) * (p : ℝ) * (k p : ℝ)) * L
        = L * Real.log ((3 : ℝ) * (p : ℝ) * (k p : ℝ)) := mul_comm _ _
      _ ≤ L * ((|Real.log (3 * C_k)| + 2) * Real.log (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_3pk (by linarith)
      _ ≤ Real.log 2 * (((p : ℝ) / (k p : ℝ)) / 2) := hstep1.trans hstep2
  -- Show ((Q : ℝ) * Δ) ^ L ≤ X
  have hQΔ_pow : ((Q : ℝ) * Δ) ^ L ≤ X := by
    have hQΔ_eq : (Q : ℝ) * Δ = ((3 : ℝ) * (p : ℝ) * (k p : ℝ)) * (2 : ℝ) ^ (2 * B) := by
      dsimp only [Q, Δ]; push_cast; rw [pow_mul', sq]; ring
    rw [hQΔ_eq, Real.mul_rpow (by positivity) (by positivity)]
    have h2BL : ((2 : ℝ) ^ (2 * B)) ^ L ≤ (2 : ℝ) ^ (((p : ℝ) / (k p : ℝ)) / 2) := by
      rw [← Real.rpow_natCast (2 : ℝ) (2 * B), ← Real.rpow_mul two_pos.le]
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      have hB_le : (B : ℝ) ≤ α₀ * (p : ℝ) / (k p : ℝ) := Nat.floor_le (by positivity)
      have h1 : ((2 * B : ℕ) : ℝ) * L = 2 * L * (B : ℝ) := by push_cast; ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hB_le (by positivity : 0 ≤ 2 * L)
      have h3 : 2 * L * (α₀ * (p : ℝ) / (k p : ℝ)) = ((p : ℝ) / (k p : ℝ)) / 2 := by
        dsimp only [α₀]; field_simp [show L ≠ 0 by linarith, hk_pos.ne']; ring
      linarith
    calc ((3 : ℝ) * (p : ℝ) * (k p : ℝ)) ^ L * ((2 : ℝ) ^ (2 * B)) ^ L
        ≤ (2 : ℝ) ^ (((p : ℝ) / (k p : ℝ)) / 2) * (2 : ℝ) ^ (((p : ℝ) / (k p : ℝ)) / 2) :=
          mul_le_mul h3pk_pow h2BL (by positivity) (by positivity)
      _ = X := by dsimp only [X]; rw [← Real.rpow_add two_pos]; congr 1; ring
  have hLinnik_bd := hLinnik hQ_ge hcop hΔ_ge2 hQΔ_pow
  -- And p^2 ≤ (3 * p * k(p))^L ≤ 2^((p / k(p)) / 2) = X^(1/2)
  have hp2_le_Xhalf : ((p ^ 2 : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
    have hXhalf : X ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (((p : ℝ) / (k p : ℝ)) / 2) := by
      dsimp only [X]; rw [← Real.rpow_mul two_pos.le]; congr 1; ring
    rw [hXhalf, Nat.cast_pow]
    have h1 : (p : ℝ) ^ 2 ≤ ((3 : ℝ) * (p : ℝ) * (k p : ℝ)) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hk2R : (2 : ℝ) ≤ (k p : ℝ) := by exact_mod_cast hk2
      exact pow_le_pow_left₀ hppos.le (by nlinarith) 2
    have h2 : ((3 : ℝ) * (p : ℝ) * (k p : ℝ)) ^ (2 : ℝ) ≤
        ((3 : ℝ) * (p : ℝ) * (k p : ℝ)) ^ L := by
      have hk2R : (2 : ℝ) ≤ (k p : ℝ) := by exact_mod_cast hk2
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
    exact (h1.trans h2).trans h3pk_pow
  have hcast : ((p ^ 2 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
        X - X / Δ < (q : ℝ) ∧ (q : ℝ) ≤ X ∧ q.Prime ∧ q ≡ a [MOD Q]).card : ℝ) :=
    hp2_le_Xhalf.trans hLinnik_bd
  exact Nat.cast_le.mp hcast

/-! ### Two distinct prime factors -/

private lemma omega2_residue_classes_valid {p B : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hB : 5 ≤ B) :
    let Q : ℕ := 2 ^ B * (3 * p)
    ∃ a₁ a₂ : ℕ,
      Nat.Coprime a₁ Q ∧ Nat.Coprime a₂ Q ∧
      a₁ % 24 = 1 ∧ a₂ % 24 = 7 ∧
      a₁ % (2 * p) = 1 ∧ a₂ % (2 * p) = 1 ∧
      (a₁ * a₂) % 2 ^ B = 2 ^ B - 1 ∧
      a₁ % 8 ≠ a₂ % 8 := by
  intro Q
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have h3p_odd : Odd (3 * p) := (by decide : Odd 3).mul hp_odd
  have hcop : Nat.Coprime (2 ^ B) (3 * p) := (Nat.coprime_two_left.mpr h3p_odd).pow_left B
  let a₁ : ℕ := 1
  let a₂ : ℕ := (Nat.chineseRemainder hcop (2 ^ B - 1) 1).val
  have ha₂_2B : a₂ ≡ 2 ^ B - 1 [MOD 2 ^ B] := (Nat.chineseRemainder hcop (2 ^ B - 1) 1).property.1
  have ha₂_3p : a₂ ≡ 1 [MOD 3 * p] := (Nat.chineseRemainder hcop (2 ^ B - 1) 1).property.2
  have h2B_ge32 : 32 ≤ 2 ^ B := le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) hB)
  have h8_dvd : 8 ∣ 2 ^ B := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
  have ha₂_8 : a₂ % 8 = 7 := by
    have h1 : a₂ % 8 = (2 ^ B - 1) % 8 := Nat.ModEq.of_dvd h8_dvd ha₂_2B
    obtain ⟨t, ht⟩ := h8_dvd; omega
  have ha₂_3 : a₂ % 3 = 1 := Nat.ModEq.of_dvd (dvd_mul_right 3 p) ha₂_3p
  have ha₂_24 : a₂ % 24 = 7 := by omega
  have ha₂_2 : a₂ % 2 = 1 := by omega
  have ha₂_p : a₂ % p = 1 := by
    have h1 := Nat.ModEq.of_dvd (dvd_mul_left p 3) ha₂_3p
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using h1
  have ha₂_2p : a₂ % (2 * p) = 1 := by
    have h1 : 2 ∣ a₂ - 1 := by omega
    have hp1 : p ∣ a₂ - 1 := by
      have : a₂ ≡ 1 [MOD p] := by rw [Nat.ModEq, ha₂_p, Nat.mod_eq_of_lt hp.one_lt]
      exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ a₂)).mp this.symm
    have hcop2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    have h2pdvd : 2 * p ∣ a₂ - 1 := hcop2p.mul_dvd_of_dvd_of_dvd h1 hp1
    have hmod : a₂ ≡ 1 [MOD 2 * p] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ a₂)).mpr h2pdvd).symm
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < 2 * p)] using hmod
  have ha₂_copQ : Nat.Coprime a₂ Q := by
    refine Nat.Coprime.mul_right ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ha₂_2)).pow_right B) ?_
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide)]; omega
    · rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro h; have := Nat.mod_eq_zero_of_dvd h; omega
  refine ⟨a₁, a₂, Nat.coprime_one_left Q, ha₂_copQ, by decide, ha₂_24,
    Nat.mod_eq_of_lt (by omega), ha₂_2p, ?_, by omega⟩
  simpa [a₁, Nat.ModEq, Nat.mod_eq_of_lt (by omega : 2 ^ B - 1 < 2 ^ B)] using ha₂_2B

/-- **Theorem 1, two factors.** For every sufficiently large prime `p` the two
distinct primes are both one modulo `2p` and have residues 1 and 7 modulo 24.
Their product lies strictly below `2^p - 1` and agrees with it in the first and last
`⌊α₂ * p⌋₊` binary digits. Products at distinct eligible indices are coprime. -/
theorem linear_bit_omega2_realization :
    ∃ (α₂ : ℝ) (P₀ : ℕ) (q₁ q₂ : ℕ → ℕ), 0 < α₂ ∧ 5 ≤ P₀ ∧
      (∀ p : ℕ, P₀ ≤ p → p.Prime →
        let B : ℕ := ⌊α₂ * (p : ℝ)⌋₊
        let T : ℕ := ⌊α₂ * (p : ℝ)⌋₊
        5 ≤ B ∧ 1 ≤ T ∧
        (q₁ p).Prime ∧ (q₂ p).Prime ∧ q₁ p ≠ q₂ p ∧
        q₁ p % 24 = 1 ∧ q₂ p % 24 = 7 ∧
        q₁ p % (2 * p) = 1 ∧ q₂ p % (2 * p) = 1 ∧
        (q₁ p * q₂ p) % (2 ^ B) = 2 ^ B - 1 ∧
        ((2 ^ p : ℕ) : ℝ) - (2 : ℝ) ^ (p - T) < ((q₁ p * q₂ p : ℕ) : ℝ) ∧
        q₁ p * q₂ p < 2 ^ p - 1) ∧
      (∀ p₁ p₂ : ℕ, P₀ ≤ p₁ → P₀ ≤ p₂ → p₁.Prime → p₂.Prime → p₁ ≠ p₂ →
        Nat.Coprime (q₁ p₁ * q₂ p₁) (q₁ p₂ * q₂ p₂)) := by
  obtain ⟨α₀, P₀, hα₀, _, hP₀, hsup_all⟩ := linear_bit_prime_supply (fun _ ↦ 2) 2 (by norm_num) 3
    (fun _ _ ↦ le_rfl)
    (fun p hp3 ↦ by
      have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hlog : (1 : ℝ) ≤ Real.log (p : ℝ) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
          (le_trans (by linarith [Real.exp_one_lt_d9]) hp3R)
      norm_num; linarith)
  set α₂ : ℝ := α₀ / 2
  have hα₂ : 0 < α₂ := by dsimp only [α₂]; positivity
  have hα_eq : ∀ p : ℕ, α₀ * (p : ℝ) / 2 = α₂ * (p : ℝ) := fun p ↦ by
    dsimp only [α₂]; ring
  have hex_pair : ∀ p : ℕ, ∃ a b : ℕ,
      P₀ ≤ p → p.Prime →
        let B : ℕ := ⌊α₂ * (p : ℝ)⌋₊
        let X : ℝ := (2 : ℝ) ^ ((p : ℝ) / 2)
        let Δ : ℝ := 2 * (2 : ℝ) ^ B
        5 ≤ B ∧ 1 ≤ B ∧
        a.Prime ∧ b.Prime ∧ a ≠ b ∧
        X - X / Δ < (a : ℝ) ∧ (a : ℝ) ≤ X ∧
        X - X / Δ < (b : ℝ) ∧ (b : ℝ) ≤ X ∧
        a % 24 = 1 ∧ b % 24 = 7 ∧
        a % (2 * p) = 1 ∧ b % (2 * p) = 1 ∧
        (a * b) % (2 ^ B) = 2 ^ B - 1 ∧
        ((2 ^ p : ℕ) : ℝ) - (2 : ℝ) ^ (p - B) < ((a * b : ℕ) : ℝ) ∧
        a * b < 2 ^ p - 1 := by
    intro p
    by_cases hcond : P₀ ≤ p ∧ p.Prime
    · obtain ⟨hpP, hp⟩ := hcond
      have hp5 : 5 ≤ p := le_trans hP₀ hpP
      have hspec := hsup_all p hpP hp
      simp only [Nat.cast_ofNat, hα_eq p] at hspec
      obtain ⟨hB5, hB1, hB_le_p, _, hsup⟩ := hspec
      set B : ℕ := ⌊α₂ * (p : ℝ)⌋₊
      set Q : ℕ := 2 ^ B * (3 * p)
      set X : ℝ := (2 : ℝ) ^ ((p : ℝ) / 2)
      set Δ : ℝ := 2 * (2 : ℝ) ^ B
      obtain ⟨a₁, a₂, hcop1, hcop2, h1_24, h2_24, h1_2p, h2_2p, hprod_2B, hne8⟩ :=
        omega2_residue_classes_valid hp hp5 hB5
      have hex1 : ∃ q₁ : ℕ, X - X / Δ < (q₁ : ℝ) ∧ (q₁ : ℝ) ≤ X ∧ q₁.Prime ∧ q₁ ≡ a₁ [MOD Q] := by
        have hcard := hsup a₁ hcop1
        have hpos : 0 < ((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
            X - X / Δ < (q : ℝ) ∧ (q : ℝ) ≤ X ∧ q.Prime ∧ q ≡ a₁ [MOD Q]).card := by
          have : 1 ≤ p ^ 2 := by nlinarith
          omega
        obtain ⟨q₁, hq₁⟩ := Finset.card_pos.mp hpos
        exact ⟨q₁, (mem_filter.mp hq₁).2⟩
      have hex2 : ∃ q₂ : ℕ, X - X / Δ < (q₂ : ℝ) ∧ (q₂ : ℝ) ≤ X ∧ q₂.Prime ∧ q₂ ≡ a₂ [MOD Q] := by
        have hcard := hsup a₂ hcop2
        have hpos : 0 < ((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
            X - X / Δ < (q : ℝ) ∧ (q : ℝ) ≤ X ∧ q.Prime ∧ q ≡ a₂ [MOD Q]).card := by
          have : 1 ≤ p ^ 2 := by nlinarith
          omega
        obtain ⟨q₂, hq₂⟩ := Finset.card_pos.mp hpos
        exact ⟨q₂, (mem_filter.mp hq₂).2⟩
      obtain ⟨q₁, hq₁_lo, hq₁_hi, hq₁_p, hq₁_mod⟩ := hex1
      obtain ⟨q₂, hq₂_lo, hq₂_hi, hq₂_p, hq₂_mod⟩ := hex2
      have h24_dvd : 24 ∣ Q := by
        dsimp only [Q]
        have h8 : 8 ∣ 2 ^ B := by
          rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
        simpa [show (24 : ℕ) = 8 * 3 by decide] using mul_dvd_mul h8 (dvd_mul_right 3 p)
      have h2p_dvd : 2 * p ∣ Q := by
        dsimp only [Q]; exact mul_dvd_mul (dvd_pow_self 2 (by omega)) (dvd_mul_left p 3)
      have h2B_dvd : 2 ^ B ∣ Q := dvd_mul_right (2 ^ B) (3 * p)
      have h8_dvd : 8 ∣ Q := dvd_trans (by decide : 8 ∣ 24) h24_dvd
      have hq₁_24 : q₁ % 24 = 1 := Eq.trans (Nat.ModEq.of_dvd h24_dvd hq₁_mod) h1_24
      have hq₂_24 : q₂ % 24 = 7 := Eq.trans (Nat.ModEq.of_dvd h24_dvd hq₂_mod) h2_24
      have hq₁_2p : q₁ % (2 * p) = 1 := Eq.trans (Nat.ModEq.of_dvd h2p_dvd hq₁_mod) h1_2p
      have hq₂_2p : q₂ % (2 * p) = 1 := Eq.trans (Nat.ModEq.of_dvd h2p_dvd hq₂_mod) h2_2p
      have hne : q₁ ≠ q₂ := fun heq ↦ by
        have h1 := Nat.ModEq.of_dvd h8_dvd hq₁_mod
        have h2 := Nat.ModEq.of_dvd h8_dvd hq₂_mod
        rw [heq] at h1; exact hne8 (h1.symm.trans h2)
      have hprod_mod : (q₁ * q₂) % 2 ^ B = 2 ^ B - 1 :=
        Eq.trans ((Nat.ModEq.of_dvd h2B_dvd hq₁_mod).mul (Nat.ModEq.of_dvd h2B_dvd hq₂_mod)) hprod_2B
      have hX_sq : X ^ 2 = ((2 ^ p : ℕ) : ℝ) := by
        dsimp only [X]
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
          show ((p : ℝ) / 2) * ((2 : ℕ) : ℝ) = (p : ℝ) by push_cast; ring, Real.rpow_natCast]
        norm_cast
      have hupper : q₁ * q₂ < 2 ^ p - 1 := by
        have h1 : ((q₁ * q₂ : ℕ) : ℝ) < ((2 ^ p - 1 : ℕ) : ℝ) := by
          have hX_gt2 : (2 : ℝ) < X := by
            dsimp only [X]
            have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
            simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : (1 : ℝ) < (p : ℝ) / 2)
          have hmin_le : min (q₁ : ℝ) (q₂ : ℝ) ≤ X - 1 := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (q₁ : ℝ) + 1 ≤ (q₂ : ℝ) := by exact_mod_cast (show q₁ + 1 ≤ q₂ by omega)
              exact (min_le_left _ _).trans (by linarith)
            · have : (q₂ : ℝ) + 1 ≤ (q₁ : ℝ) := by exact_mod_cast (show q₂ + 1 ≤ q₁ by omega)
              exact (min_le_right _ _).trans (by linarith)
          have hprod_le : (q₁ : ℝ) * (q₂ : ℝ) ≤ (X - 1) * X := by
            rcases le_total (q₁ : ℝ) (q₂ : ℝ) with h12 | h21
            · rw [min_eq_left h12] at hmin_le
              exact mul_le_mul hmin_le hq₂_hi (by positivity) (by linarith)
            · rw [min_eq_right h21] at hmin_le
              rw [mul_comm]; exact mul_le_mul hmin_le hq₁_hi (by positivity) (by linarith)
          have hge1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
          rw [Nat.cast_sub hge1, Nat.cast_one, Nat.cast_mul, ← hX_sq]; nlinarith
        exact_mod_cast h1
      have hlower : ((2 ^ p : ℕ) : ℝ) - (2 : ℝ) ^ (p - B) < ((q₁ * q₂ : ℕ) : ℝ) := by
        have hX_pos : 0 < X := Real.rpow_pos_of_pos two_pos _
        have hΔ_ge2 : (2 : ℝ) ≤ Δ := by
          dsimp only [Δ]
          have : (2 : ℝ) ≤ (2 : ℝ) ^ B := by exact_mod_cast (Nat.le_self_pow (by omega : B ≠ 0) 2)
          linarith
        have hY_nn : 0 ≤ X - X / Δ := by
          linarith [div_le_div_of_nonneg_left hX_pos.le two_pos hΔ_ge2]
        have hmul : (X - X / Δ) ^ 2 < ((q₁ * q₂ : ℕ) : ℝ) := by
          rw [Nat.cast_mul, sq]; exact mul_lt_mul'' hq₁_lo hq₂_lo hY_nn hY_nn
        have hpow_div : ((2 ^ p : ℕ) : ℝ) / (2 : ℝ) ^ B = (2 : ℝ) ^ (p - B) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, ← pow_sub₀ (2 : ℝ) (by norm_num) hB_le_p]
        have hsq_exp : (X - X / Δ) ^ 2 = ((2 ^ p : ℕ) : ℝ) - ((2 ^ p : ℕ) : ℝ) / (2 : ℝ) ^ B +
            ((2 ^ p : ℕ) : ℝ) / Δ ^ 2 := by
          dsimp only [Δ]; rw [← hX_sq]
          have h2B : (2 : ℝ) ^ B ≠ 0 := by positivity
          field_simp [h2B]; ring
        rw [hsq_exp, hpow_div] at hmul
        have hpos_rem : 0 < ((2 ^ p : ℕ) : ℝ) / Δ ^ 2 := by positivity
        linarith
      exact ⟨q₁, q₂, fun _ _ ↦ ⟨hB5, hB1, hq₁_p, hq₂_p, hne, hq₁_lo, hq₁_hi, hq₂_lo, hq₂_hi,
        hq₁_24, hq₂_24, hq₁_2p, hq₂_2p, hprod_mod, hlower, hupper⟩⟩
    · exact ⟨0, 0, fun hpP hp ↦ absurd ⟨hpP, hp⟩ hcond⟩
  choose q₁ q₂ hq using hex_pair
  refine ⟨α₂, P₀, q₁, q₂, hα₂, hP₀, fun p hpP hp ↦ ?_, fun p₁ p₂ hp₁P hp₂P hp₁ hp₂ hne ↦ ?_⟩
  · obtain ⟨hB5, hB1, h1p, h2p, hne, _, _, _, _, h1_24, h2_24, h1_2p, h2_2p, hm, hlo, hhi⟩ :=
      hq p hpP hp
    exact ⟨hB5, hB1, h1p, h2p, hne, h1_24, h2_24, h1_2p, h2_2p, hm, hlo, hhi⟩
  · -- Strict interval separation across distinct odd primes p₁ < p₂ → pairwise coprime!
    have hsep : ∀ {u v : ℕ}, P₀ ≤ u → P₀ ≤ v → u.Prime → v.Prime → u < v →
        Nat.Coprime (q₁ u * q₂ u) (q₁ v * q₂ v) := by
      intro u v huP hvP hu hv huv
      have hu_odd : Odd u := hu.odd_of_ne_two (by omega)
      have hv_odd : Odd v := hv.odd_of_ne_two (by omega)
      have huv2 : u + 2 ≤ v := by obtain ⟨a, rfl⟩ := hu_odd; obtain ⟨b, rfl⟩ := hv_odd; omega
      obtain ⟨_, _, hu1p, hu2p, _, _, hu1_hi, _, hu2_hi, _, _, _, _, _, _, _⟩ := hq u huP hu
      obtain ⟨hvB5, _, hv1p, hv2p, _, hv1_lo, _, hv2_lo, _, _, _, _, _, _, _, _⟩ := hq v hvP hv
      have hsep_val : (2 : ℝ) ^ ((u : ℝ) / 2) <
          (2 : ℝ) ^ ((v : ℝ) / 2) - (2 : ℝ) ^ ((v : ℝ) / 2) / (2 * (2 : ℝ) ^ ⌊α₂ * (v : ℝ)⌋₊) := by
        have hXv_pos : (0 : ℝ) < (2 : ℝ) ^ ((v : ℝ) / 2) := Real.rpow_pos_of_pos two_pos _
        have h2u_le : (2 : ℝ) ^ ((u : ℝ) / 2) ≤ (2 : ℝ) ^ ((v : ℝ) / 2) / 2 := by
          have h1 : (2 : ℝ) ^ ((u : ℝ) / 2) * 2 ≤ (2 : ℝ) ^ ((v : ℝ) / 2) := by
            rw [show (2 : ℝ) ^ ((u : ℝ) / 2) * 2 = (2 : ℝ) ^ ((u : ℝ) / 2 + 1) by
              rw [Real.rpow_add two_pos, Real.rpow_one]]
            apply Real.rpow_le_rpow_of_exponent_le one_le_two
            have : (u : ℝ) + 2 ≤ (v : ℝ) := by exact_mod_cast huv2
            linarith
          linarith
        have hΔv : (4 : ℝ) ≤ 2 * (2 : ℝ) ^ ⌊α₂ * (v : ℝ)⌋₊ := by
          have h2B : (2 : ℝ) ≤ (2 : ℝ) ^ ⌊α₂ * (v : ℝ)⌋₊ := by
            exact_mod_cast (Nat.le_self_pow (by omega : ⌊α₂ * (v : ℝ)⌋₊ ≠ 0) 2)
          linarith
        have hdiv : (2 : ℝ) ^ ((v : ℝ) / 2) / (2 * (2 : ℝ) ^ ⌊α₂ * (v : ℝ)⌋₊) ≤
            (2 : ℝ) ^ ((v : ℝ) / 2) / 4 := div_le_div_of_nonneg_left hXv_pos.le (by norm_num) hΔv
        linarith
      have hne_ij : ∀ a b : ℕ, a.Prime → b.Prime → (a : ℝ) ≤ (2 : ℝ) ^ ((u : ℝ) / 2) →
          (2 : ℝ) ^ ((v : ℝ) / 2) - (2 : ℝ) ^ ((v : ℝ) / 2) / (2 * (2 : ℝ) ^ ⌊α₂ * (v : ℝ)⌋₊) <
            (b : ℝ) → Nat.Coprime a b := fun a b ha hb ha_hi hb_lo ↦
        (Nat.coprime_primes ha hb).mpr fun heq ↦ by rw [heq] at ha_hi; linarith
      exact ((hne_ij _ _ hu1p hv1p hu1_hi hv1_lo).mul_right (hne_ij _ _ hu1p hv2p hu1_hi hv2_lo)).mul_left
        ((hne_ij _ _ hu2p hv1p hu2_hi hv1_lo).mul_right (hne_ij _ _ hu2p hv2p hu2_hi hv2_lo))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hsep hp₁P hp₂P hp₁ hp₂ hlt
    · exact (hsep hp₂P hp₁P hp₂ hp₁ hgt).symm

/-! ### Three distinct prime factors -/

/-- **Theorem 1, three factors.** For every sufficiently large prime `p` the three
distinct primes are all one modulo `2p` and seven modulo 24. Their product lies strictly
below `2^p - 1` and agrees with it in the first and last `⌊α₃ * p⌋₊` binary digits.
Products at distinct eligible indices are coprime. -/
theorem linear_bit_omega3_realization :
    ∃ (α₃ : ℝ) (P₀ : ℕ) (q₁ q₂ q₃ : ℕ → ℕ), 0 < α₃ ∧ 5 ≤ P₀ ∧
      (∀ p : ℕ, P₀ ≤ p → p.Prime →
        let B : ℕ := ⌊α₃ * (p : ℝ)⌋₊
        let T : ℕ := ⌊α₃ * (p : ℝ)⌋₊
        5 ≤ B ∧ 1 ≤ T ∧
        (q₁ p).Prime ∧ (q₂ p).Prime ∧ (q₃ p).Prime ∧
        q₁ p ≠ q₂ p ∧ q₁ p ≠ q₃ p ∧ q₂ p ≠ q₃ p ∧
        q₁ p % 24 = 7 ∧ q₂ p % 24 = 7 ∧ q₃ p % 24 = 7 ∧
        q₁ p % (2 * p) = 1 ∧ q₂ p % (2 * p) = 1 ∧ q₃ p % (2 * p) = 1 ∧
        (q₁ p * q₂ p * q₃ p) % (2 ^ B) = 2 ^ B - 1 ∧
        ((2 ^ p : ℕ) : ℝ) - (2 : ℝ) ^ (p - T) < ((q₁ p * q₂ p * q₃ p : ℕ) : ℝ) ∧
        q₁ p * q₂ p * q₃ p < 2 ^ p - 1) ∧
      (∀ p₁ p₂ : ℕ, P₀ ≤ p₁ → P₀ ≤ p₂ → p₁.Prime → p₂.Prime → p₁ ≠ p₂ →
        Nat.Coprime (q₁ p₁ * q₂ p₁ * q₃ p₁) (q₁ p₂ * q₂ p₂ * q₃ p₂)) := by
  obtain ⟨α₀, P₀, hα₀, _, hP₀, hsup_all⟩ := linear_bit_prime_supply (fun _ ↦ 3) 3 (by norm_num) 3
    (fun _ _ ↦ by decide)
    (fun p hp3 ↦ by
      have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hlog : (1 : ℝ) ≤ Real.log (p : ℝ) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
          (le_trans (by linarith [Real.exp_one_lt_d9]) hp3R)
      norm_num; linarith)
  set α₃ : ℝ := α₀ / 3
  have hα₃ : 0 < α₃ := by dsimp only [α₃]; positivity
  have hα_eq : ∀ p : ℕ, α₀ * (p : ℝ) / 3 = α₃ * (p : ℝ) := fun p ↦ by
    dsimp only [α₃]; ring
  have hex_triple : ∀ p : ℕ, ∃ a b c : ℕ,
      P₀ ≤ p → p.Prime →
        let B : ℕ := ⌊α₃ * (p : ℝ)⌋₊
        let X : ℝ := (2 : ℝ) ^ ((p : ℝ) / 3)
        let Δ : ℝ := 3 * (2 : ℝ) ^ B
        5 ≤ B ∧ 1 ≤ B ∧
        a.Prime ∧ b.Prime ∧ c.Prime ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        X - X / Δ < (a : ℝ) ∧ (a : ℝ) ≤ X ∧
        X - X / Δ < (b : ℝ) ∧ (b : ℝ) ≤ X ∧
        X - X / Δ < (c : ℝ) ∧ (c : ℝ) ≤ X ∧
        a % 24 = 7 ∧ b % 24 = 7 ∧ c % 24 = 7 ∧
        a % (2 * p) = 1 ∧ b % (2 * p) = 1 ∧ c % (2 * p) = 1 ∧
        (a * b * c) % (2 ^ B) = 2 ^ B - 1 ∧
        ((2 ^ p : ℕ) : ℝ) - (2 : ℝ) ^ (p - B) < ((a * b * c : ℕ) : ℝ) ∧
        a * b * c < 2 ^ p - 1 := by
    intro p
    by_cases hcond : P₀ ≤ p ∧ p.Prime
    · obtain ⟨hpP, hp⟩ := hcond
      have hp5 : 5 ≤ p := le_trans hP₀ hpP
      have hspec := hsup_all p hpP hp
      simp only [Nat.cast_ofNat, hα_eq p] at hspec
      obtain ⟨hB5, hB1, hB_le_p, _, hsup⟩ := hspec
      set B : ℕ := ⌊α₃ * (p : ℝ)⌋₊
      set Q : ℕ := 2 ^ B * (3 * p)
      set X : ℝ := (2 : ℝ) ^ ((p : ℝ) / 3)
      set Δ : ℝ := 3 * (2 : ℝ) ^ B
      obtain ⟨a₁, a₂, a₃, hcop1, hcop2, hcop3, h1_32, h2_32, h3_32,
          h1_24, h2_24, h3_24, h1_2p, h2_2p, h3_2p, hprod_2B⟩ :=
        omega3_residue_classes_valid hp hp5 hB5
      have hex (a : ℕ) (hcop : Nat.Coprime a Q) :
          ∃ q : ℕ, X - X / Δ < (q : ℝ) ∧ (q : ℝ) ≤ X ∧ q.Prime ∧ q ≡ a [MOD Q] := by
        have hcard := hsup a hcop
        have hpos : 0 < ((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
            X - X / Δ < (q : ℝ) ∧ (q : ℝ) ≤ X ∧ q.Prime ∧ q ≡ a [MOD Q]).card := by
          have : 1 ≤ p ^ 2 := by nlinarith
          omega
        obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
        exact ⟨q, (mem_filter.mp hq).2⟩
      obtain ⟨q₁, hq₁_lo, hq₁_hi, hq₁_p, hq₁_mod⟩ := hex a₁ hcop1
      obtain ⟨q₂, hq₂_lo, hq₂_hi, hq₂_p, hq₂_mod⟩ := hex a₂ hcop2
      obtain ⟨q₃, hq₃_lo, hq₃_hi, hq₃_p, hq₃_mod⟩ := hex a₃ hcop3
      have h32_dvd : 32 ∣ Q := dvd_trans
        (by rw [show (32 : ℕ) = 2 ^ 5 by decide]; exact Nat.pow_dvd_pow 2 hB5) (dvd_mul_right _ _)
      have h24_dvd : 24 ∣ Q := by
        dsimp only [Q]
        have h8 : 8 ∣ 2 ^ B := by
          rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
        simpa [show (24 : ℕ) = 8 * 3 by decide] using mul_dvd_mul h8 (dvd_mul_right 3 p)
      have h2p_dvd : 2 * p ∣ Q := by
        dsimp only [Q]; exact mul_dvd_mul (dvd_pow_self 2 (by omega)) (dvd_mul_left p 3)
      have h2B_dvd : 2 ^ B ∣ Q := dvd_mul_right (2 ^ B) (3 * p)
      have hq₁_32 : q₁ % 32 = 7 := Eq.trans (Nat.ModEq.of_dvd h32_dvd hq₁_mod) h1_32
      have hq₂_32 : q₂ % 32 = 23 := Eq.trans (Nat.ModEq.of_dvd h32_dvd hq₂_mod) h2_32
      have hq₃_32 : q₃ % 32 = 31 := Eq.trans (Nat.ModEq.of_dvd h32_dvd hq₃_mod) h3_32
      have hne12 : q₁ ≠ q₂ := fun h ↦ by rw [h] at hq₁_32; omega
      have hne13 : q₁ ≠ q₃ := fun h ↦ by rw [h] at hq₁_32; omega
      have hne23 : q₂ ≠ q₃ := fun h ↦ by rw [h] at hq₂_32; omega
      have hq₁_24 : q₁ % 24 = 7 := Eq.trans (Nat.ModEq.of_dvd h24_dvd hq₁_mod) h1_24
      have hq₂_24 : q₂ % 24 = 7 := Eq.trans (Nat.ModEq.of_dvd h24_dvd hq₂_mod) h2_24
      have hq₃_24 : q₃ % 24 = 7 := Eq.trans (Nat.ModEq.of_dvd h24_dvd hq₃_mod) h3_24
      have hq₁_2p : q₁ % (2 * p) = 1 :=
        (Eq.trans (Nat.ModEq.of_dvd h2p_dvd hq₁_mod) h1_2p).trans (Nat.mod_eq_of_lt (by omega))
      have hq₂_2p : q₂ % (2 * p) = 1 :=
        (Eq.trans (Nat.ModEq.of_dvd h2p_dvd hq₂_mod) h2_2p).trans (Nat.mod_eq_of_lt (by omega))
      have hq₃_2p : q₃ % (2 * p) = 1 :=
        (Eq.trans (Nat.ModEq.of_dvd h2p_dvd hq₃_mod) h3_2p).trans (Nat.mod_eq_of_lt (by omega))
      have hprod_mod : (q₁ * q₂ * q₃) % 2 ^ B = 2 ^ B - 1 := by
        have hm := ((Nat.ModEq.of_dvd h2B_dvd hq₁_mod).mul (Nat.ModEq.of_dvd h2B_dvd hq₂_mod)).mul
          (Nat.ModEq.of_dvd h2B_dvd hq₃_mod)
        have hlt : 2 ^ B - 1 < 2 ^ B := by have := Nat.one_le_pow B 2 (by decide); omega
        exact Eq.trans (hm.trans hprod_2B) (Nat.mod_eq_of_lt hlt)
      have hX_cube : X ^ 3 = ((2 ^ p : ℕ) : ℝ) := by
        dsimp only [X]
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
          show ((p : ℝ) / 3) * ((3 : ℕ) : ℝ) = (p : ℝ) by push_cast; ring, Real.rpow_natCast]
        norm_cast
      have hX_gt2 : (2 : ℝ) < X := by
        have hq₁_ge3 : (3 : ℝ) ≤ (q₁ : ℝ) := by
          have := hq₁_p.two_le; exact_mod_cast (show 3 ≤ q₁ by omega)
        linarith
      have hupper : q₁ * q₂ * q₃ < 2 ^ p - 1 := by
        have h1 : ((q₁ * q₂ * q₃ : ℕ) : ℝ) < ((2 ^ p - 1 : ℕ) : ℝ) := by
          have hmin_le : min (q₁ : ℝ) (q₂ : ℝ) ≤ X - 1 := by
            rcases lt_or_gt_of_ne hne12 with hlt | hgt
            · have : (q₁ : ℝ) + 1 ≤ (q₂ : ℝ) := by exact_mod_cast (show q₁ + 1 ≤ q₂ by omega)
              exact (min_le_left _ _).trans (by linarith)
            · have : (q₂ : ℝ) + 1 ≤ (q₁ : ℝ) := by exact_mod_cast (show q₂ + 1 ≤ q₁ by omega)
              exact (min_le_right _ _).trans (by linarith)
          have hprod12 : (q₁ : ℝ) * (q₂ : ℝ) ≤ (X - 1) * X := by
            rcases le_total (q₁ : ℝ) (q₂ : ℝ) with h12 | h21
            · rw [min_eq_left h12] at hmin_le
              exact mul_le_mul hmin_le hq₂_hi (by positivity) (by linarith)
            · rw [min_eq_right h21] at hmin_le
              rw [mul_comm]; exact mul_le_mul hmin_le hq₁_hi (by positivity) (by linarith)
          have hprod123 : (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) ≤ (X - 1) * X * X :=
            mul_le_mul hprod12 hq₃_hi (by positivity) (by nlinarith)
          have hge1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
          rw [Nat.cast_sub hge1, Nat.cast_one, Nat.cast_mul, Nat.cast_mul, ← hX_cube]
          nlinarith
        exact_mod_cast h1
      have hlower : ((2 ^ p : ℕ) : ℝ) - (2 : ℝ) ^ (p - B) < ((q₁ * q₂ * q₃ : ℕ) : ℝ) := by
        have hX_pos : 0 < X := Real.rpow_pos_of_pos two_pos _
        have hΔ_ge6 : (6 : ℝ) ≤ Δ := by
          dsimp only [Δ]
          have : (2 : ℝ) ≤ (2 : ℝ) ^ B := by exact_mod_cast (Nat.le_self_pow (by omega : B ≠ 0) 2)
          linarith
        have hY_nn : 0 ≤ X - X / Δ := by
          linarith [div_le_div_of_nonneg_left hX_pos.le (by norm_num : (0 : ℝ) < 6) hΔ_ge6]
        have hmul : (X - X / Δ) ^ 3 < ((q₁ * q₂ * q₃ : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_mul, pow_succ, sq]
          have h12 := mul_lt_mul'' hq₁_lo hq₂_lo hY_nn hY_nn
          exact mul_lt_mul'' h12 hq₃_lo (mul_nonneg hY_nn hY_nn) hY_nn
        have hbern : 1 - (3 : ℝ) / Δ ≤ (1 - 1 / Δ) ^ 3 := by
          have hle : (-2 : ℝ) ≤ -(1 / Δ) := by
            have : 1 / Δ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            linarith
          have h := one_add_mul_le_pow hle 3
          push_cast at h
          linarith [show (1 + -(1 / Δ)) ^ 3 = (1 - 1 / Δ) ^ 3 by ring,
            show 1 + 3 * -(1 / Δ) = 1 - 3 / Δ by ring]
        have hX3_eq : (X - X / Δ) ^ 3 = ((2 ^ p : ℕ) : ℝ) * (1 - 1 / Δ) ^ 3 := by
          rw [show X - X / Δ = X * (1 - 1 / Δ) by ring, mul_pow, hX_cube]
        have h3_div_Δ : (3 : ℝ) / Δ = 1 / (2 : ℝ) ^ B := by
          dsimp only [Δ]; field_simp [show (2 : ℝ) ^ B ≠ 0 by positivity]
        have hpow_div : ((2 ^ p : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ B) =
            ((2 ^ p : ℕ) : ℝ) - (2 : ℝ) ^ (p - B) := by
          rw [mul_sub, mul_one, mul_one_div, Nat.cast_pow, Nat.cast_ofNat,
            div_eq_mul_inv, ← pow_sub₀ (2 : ℝ) (by norm_num) hB_le_p]
        have hlow_le : ((2 ^ p : ℕ) : ℝ) - (2 : ℝ) ^ (p - B) ≤ (X - X / Δ) ^ 3 := by
          rw [hX3_eq, ← hpow_div, ← h3_div_Δ]
          exact mul_le_mul_of_nonneg_left hbern (by positivity)
        linarith
      exact ⟨q₁, q₂, q₃, fun _ _ ↦ ⟨hB5, hB1, hq₁_p, hq₂_p, hq₃_p, hne12, hne13, hne23,
        hq₁_lo, hq₁_hi, hq₂_lo, hq₂_hi, hq₃_lo, hq₃_hi,
        hq₁_24, hq₂_24, hq₃_24, hq₁_2p, hq₂_2p, hq₃_2p, hprod_mod, hlower, hupper⟩⟩
    · exact ⟨0, 0, 0, fun hpP hp ↦ absurd ⟨hpP, hp⟩ hcond⟩
  choose q₁ q₂ q₃ hq using hex_triple
  refine ⟨α₃, P₀, q₁, q₂, q₃, hα₃, hP₀, fun p hpP hp ↦ ?_, fun p₁ p₂ hp₁P hp₂P hp₁ hp₂ hne ↦ ?_⟩
  · obtain ⟨hB5, hB1, h1p, h2p, h3p, h12, h13, h23, _, _, _, _, _, _,
      h1_24, h2_24, h3_24, h1_2p, h2_2p, h3_2p, hm, hlo, hhi⟩ := hq p hpP hp
    exact ⟨hB5, hB1, h1p, h2p, h3p, h12, h13, h23, h1_24, h2_24, h3_24, h1_2p, h2_2p, h3_2p,
      hm, hlo, hhi⟩
  · -- Strict interval separation across distinct odd primes p₁ < p₂ (since 2^(2/3) > 3/2 > 6/5)
    have hsep : ∀ {u v : ℕ}, P₀ ≤ u → P₀ ≤ v → u.Prime → v.Prime → u < v →
        Nat.Coprime (q₁ u * q₂ u * q₃ u) (q₁ v * q₂ v * q₃ v) := by
      intro u v huP hvP hu hv huv
      have hu_odd : Odd u := hu.odd_of_ne_two (by omega)
      have hv_odd : Odd v := hv.odd_of_ne_two (by omega)
      have huv2 : u + 2 ≤ v := by obtain ⟨a, rfl⟩ := hu_odd; obtain ⟨b, rfl⟩ := hv_odd; omega
      obtain ⟨_, _, hu1p, hu2p, hu3p, _, _, _, _, hu1_hi, _, hu2_hi, _, hu3_hi,
          _, _, _, _, _, _, _, _, _⟩ := hq u huP hu
      obtain ⟨hvB5, _, hv1p, hv2p, hv3p, _, _, _, hv1_lo, _, hv2_lo, _, hv3_lo, _,
          _, _, _, _, _, _, _, _, _⟩ := hq v hvP hv
      have hsep_val : (2 : ℝ) ^ ((u : ℝ) / 3) <
          (2 : ℝ) ^ ((v : ℝ) / 3) - (2 : ℝ) ^ ((v : ℝ) / 3) / (3 * (2 : ℝ) ^ ⌊α₃ * (v : ℝ)⌋₊) := by
        have hXv_pos : (0 : ℝ) < (2 : ℝ) ^ ((v : ℝ) / 3) := Real.rpow_pos_of_pos two_pos _
        have h23 : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) := by
          have h1 : ((3 / 2 : ℝ) ^ 3) ≤ ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul two_pos.le]
            norm_num
          have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
          rw [← Real.rpow_natCast (3 / 2 : ℝ) 3, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul (by positivity)] at h2
          norm_num at h2
          exact h2
        have hXu_le : (2 : ℝ) ^ ((u : ℝ) / 3) ≤ (2 / 3 : ℝ) * (2 : ℝ) ^ ((v : ℝ) / 3) := by
          have h1 : (2 : ℝ) ^ ((u : ℝ) / 3) * (3 / 2 : ℝ) ≤ (2 : ℝ) ^ ((v : ℝ) / 3) := by
            calc (2 : ℝ) ^ ((u : ℝ) / 3) * (3 / 2 : ℝ)
                ≤ (2 : ℝ) ^ ((u : ℝ) / 3) * (2 : ℝ) ^ (2 / 3 : ℝ) :=
                  mul_le_mul_of_nonneg_left h23 (by positivity)
              _ = (2 : ℝ) ^ ((u : ℝ) / 3 + 2 / 3) := (Real.rpow_add two_pos _ _).symm
              _ ≤ (2 : ℝ) ^ ((v : ℝ) / 3) := by
                  apply Real.rpow_le_rpow_of_exponent_le one_le_two
                  have : (u : ℝ) + 2 ≤ (v : ℝ) := by exact_mod_cast huv2
                  linarith
          linarith
        have hΔv : (6 : ℝ) ≤ 3 * (2 : ℝ) ^ ⌊α₃ * (v : ℝ)⌋₊ := by
          have h2B : (2 : ℝ) ≤ (2 : ℝ) ^ ⌊α₃ * (v : ℝ)⌋₊ := by
            exact_mod_cast (Nat.le_self_pow (by omega : ⌊α₃ * (v : ℝ)⌋₊ ≠ 0) 2)
          linarith
        have hdiv : (2 : ℝ) ^ ((v : ℝ) / 3) / (3 * (2 : ℝ) ^ ⌊α₃ * (v : ℝ)⌋₊) ≤
            (2 : ℝ) ^ ((v : ℝ) / 3) / 6 := div_le_div_of_nonneg_left hXv_pos.le (by norm_num) hΔv
        linarith
      have hne_ij : ∀ a b : ℕ, a.Prime → b.Prime → (a : ℝ) ≤ (2 : ℝ) ^ ((u : ℝ) / 3) →
          (2 : ℝ) ^ ((v : ℝ) / 3) - (2 : ℝ) ^ ((v : ℝ) / 3) / (3 * (2 : ℝ) ^ ⌊α₃ * (v : ℝ)⌋₊) <
            (b : ℝ) → Nat.Coprime a b := fun a b ha hb ha_hi hb_lo ↦
        (Nat.coprime_primes ha hb).mpr fun heq ↦ by rw [heq] at ha_hi; linarith
      have hcop_v : ∀ a : ℕ, a.Prime → (a : ℝ) ≤ (2 : ℝ) ^ ((u : ℝ) / 3) →
          Nat.Coprime a (q₁ v * q₂ v * q₃ v) := fun a ha ha_hi ↦
        ((hne_ij a _ ha hv1p ha_hi hv1_lo).mul_right (hne_ij a _ ha hv2p ha_hi hv2_lo)).mul_right
          (hne_ij a _ ha hv3p ha_hi hv3_lo)
      exact ((hcop_v _ hu1p hu1_hi).mul_left (hcop_v _ hu2p hu2_hi)).mul_left (hcop_v _ hu3p hu3_hi)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hsep hp₁P hp₂P hp₁ hp₂ hlt
    · exact (hsep hp₂P hp₁P hp₂ hp₁ hgt).symm

/-! ### A growing number of prime factors -/

private lemma pow_lt_prod_range {c : ℝ} {g : ℕ → ℝ} (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m)
    (hlt : ∀ j < m, c < g j) :
    c ^ m < ∏ j ∈ range m, g j := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [pow_one, Finset.prod_range_one]
    exact hlt 0 (by decide)
  | succ n hn ih =>
    rw [pow_succ, Finset.prod_range_succ]
    have h1 := ih fun j hj ↦ hlt j (by omega)
    have h2 := hlt n (by omega)
    exact mul_lt_mul'' h1 h2 (pow_pos hc n).le hc.le

/-- Helper: Given `forb : Finset ℕ` with `forb.card < p^2`, choose a fresh set `S` of `k p` primes
avoiding `forb`, matching `B = T = ⌊α₀ * p / k p⌋₊` simultaneous bottom AND top bits of `M_p`. -/
private lemma variable_omega_step {k : ℕ → ℕ} {α₀ : ℝ} {p : ℕ} (hp : p.Prime) (hp10 : 10 ≤ p)
    (hm2 : 2 ≤ k p)
    (hB5 : 5 ≤ ⌊α₀ * (p : ℝ) / (k p : ℝ)⌋₊)
    (hB_le_p : ⌊α₀ * (p : ℝ) / (k p : ℝ)⌋₊ ≤ p)
    (h8k_lt : 8 * k p < 2 ^ ⌊α₀ * (p : ℝ) / (k p : ℝ)⌋₊)
    (hsup : ∀ a : ℕ, Nat.Coprime a (2 ^ ⌊α₀ * (p : ℝ) / (k p : ℝ)⌋₊ * (3 * p)) →
      p ^ 2 ≤ ((Finset.Icc 1 ⌊(2 : ℝ) ^ ((p : ℝ) / (k p : ℝ))⌋₊).filter fun q : ℕ ↦
        (2 : ℝ) ^ ((p : ℝ) / (k p : ℝ)) -
            (2 : ℝ) ^ ((p : ℝ) / (k p : ℝ)) /
              ((k p : ℝ) * (2 : ℝ) ^ ⌊α₀ * (p : ℝ) / (k p : ℝ)⌋₊) < (q : ℝ) ∧
          (q : ℝ) ≤ (2 : ℝ) ^ ((p : ℝ) / (k p : ℝ)) ∧ q.Prime ∧
          q ≡ a [MOD 2 ^ ⌊α₀ * (p : ℝ) / (k p : ℝ)⌋₊ * (3 * p)]).card)
    (forb : Finset ℕ) (hforb : forb.card < p ^ 2) :
    let B : ℕ := ⌊α₀ * (p : ℝ) / (k p : ℝ)⌋₊
    ∃ S : Finset ℕ, S.card = k p ∧ Disjoint S forb ∧
      (∀ q ∈ S, q.Prime ∧ q % (2 * p) = 1) ∧
      (∏ q ∈ S, q) % (2 ^ B) = 2 ^ B - 1 ∧
      ((2 ^ p : ℕ) : ℝ) - (2 : ℝ) ^ (p - B) < ((∏ q ∈ S, q : ℕ) : ℝ) ∧
      ∏ q ∈ S, q < 2 ^ p - 1 := by
  intro B
  change 5 ≤ B at hB5
  change B ≤ p at hB_le_p
  change 8 * k p < 2 ^ B at h8k_lt
  set Q : ℕ := 2 ^ B * (3 * p)
  set X : ℝ := (2 : ℝ) ^ ((p : ℝ) / (k p : ℝ))
  set Δ : ℝ := (k p : ℝ) * (2 : ℝ) ^ B
  let m : ℕ := k p
  have hcop2B_3p : Nat.Coprime (2 ^ B) (3 * p) :=
    (Nat.coprime_two_left.mpr ((by decide : Odd 3).mul (hp.odd_of_ne_two (by omega)))).pow_left B
  let bLow : ℕ → ℕ := fun j ↦ 8 * j + 1
  have hbLow_odd : ∀ j, Odd (bLow j) := fun j ↦ ⟨4 * j, by dsimp only [bLow]; ring⟩
  have hprodLow_odd : Odd (∏ j ∈ range (m - 1), bLow j) := by
    induction (m - 1) with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ]; exact ih.mul (hbLow_odd n)
  have hprodLow_cop : Nat.Coprime (∏ j ∈ range (m - 1), bLow j) (2 ^ B) :=
    (Nat.coprime_two_right.mpr hprodLow_odd).pow_right B
  let P_low : ℕ := ∏ j ∈ range (m - 1), bLow j
  let uLow : (ZMod (2 ^ B))ˣ := ZMod.unitOfCoprime P_low hprodLow_cop
  let bLast : ℕ := (-(uLow⁻¹ : (ZMod (2 ^ B))ˣ).val).val
  have hbLast_mul : (P_low * bLast) % 2 ^ B = 2 ^ B - 1 := by
    have : NeZero (2 ^ B) := ⟨by positivity⟩
    have hZ : ((P_low * bLast : ℕ) : ZMod (2 ^ B)) = ((2 ^ B - 1 : ℕ) : ZMod (2 ^ B)) := by
      push_cast
      have hbZ : (bLast : ZMod (2 ^ B)) = -(uLow⁻¹ : (ZMod (2 ^ B))ˣ).val := ZMod.natCast_zmod_val _
      rw [hbZ]
      have hP : (P_low : ZMod (2 ^ B)) = uLow.val := by simp [uLow]
      rw [hP, mul_neg, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hge1 : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
      rw [Nat.cast_sub hge1, Nat.cast_one]; simp
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hZ
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (show 2 ^ B - 1 < 2 ^ B by have := Nat.one_le_pow B 2 (by decide); omega)]
      using hmod
  have hbLast_mod8 : bLast % 8 = 7 := by
    have h8_dvd : 8 ∣ 2 ^ B := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
    have hP_mod8 : P_low % 8 = 1 := by
      have hgen : ∀ n : ℕ, (∏ j ∈ range n, bLow j) % 8 = 1 := by
        intro n; induction n with
        | zero => decide
        | succ n ih => rw [Finset.prod_range_succ, Nat.mul_mod, ih]; dsimp only [bLow]; omega
      exact hgen (m - 1)
    have hprod8 : (P_low * bLast) % 8 = 7 := by
      have hmod : P_low * bLast ≡ 2 ^ B - 1 [MOD 2 ^ B] := by
        rw [Nat.ModEq, hbLast_mul, Nat.mod_eq_of_lt (by have := Nat.one_le_pow B 2 (by decide); omega)]
      have h1 : (P_low * bLast) % 8 = (2 ^ B - 1) % 8 := Nat.ModEq.of_dvd h8_dvd hmod
      obtain ⟨r, hr⟩ := h8_dvd
      have h2B_ge32 : 32 ≤ 2 ^ B := le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) hB5)
      omega
    rw [Nat.mul_mod, hP_mod8, one_mul, Nat.mod_mod] at hprod8
    exact hprod8
  let bClass : ℕ → ℕ := fun j ↦ if j < m - 1 then bLow j else bLast
  let aClass : ℕ → ℕ := fun j ↦ (Nat.chineseRemainder hcop2B_3p (bClass j) 1).val
  have ha_cop : ∀ j < m, Nat.Coprime (aClass j) Q := by
    intro j _
    have h2B := (Nat.chineseRemainder hcop2B_3p (bClass j) 1).property.1
    have h3p := (Nat.chineseRemainder hcop2B_3p (bClass j) 1).property.2
    have hodd_b : Odd (bClass j) := by
      dsimp only [bClass]; split_ifs
      · exact hbLow_odd j
      · exact Nat.odd_iff.mpr (by omega)
    have ha_odd : Odd (aClass j) := by
      have h1 : aClass j % 2 = bClass j % 2 := Nat.ModEq.of_dvd (dvd_pow_self 2 (by omega)) h2B
      rw [Nat.odd_iff]; obtain ⟨r, hr⟩ := hodd_b; omega
    refine Nat.Coprime.mul_right ((Nat.coprime_two_right.mpr ha_odd).pow_right B) ?_
    refine Nat.Coprime.mul_right ?_ ?_
    · have h3 : aClass j % 3 = 1 := Nat.ModEq.of_dvd (dvd_mul_right 3 p) h3p
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide)]; omega
    · have hp1 : aClass j % p = 1 := by
        have h1 := Nat.ModEq.of_dvd (dvd_mul_left p 3) h3p
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using h1
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega
  have hex_q : ∀ j ∈ range m, ∃ q : ℕ, q ∉ forb ∧ X - X / Δ < (q : ℝ) ∧ (q : ℝ) ≤ X ∧ q.Prime ∧
      q ≡ aClass j [MOD Q] := by
    intro j hj
    set A := (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
        X - X / Δ < (q : ℝ) ∧ (q : ℝ) ≤ X ∧ q.Prime ∧ q ≡ aClass j [MOD Q]
    have hcard : p ^ 2 ≤ A.card := hsup (aClass j) (ha_cop j (Finset.mem_range.mp hj))
    have hpos : 0 < (A \ forb).card := by
      have h1 : A.card ≤ (A \ forb).card + forb.card := by
        have := Finset.card_sdiff_add_card_inter A forb
        have hle : (A ∩ forb).card ≤ forb.card := Finset.card_le_card Finset.inter_subset_right
        omega
      omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
    obtain ⟨hqA, hqnot⟩ := Finset.mem_sdiff.mp hq
    exact ⟨q, hqnot, (mem_filter.mp hqA).2⟩
  choose qf hq_not hq_lo hq_hi hq_p hq_mod using hex_q
  have h2B_dvd : 2 ^ B ∣ Q := dvd_mul_right (2 ^ B) (3 * p)
  have h8_dvd : 8 ∣ 2 ^ B := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
  have hq_mod2B : ∀ j (hj : j ∈ range m), qf j hj ≡ bClass j [MOD 2 ^ B] := fun j hj ↦
    (Nat.ModEq.of_dvd h2B_dvd (hq_mod j hj)).trans
      (Nat.chineseRemainder hcop2B_3p (bClass j) 1).property.1
  let f : Fin m → ℕ := fun i ↦ qf i.val (Finset.mem_range.mpr i.isLt)
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    have hf1 : f i₁ ≡ bClass i₁.val [MOD 2 ^ B] := hq_mod2B i₁.val (Finset.mem_range.mpr i₁.isLt)
    have hf2 : f i₂ ≡ bClass i₂.val [MOD 2 ^ B] := hq_mod2B i₂.val (Finset.mem_range.mpr i₂.isLt)
    rw [heq] at hf1
    have hmod : bClass i₁.val ≡ bClass i₂.val [MOD 2 ^ B] := hf1.symm.trans hf2
    by_cases h1 : i₁.val < m - 1 <;> by_cases h2 : i₂.val < m - 1
    · simp only [bClass, h1, h2, ↓reduceIte, bLow] at hmod
      have hlt1 : 8 * i₁.val + 1 < 2 ^ B := by omega
      have hlt2 : 8 * i₂.val + 1 < 2 ^ B := by omega
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
      exact Fin.ext (by omega)
    · exfalso
      have h8 := Nat.ModEq.of_dvd h8_dvd hmod
      simp only [bClass, h1, h2, ↓reduceIte, bLow] at h8
      rw [Nat.ModEq, hbLast_mod8] at h8; omega
    · exfalso
      have h8 := Nat.ModEq.of_dvd h8_dvd hmod
      simp only [bClass, h1, h2, ↓reduceIte, bLow] at h8
      rw [Nat.ModEq, hbLast_mod8] at h8; omega
    · exact Fin.ext (by omega)
  set S : Finset ℕ := Finset.univ.image f
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hS_disj : Disjoint S forb := by
    rw [Finset.disjoint_left]
    intro q hqS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hqS
    exact hq_not i.val (Finset.mem_range.mpr i.isLt)
  have hS_prod : ∏ q ∈ S, q = ∏ i : Fin m, f i :=
    Finset.prod_image fun _ _ _ _ h ↦ hf_inj h
  refine ⟨S, hS_card, hS_disj, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    have hi := Finset.mem_range.mpr i.isLt
    refine ⟨hq_p i.val hi, ?_⟩
    have hq_2B := hq_mod2B i.val hi
    have hodd_b : Odd (bClass i.val) := by
      dsimp only [bClass]; split_ifs
      · exact hbLow_odd i.val
      · exact Nat.odd_iff.mpr (by omega)
    have hq_2 : f i % 2 = 1 := by
      have h1 : f i % 2 = bClass i.val % 2 := Nat.ModEq.of_dvd (dvd_pow_self 2 (by omega)) hq_2B
      obtain ⟨r, hr⟩ := hodd_b; omega
    have hq_p1 : f i % p = 1 := by
      have hp_dvd : p ∣ Q := dvd_trans (dvd_mul_left p 3) (dvd_mul_left (3 * p) (2 ^ B))
      have h1 : f i ≡ aClass i.val [MOD p] := Nat.ModEq.of_dvd hp_dvd (hq_mod i.val hi)
      have h2 : aClass i.val ≡ 1 [MOD p] :=
        Nat.ModEq.of_dvd (dvd_mul_left p 3) (Nat.chineseRemainder hcop2B_3p (bClass i.val) 1).property.2
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using h1.trans h2
    have h1 : 2 ∣ f i - 1 := by omega
    have hp1 : p ∣ f i - 1 := by
      have hpos : 1 ≤ f i := (hq_p i.val hi).one_lt.le
      exact (Nat.modEq_iff_dvd' hpos).mp (by rw [Nat.ModEq, hq_p1, Nat.mod_eq_of_lt hp.one_lt])
    have hcop2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    have h2pdvd : 2 * p ∣ f i - 1 := hcop2p.mul_dvd_of_dvd_of_dvd h1 hp1
    have hmod : f i ≡ 1 [MOD 2 * p] := ((Nat.modEq_iff_dvd' (hq_p i.val hi).one_lt.le).mpr h2pdvd).symm
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < 2 * p)] using hmod
  · rw [hS_prod]
    have hmod_prod : (∏ i : Fin m, f i) ≡ ∏ i : Fin m, bClass i.val [MOD 2 ^ B] := by
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp [Nat.ModEq]
      | insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx]
        exact (hq_mod2B x.val (Finset.mem_range.mpr x.isLt)).mul ih
    have hb_prod : (∏ i : Fin m, bClass i.val) = P_low * bLast := by
      rw [Fin.prod_univ_eq_prod_range bClass m, show m = (m - 1) + 1 by omega, Finset.prod_range_succ]
      congr 1
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hlt : j < m - 1 := Finset.mem_range.mp hj
        simp [bClass, hlt]
      · simp [bClass]
    rw [hb_prod] at hmod_prod
    exact Eq.trans hmod_prod hbLast_mul
  · rw [hS_prod]
    have hX_pos : 0 < X := Real.rpow_pos_of_pos two_pos _
    have hX_pow : X ^ m = ((2 ^ p : ℕ) : ℝ) := by
      dsimp only [X, m]
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
        div_mul_cancel₀ _ (by exact_mod_cast (show k p ≠ 0 by omega) : (k p : ℝ) ≠ 0),
        Real.rpow_natCast]
      norm_cast
    have hΔ_ge2 : (2 : ℝ) ≤ Δ := by
      dsimp only [Δ, m]
      have h2B : (2 : ℝ) ≤ (2 : ℝ) ^ B := by exact_mod_cast (Nat.le_self_pow (by omega : B ≠ 0) 2)
      have hm2R : (2 : ℝ) ≤ (k p : ℝ) := by exact_mod_cast hm2
      nlinarith
    have hY_pos : 0 < X - X / Δ := by
      linarith [div_le_div_of_nonneg_left hX_pos.le two_pos hΔ_ge2]
    have hprod_gt : (X - X / Δ) ^ m < ((∏ i : Fin m, f i : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      let g : ℕ → ℝ := fun j ↦ if hj : j < m then (f ⟨j, hj⟩ : ℝ) else 0
      have hprod_eq : (∏ i : Fin m, (f i : ℝ)) = ∏ j ∈ range m, g j := by
        rw [← Fin.prod_univ_eq_prod_range g m]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [g, i.isLt]
      rw [hprod_eq]
      exact pow_lt_prod_range hY_pos (by omega) fun j hj ↦ by
        simp only [g, hj, ↓reduceDIte]
        exact hq_lo j (Finset.mem_range.mpr hj)
    have hbern : 1 - (m : ℝ) / Δ ≤ (1 - 1 / Δ) ^ m := by
      have hle : (-2 : ℝ) ≤ -(1 / Δ) := by
        have : 1 / Δ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith
      rw [show 1 - (m : ℝ) / Δ = 1 + (m : ℝ) * -(1 / Δ) by ring,
        show 1 - 1 / Δ = 1 + -(1 / Δ) by ring]
      exact one_add_mul_le_pow hle m
    have hXm_eq : (X - X / Δ) ^ m = ((2 ^ p : ℕ) : ℝ) * (1 - 1 / Δ) ^ m := by
      rw [show X - X / Δ = X * (1 - 1 / Δ) by ring, mul_pow, hX_pow]
    have hm_div_Δ : (m : ℝ) / Δ = 1 / (2 : ℝ) ^ B := by
      dsimp only [Δ, m]
      have hmne : (k p : ℝ) ≠ 0 := by exact_mod_cast (show k p ≠ 0 by omega)
      field_simp [hmne]
    have hpow_div : ((2 ^ p : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ B) =
        ((2 ^ p : ℕ) : ℝ) - (2 : ℝ) ^ (p - B) := by
      rw [mul_sub, mul_one, mul_one_div, Nat.cast_pow, Nat.cast_ofNat,
        div_eq_mul_inv, ← pow_sub₀ (2 : ℝ) (by norm_num) hB_le_p]
    have hlow_le : ((2 ^ p : ℕ) : ℝ) - (2 : ℝ) ^ (p - B) ≤ (X - X / Δ) ^ m := by
      rw [hXm_eq, ← hpow_div, ← hm_div_Δ]
      exact mul_le_mul_of_nonneg_left hbern (by positivity)
    linarith
  · rw [hS_prod]
    have hX_gt2 : (2 : ℝ) < X := by
      have h0p : (f ⟨0, by omega⟩).Prime := hq_p 0 (Finset.mem_range.mpr (by omega))
      have h0le : (f ⟨0, by omega⟩ : ℝ) ≤ X := hq_hi 0 (Finset.mem_range.mpr (by omega))
      have h0_ne2 : f ⟨0, by omega⟩ ≠ 2 := by
        intro h2
        have hm2' := Nat.ModEq.of_dvd (dvd_pow_self 2 (by omega))
          (hq_mod2B 0 (Finset.mem_range.mpr (by omega)))
        have hodd_b : Odd (bClass 0) := by
          dsimp only [bClass]; split_ifs
          · exact hbLow_odd 0
          · exact Nat.odd_iff.mpr (by omega)
        obtain ⟨r, hr⟩ := hodd_b
        change f ⟨0, by omega⟩ % 2 = bClass 0 % 2 at hm2'
        rw [h2] at hm2'; omega
      have h0_ge3 : (3 : ℝ) ≤ (f ⟨0, by omega⟩ : ℝ) := by
        have := h0p.two_le; exact_mod_cast (show 3 ≤ f ⟨0, by omega⟩ by omega)
      linarith
    have hX_pow : X ^ m = ((2 ^ p : ℕ) : ℝ) := by
      dsimp only [X, m]
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
        div_mul_cancel₀ _ (by exact_mod_cast (show k p ≠ 0 by omega) : (k p : ℝ) ≠ 0),
        Real.rpow_natCast]
      norm_cast
    have hi01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hf01_ne : f ⟨0, by omega⟩ ≠ f ⟨1, by omega⟩ := fun h ↦ hi01 (hf_inj h)
    obtain ⟨j₀, hj₀_le⟩ : ∃ j₀ : Fin m, (f j₀ : ℝ) ≤ X - 1 := by
      rcases lt_or_gt_of_ne hf01_ne with hlt | hgt
      · refine ⟨⟨0, by omega⟩, ?_⟩
        have h1 : (f ⟨0, by omega⟩ : ℝ) + 1 ≤ (f ⟨1, by omega⟩ : ℝ) := by
          exact_mod_cast (show f ⟨0, by omega⟩ + 1 ≤ f ⟨1, by omega⟩ by omega)
        linarith [hq_hi 1 (Finset.mem_range.mpr (by omega))]
      · refine ⟨⟨1, by omega⟩, ?_⟩
        have h1 : (f ⟨1, by omega⟩ : ℝ) + 1 ≤ (f ⟨0, by omega⟩ : ℝ) := by
          exact_mod_cast (show f ⟨1, by omega⟩ + 1 ≤ f ⟨0, by omega⟩ by omega)
        linarith [hq_hi 0 (Finset.mem_range.mpr (by omega))]
    have hprod_lt : ((∏ i : Fin m, f i : ℕ) : ℝ) < ((2 ^ p - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_prod, ← Finset.mul_prod_erase Finset.univ (fun i ↦ (f i : ℝ)) (Finset.mem_univ j₀)]
      have hrest_le : ∏ i ∈ Finset.univ.erase j₀, (f i : ℝ) ≤ X ^ (m - 1) := by
        have hgen : ∀ s : Finset (Fin m), ∏ i ∈ s, (f i : ℝ) ≤ X ^ s.card := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert x t hx ih =>
            rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, pow_succ']
            exact mul_le_mul (hq_hi x.val (Finset.mem_range.mpr x.isLt)) ih
              (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg (f i)) (by linarith)
        have h1 := hgen (Finset.univ.erase j₀)
        rwa [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin] at h1
      have hmul : (f j₀ : ℝ) * ∏ i ∈ Finset.univ.erase j₀, (f i : ℝ) ≤ (X - 1) * X ^ (m - 1) :=
        mul_le_mul hj₀_le hrest_le (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg (f i)) (by linarith)
      have hXm1_gt1 : (1 : ℝ) < X ^ (m - 1) := by
        calc (1 : ℝ) < X ^ 1 := by simpa using lt_trans one_lt_two hX_gt2
          _ ≤ X ^ (m - 1) := pow_le_pow_right₀ (by linarith) (by omega)
      have hX_split : X * X ^ (m - 1) = ((2 ^ p : ℕ) : ℝ) := by
        rw [← pow_succ', show m - 1 + 1 = m by omega, hX_pow]
      have hge1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
      rw [Nat.cast_sub hge1, Nat.cast_one]
      nlinarith
    exact_mod_cast hprod_lt

private lemma card_biUnion_range_le {f : ℕ → Finset ℕ} {p : ℕ}
    (hf : ∀ j < p, (f j).card ≤ j) :
    ((Finset.range p).biUnion f).card ≤ p * (p - 1) := by
  calc ((Finset.range p).biUnion f).card
      ≤ ∑ j ∈ Finset.range p, (f j).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range p, j := Finset.sum_le_sum fun j hj ↦ hf j (Finset.mem_range.mp hj)
    _ ≤ ∑ _j ∈ Finset.range p, (p - 1) := Finset.sum_le_sum fun j hj ↦ by
        have := Finset.mem_range.mp hj; omega
    _ = p * (p - 1) := by simp [Finset.sum_const, smul_eq_mul]

private def buildFreshSeq (P : ℕ → Finset ℕ → Finset ℕ → Prop)
    (hstep : ∀ p (forb : Finset ℕ), forb.card ≤ p * (p - 1) →
      ∃ T : Finset ℕ, P p forb T ∧ T.card ≤ p) :
    (p : ℕ) → { T : Finset ℕ // T.card ≤ p }
  | p =>
    let forb : Finset ℕ := (Finset.range p).biUnion fun j ↦
      if h : j < p then (buildFreshSeq P hstep j).1 else ∅
    have hcard : forb.card ≤ p * (p - 1) :=
      card_biUnion_range_le fun j hj ↦ by simp only [hj, ↓reduceDIte]; exact (buildFreshSeq P hstep j).2
    ⟨Classical.choose (hstep p forb hcard), (Classical.choose_spec (hstep p forb hcard)).2⟩
  termination_by p => p

private lemma buildFreshSeq_spec (P : ℕ → Finset ℕ → Finset ℕ → Prop)
    (hstep : ∀ p (forb : Finset ℕ), forb.card ≤ p * (p - 1) →
      ∃ T : Finset ℕ, P p forb T ∧ T.card ≤ p) (p : ℕ) :
    P p ((Finset.range p).biUnion fun j ↦ (buildFreshSeq P hstep j).1)
      (buildFreshSeq P hstep p).1 := by
  have hforb_eq : ((Finset.range p).biUnion fun j ↦
      if h : j < p then (buildFreshSeq P hstep j).1 else ∅) =
      (Finset.range p).biUnion fun j ↦ (buildFreshSeq P hstep j).1 := by
    refine Finset.biUnion_congr rfl fun j hj ↦ ?_
    simp [Finset.mem_range.mp hj]
  conv_rhs => unfold buildFreshSeq
  dsimp only
  have hspec := (Classical.choose_spec (hstep p
    ((Finset.range p).biUnion fun j ↦ if h : j < p then (buildFreshSeq P hstep j).1 else ∅)
    (card_biUnion_range_le fun j hj ↦ by
      simp only [hj, ↓reduceDIte]; exact (buildFreshSeq P hstep j).2))).1
  exact (congrArg (fun s ↦ P p s _) hforb_eq).mp hspec

/-- **Theorem 1, a growing number of factors.** Let `k p = max 2 ⌊log p⌋₊`.
For each sufficiently large prime `p` the set `S p` consists of `k p` primes congruent
to one modulo `2p`. Its product lies strictly below `2^p - 1` and agrees with it in the
first and last `⌊α₀ * p / k p⌋₊` binary digits. The sets at distinct eligible indices
are disjoint and their products are coprime. -/
theorem linear_bit_variable_omega_realization :
    let k : ℕ → ℕ := fun p ↦ max 2 ⌊Real.log (p : ℝ)⌋₊
    ∃ (α₀ : ℝ) (P₀ : ℕ) (S : ℕ → Finset ℕ), 0 < α₀ ∧ 10 ≤ P₀ ∧
      (∀ p : ℕ, P₀ ≤ p → p.Prime →
        let B : ℕ := ⌊α₀ * (p : ℝ) / (k p : ℝ)⌋₊
        let T : ℕ := ⌊α₀ * (p : ℝ) / (k p : ℝ)⌋₊
        5 ≤ B ∧ 1 ≤ T ∧
        (S p).card = k p ∧
        (∀ q ∈ S p, q.Prime ∧ q % (2 * p) = 1) ∧
        (∏ q ∈ S p, q) % (2 ^ B) = 2 ^ B - 1 ∧
        ((2 ^ p : ℕ) : ℝ) - (2 : ℝ) ^ (p - T) < ((∏ q ∈ S p, q : ℕ) : ℝ) ∧
        ∏ q ∈ S p, q < 2 ^ p - 1) ∧
      (∀ p₁ p₂ : ℕ, P₀ ≤ p₁ → P₀ ≤ p₂ → p₁.Prime → p₂.Prime → p₁ ≠ p₂ →
        Disjoint (S p₁) (S p₂) ∧ Nat.Coprime (∏ q ∈ S p₁, q) (∏ q ∈ S p₂, q)) := by
  classical
  intro k
  obtain ⟨α₀, P₁, hα₀, _, hP₁, hsup_all⟩ := linear_bit_prime_supply k 2 (by norm_num) 10
    (fun p _ ↦ le_max_left 2 _)
    (fun p hp10 ↦ by
      have hp10R : (10 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp10
      have he2_lt : Real.exp 2 < (10 : ℝ) := by
        have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        have hlt := Real.exp_one_lt_d9
        have hpos := Real.exp_pos 1
        rw [h1]; nlinarith
      have hlog : (2 : ℝ) ≤ Real.log (p : ℝ) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) (le_trans he2_lt.le hp10R)
      have hfl : (⌊Real.log (p : ℝ)⌋₊ : ℝ) ≤ Real.log (p : ℝ) := Nat.floor_le (by linarith)
      dsimp only [k]; rw [Nat.cast_max]; exact max_le (by norm_num; linarith) (by linarith))
  set P₀ : ℕ := max P₁ 10
  have hP₀10 : 10 ≤ P₀ := le_max_right P₁ 10
  have hk_lt_p : ∀ n : ℕ, 10 ≤ n → k n < n := fun n hn ↦ by
    have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_lt : Real.log (n : ℝ) < (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (n : ℝ))]
    have hfl : ⌊Real.log (n : ℝ)⌋₊ < n := by
      have h1 : (⌊Real.log (n : ℝ)⌋₊ : ℝ) ≤ Real.log (n : ℝ) :=
        Nat.floor_le (Real.log_nonneg (by linarith))
      exact_mod_cast (h1.trans_lt hlog_lt)
    dsimp only [k]; omega
  let Good (p : ℕ) (forb : Finset ℕ) (Tset : Finset ℕ) : Prop :=
    if P₀ ≤ p ∧ p.Prime then
      let B : ℕ := ⌊α₀ * (p : ℝ) / (k p : ℝ)⌋₊
      Tset.card = k p ∧ Disjoint Tset forb ∧
      (∀ q ∈ Tset, q.Prime ∧ q % (2 * p) = 1) ∧
      (∏ q ∈ Tset, q) % (2 ^ B) = 2 ^ B - 1 ∧
      ((2 ^ p : ℕ) : ℝ) - (2 : ℝ) ^ (p - B) < ((∏ q ∈ Tset, q : ℕ) : ℝ) ∧
      ∏ q ∈ Tset, q < 2 ^ p - 1
    else Tset = ∅
  have hgood_step : ∀ (p : ℕ) (forb : Finset ℕ), forb.card ≤ p * (p - 1) →
      ∃ Tset, Good p forb Tset ∧ Tset.card ≤ p := by
    intro p forb hforb_le
    by_cases hcond : P₀ ≤ p ∧ p.Prime
    · obtain ⟨hpP, hp⟩ := hcond
      have hpP₁ : P₁ ≤ p := le_trans (le_max_left P₁ 10) hpP
      have hp10 : 10 ≤ p := le_trans hP₀10 hpP
      have hforb : forb.card < p ^ 2 := by
        have hlt : p * (p - 1) < p * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        rw [sq]; omega
      obtain ⟨hB5, _, hB_le_p, h8k_lt, hsup⟩ := hsup_all p hpP₁ hp
      obtain ⟨Tset, h1, h2, h3, h4, h5, h6⟩ :=
        variable_omega_step (k := k) hp hp10 (le_max_left 2 ⌊Real.log (p : ℝ)⌋₊)
          hB5 hB_le_p h8k_lt hsup forb hforb
      refine ⟨Tset, ?_, h1.le.trans (hk_lt_p p hp10).le⟩
      simp only [Good, hpP, hp, and_self, ↓reduceIte]
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    · exact ⟨∅, by simp only [Good, hcond, ↓reduceIte], Nat.zero_le p⟩
  let S : ℕ → Finset ℕ := fun p ↦ (buildFreshSeq Good hgood_step p).1
  have hS_good : ∀ p : ℕ, Good p ((Finset.range p).biUnion S) (S p) :=
    fun p ↦ buildFreshSeq_spec Good hgood_step p
  refine ⟨α₀, P₀, S, hα₀, hP₀10, fun p hpP hp ↦ ?_, fun p₁ p₂ hp₁P hp₂P hp₁ hp₂ hne ↦ ?_⟩
  · have hg := hS_good p
    simp only [Good, hpP, hp, and_self, ↓reduceIte] at hg
    obtain ⟨hB5, hB1, _, _, _⟩ := hsup_all p (le_trans (le_max_left P₁ 10) hpP) hp
    exact ⟨hB5, hB1, hg.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2⟩
  · have hdisj_lt : ∀ {u v : ℕ}, P₀ ≤ u → P₀ ≤ v → u.Prime → v.Prime → u < v →
        Disjoint (S u) (S v) := fun {u v} _ hvP _ hv huv ↦ by
      have hg := hS_good v
      simp only [Good, hvP, hv, and_self, ↓reduceIte] at hg
      have hsub : S u ⊆ (Finset.range v).biUnion fun j ↦ S j :=
        Finset.subset_biUnion_of_mem S (Finset.mem_range.mpr huv)
      exact (hg.2.1.mono_right hsub).symm
    have hdisj : Disjoint (S p₁) (S p₂) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hdisj_lt hp₁P hp₂P hp₁ hp₂ hlt
      · exact (hdisj_lt hp₂P hp₁P hp₂ hp₁ hgt).symm
    have hg₁ := hS_good p₁
    have hg₂ := hS_good p₂
    simp only [Good, hp₁P, hp₁, hp₂P, hp₂, and_self, ↓reduceIte] at hg₁ hg₂
    refine ⟨hdisj, ?_⟩
    refine Nat.Coprime.prod_left fun q₁ hq₁ ↦ Nat.Coprime.prod_right fun q₂ hq₂ ↦ ?_
    exact (Nat.coprime_primes (hg₁.2.2.1 q₁ hq₁).1 (hg₂.2.2.1 q₂ hq₂).1).mpr fun heq ↦
      Finset.disjoint_left.mp hdisj hq₁ (heq ▸ hq₂)

end MersennePrimes.LinearBitRealization
