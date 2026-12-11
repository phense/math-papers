module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Harmonic.Defs
public import RobinLagariasDivisorBounds.CertArith

/-!
# Verified Small-$n$ Kernel Certificate for Lagarias's Inequality ($2 \le n \le 5040$)

Uses pure-`Nat` $O(\sqrt{n})$ divisor sums (`sigma1Fast`), $10^{12}$-scaled harmonic partial sums,
and `expLb1T` / `logFracLb1T` via divide-and-conquer `runRange` and `decide +kernel` to prove
$$\sigma(n) < H_n + e^{H_n} \log H_n \qquad \text{for all } 2 \le n \le 5040$$
unconditionally using only standard Lean axioms.
-/

open Finset Real
open scoped ArithmeticFunction

public section

namespace MathPapers.RobinLagariasDivisorBounds

def lagStep (n hLb : ℕ) : Option ℕ :=
  let hLb' := hLb + scale1T / n
  let sig := sigma1Fast n
  let eLb := expLb1T hLb'
  let lhLb := logFracLb1T hLb' scale1T 5
  if scale1T ≤ hLb' && scale1T * sig < hLb' + (eLb * lhLb) / scale1T then
    some hLb'
  else none

private def LagInv (n hLb : ℕ) : Prop :=
  (hLb : ℝ) / (scale1T : ℝ) ≤ (harmonic (n - 1) : ℝ) ∧
  ∀ k : ℕ, 2 ≤ k → k < n →
    ((ArithmeticFunction.sigma 1 k : ℕ) : ℝ) <
      (harmonic k : ℝ) + Real.exp (harmonic k : ℝ) * Real.log (harmonic k : ℝ)

private lemma lagStep_sound :
    ∀ n hLb out, 2 ≤ n → n ≤ 5040 → LagInv n hLb → lagStep n hLb = some out →
      LagInv (n + 1) out := by
  intro n hLb out hn2 _ hinv hres
  rcases hinv with ⟨hhLb, hprev⟩
  unfold lagStep at hres
  dsimp only at hres
  set hLb' := hLb + scale1T / n
  set sig := sigma1Fast n
  set eLb := expLb1T hLb'
  set lhLb := logFracLb1T hLb' scale1T 5
  by_cases hcond : (decide (scale1T ≤ hLb') && decide (scale1T * sig < hLb' + (eLb * lhLb) / scale1T)) = true
  · rw [ite_eq_left hcond, Option.some.injEq] at hres
    subst hres
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨h1T_le, hgap⟩
    have hs_pos : (0 : ℝ) < (scale1T : ℝ) := by norm_num [scale1T]
    have hs_nat : 0 < scale1T := scale1T_pos
    have hn_pos : 0 < n := by omega
    have hn_succ_sub : n - 1 + 1 = n := by omega
    have hh_succ : (harmonic n : ℝ) = (harmonic (n - 1) : ℝ) + 1 / (n : ℝ) := by
      conv_lhs => rw [← hn_succ_sub, harmonic_succ, hn_succ_sub]
      push_cast
      rw [one_div]
    have hhLb'_le : (hLb' : ℝ) / (scale1T : ℝ) ≤ (harmonic n : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right (nat_div_cast_le scale1T n hn_pos) hs_pos.le
      have h1n : ((scale1T / n : ℕ) : ℝ) / (scale1T : ℝ) ≤ 1 / (n : ℝ) := by
        refine hdiv.trans_eq ?_
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
        field_simp [hs_pos.ne', hn0]
      dsimp [hLb']
      rw [Nat.cast_add, add_div, hh_succ]
      linarith
    have heLb_le : (eLb : ℝ) / (scale1T : ℝ) ≤ Real.exp (harmonic n : ℝ) :=
      (expLb1T_le hLb').trans (Real.exp_le_exp.mpr hhLb'_le)
    have hh1 : (1 : ℝ) ≤ (hLb' : ℝ) / (scale1T : ℝ) := by
      rw [le_div_iff₀ hs_pos, one_mul]; exact_mod_cast h1T_le
    have hlh_le : (lhLb : ℝ) / (scale1T : ℝ) ≤ Real.log (harmonic n : ℝ) :=
      (logFracLb1T_le hs_nat h1T_le (K := 5)).trans (Real.log_le_log (by linarith) hhLb'_le)
    have hlh_pos : 0 ≤ (lhLb : ℝ) / (scale1T : ℝ) := by positivity
    have hprod_le : ((eLb * lhLb / scale1T : ℕ) : ℝ) / (scale1T : ℝ) ≤
        Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) := by
      have h1 := div_le_div_of_nonneg_right (nat_div_cast_le (eLb * lhLb) scale1T hs_nat) hs_pos.le
      have h2 : (((eLb * lhLb : ℕ) : ℝ) / (scale1T : ℝ)) / (scale1T : ℝ) =
          ((eLb : ℝ) / (scale1T : ℝ)) * ((lhLb : ℝ) / (scale1T : ℝ)) := by
        push_cast; ring
      have h3 := mul_le_mul heLb_le hlh_le hlh_pos (Real.exp_pos _).le
      exact h1.trans (h2.trans_le h3)
    have hgap_r : ((sig : ℕ) : ℝ) <
        (hLb' : ℝ) / (scale1T : ℝ) + ((eLb * lhLb / scale1T : ℕ) : ℝ) / (scale1T : ℝ) := by
      have hnat : (sig : ℝ) * (scale1T : ℝ) < (hLb' : ℝ) + ((eLb * lhLb / scale1T : ℕ) : ℝ) := by
        exact_mod_cast (by simpa [mul_comm] using hgap)
      rw [← add_div, lt_div_iff₀ hs_pos]
      exact hnat
    have hsig_n : ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) <
        (harmonic n : ℝ) + Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) := by
      have hsig_eq : sigma1Fast n = ArithmeticFunction.sigma 1 n := sigma1Fast_eq_sigma_one (by omega)
      have : (sig : ℝ) = ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) := by
        dsimp [sig]; exact_mod_cast hsig_eq
      linarith
    refine ⟨by simpa [Nat.add_sub_cancel] using hhLb'_le, fun k hk2 hklt ↦ ?_⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hklt) with hlt | rfl
    · exact hprev k hk2 hlt
    · exact hsig_n
  · rw [ite_eq_right hcond] at hres; simp at hres

private theorem lagChunk1_ok :
    runRange lagStep 1000 10 2 scale1T = some 7485470860122 := by decide +kernel
private theorem lagChunk2_ok :
    runRange lagStep 2000 10 1001 7485470860122 = some 8178368102714 := by decide +kernel
private theorem lagChunk3_ok :
    runRange lagStep 3000 10 2001 8178368102714 = some 8583749888583 := by decide +kernel
private theorem lagChunk4_ok :
    runRange lagStep 4000 10 3001 8583749888583 = some 8871390297926 := by decide +kernel
private theorem lagChunk5_ok :
    runRange lagStep 5040 11 4001 8871390297926 = some 9102476226669 := by decide +kernel

/-- **Lagarias small-$n$ certificate (unconditional)**: every integer `2 ≤ n ≤ 5040` satisfies
`σ(n) < H_n + e^{H_n} log H_n`. -/
theorem sigma_lt_lagarias_of_Icc_2_5040 {n : ℕ} (h1 : 2 ≤ n) (h2 : n ≤ 5040) :
    ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) <
      (harmonic n : ℝ) + Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) := by
  have h0 : LagInv 2 scale1T := by
    refine ⟨?_, fun k hk1 hk2 ↦ by omega⟩
    norm_num [scale1T]
  have h_c1 := runRange_sound LagInv (fun m st out hm1 hm2 ↦ lagStep_sound m st out hm1 (by omega))
    10 2 scale1T 7485470860122 le_rfl (by omega) h0 lagChunk1_ok
  rw [show min (1000 + 1) (2 + 2 ^ 10) = 1001 by decide] at h_c1
  have h_c2 := runRange_sound LagInv (fun m st out hm1 hm2 ↦ lagStep_sound m st out (by omega) (by omega))
    10 1001 7485470860122 8178368102714 le_rfl (by omega) h_c1 lagChunk2_ok
  rw [show min (2000 + 1) (1001 + 2 ^ 10) = 2001 by decide] at h_c2
  have h_c3 := runRange_sound LagInv (fun m st out hm1 hm2 ↦ lagStep_sound m st out (by omega) (by omega))
    10 2001 8178368102714 8583749888583 le_rfl (by omega) h_c2 lagChunk3_ok
  rw [show min (3000 + 1) (2001 + 2 ^ 10) = 3001 by decide] at h_c3
  have h_c4 := runRange_sound LagInv (fun m st out hm1 hm2 ↦ lagStep_sound m st out (by omega) (by omega))
    10 3001 8583749888583 8871390297926 le_rfl (by omega) h_c3 lagChunk4_ok
  rw [show min (4000 + 1) (3001 + 2 ^ 10) = 4001 by decide] at h_c4
  have h_c5 := runRange_sound LagInv (fun m st out hm1 hm2 ↦ lagStep_sound m st out (by omega) hm2)
    11 4001 8871390297926 9102476226669 le_rfl (by omega) h_c4 lagChunk5_ok
  rw [show min (5040 + 1) (4001 + 2 ^ 11) = 5041 by decide] at h_c5
  exact h_c5.2 n h1 (by omega)

end MathPapers.RobinLagariasDivisorBounds
