-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.SecondMoment
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.NumberTheory.Farey.MoebiusDilation
import Mathlib.Tactic

/-!
# Recovering Mertens sums from the first Fourier coefficient

Adapted from Peter Hense [1, Theorem 3.2]. See
https://github.com/phense/published-papers/blob/4db1a80729ee85951ea8ab1a1013e68970f2a22b/mathematics/number-theory/mertens-farey-li/lean/MertensFareyLi/FareyFranelLandau.lean
-/

open Filter MeasureTheory
open scoped Asymptotics ArithmeticFunction ArithmeticFunction.Moebius ComplexConjugate Topology
open PaperLib.ArithmeticFunction

public section

namespace FareyFourthMoment.SecondMoment

private lemma sum_Icc_exp_two_pi_I_div_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
      if n = 1 then 1 else 0 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hrewrite : ∑ k ∈ Finset.Icc 1 n,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
      ∑ k ∈ Finset.range n, ζ ^ k := by
    have hshift : ∑ k ∈ Finset.Icc 1 n, ζ ^ k = ∑ k ∈ Finset.range n, ζ ^ k := by
      have hn_pow : ζ ^ n = 1 := by
        dsimp [ζ]
        rw [← Complex.exp_nat_mul]
        have harg : (n : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) = 2 * Real.pi * Complex.I := by
          field_simp [hnC]
        rw [harg, Complex.exp_two_pi_mul_I]
      have hIcc_ins : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      have hrange_ins : Finset.range n = insert 0 (Finset.Ico 1 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have h1 : ∑ k ∈ Finset.Icc 1 n, ζ ^ k = (∑ k ∈ Finset.Ico 1 n, ζ ^ k) + ζ ^ n := by
        rw [hIcc_ins, Finset.sum_insert (by simp), add_comm]
      have h2 : ∑ k ∈ Finset.range n, ζ ^ k = ζ ^ 0 + ∑ k ∈ Finset.Ico 1 n, ζ ^ k := by
        rw [hrange_ins, Finset.sum_insert (by simp)]
      rw [h1, h2, hn_pow, pow_zero, add_comm]
    rw [← hshift]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  rw [hrewrite]
  by_cases hn1 : n = 1
  · subst hn1; simp
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have hargL : 2 * Real.pi * Complex.I / (n : ℂ) =
          ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hargR : (m : ℂ) * (2 * Real.pi * Complex.I) =
          ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have him := congrArg Complex.im (hargL.symm.trans (hm.trans hargR))
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have h2n : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, add_zero, mul_one] at him
      have hm_eq : (m : ℝ) = 1 / (n : ℝ) := by
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity [Real.pi_pos]
        field_simp [hnR.ne', hpi] at him ⊢
        linarith
      have hlt : (0 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 1 := by
        rw [hm_eq]; exact ⟨by positivity, (div_lt_one hnR).mpr (by linarith)⟩
      have hm0 : (0 : ℤ) < m := by exact_mod_cast hlt.1
      have hm1 : m < (1 : ℤ) := by exact_mod_cast hlt.2
      omega
    simp only [hn1, ↓reduceIte]
    rw [geom_sum_eq hζ_ne]
    have hn_pow : ζ ^ n = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (n : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) = 2 * Real.pi * Complex.I := by
        field_simp [hnC]
      rw [harg, Complex.exp_two_pi_mul_I]
    rw [hn_pow, sub_self, zero_div]

/-- **Ramanujan sum**: `∑_{1 ≤ a ≤ q, gcd(a,q)=1} exp(2πi a / q) = μ(q)` for `q ≥ 1`. -/
theorem sum_exp_two_pi_I_coprime_div_eq_moebius {q : ℕ} (hq : 1 ≤ q) :
    ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (q : ℂ)) = (μ q : ℂ) := by
  let c : ℕ → ℂ := fun d ↦
    ∑ a ∈ (Finset.Icc 1 d).filter (fun a ↦ Nat.Coprime a d),
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (d : ℂ))
  let G : ℕ → ℂ := fun n ↦
    ∑ k ∈ Finset.Icc 1 n, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))
  have hcG : ∀ n : ℕ, 1 ≤ n → G n = ∑ d ∈ n.divisors, c d := fun n hn ↦ by
    have hdiv_part : ∀ k ∈ Finset.Icc 1 n, ∃ d ∈ n.divisors,
        ∃ a ∈ (Finset.Icc 1 d).filter (fun a ↦ Nat.Coprime a d),
          k = (n / d) * a := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
      let g := Nat.gcd k n
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k hn
      let d := n / g
      let a := k / g
      have hd_dvd : d ∣ n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k n)
      have hd_pos : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right k n)) hg_pos
      have ha_pos : 1 ≤ a := Nat.div_pos (Nat.le_of_dvd hk1 (Nat.gcd_dvd_left k n)) hg_pos
      have ha_le : a ≤ d := Nat.div_le_div_right hk_le
      have hcop : Nat.Coprime a d := Nat.coprime_div_gcd_div_gcd hg_pos
      have hnd : n / d = g :=
        Nat.div_eq_of_eq_mul_right hd_pos (Nat.div_mul_cancel (Nat.gcd_dvd_right k n)).symm
      refine ⟨d, Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩, a,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, hcop⟩, ?_⟩
      rw [hnd]
      exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left k n)).symm
    symm
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun p ↦ (n / p.1) * p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun k hk ↦ ?_) fun p hp ↦ ?_
    · simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      have hd_dvd : p.1 ∣ n := hp.1.1
      have hd_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hd_dvd hn
      have hnd_pos : 0 < n / p.1 := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) hd_pos
      refine ⟨Nat.mul_pos hnd_pos hp.2.1.1, ?_⟩
      calc (n / p.1) * p.2 ≤ (n / p.1) * p.1 := Nat.mul_le_mul_left _ hp.2.1.2
        _ = n := Nat.div_mul_cancel hd_dvd
    · simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter,
        Finset.mem_Icc] at hp₁ hp₂
      have hd₁ : p₁.1 ∣ n := hp₁.1.1
      have hd₂ : p₂.1 ∣ n := hp₂.1.1
      have hcop₁ : Nat.Coprime p₁.2 p₁.1 := hp₁.2.2
      have hcop₂ : Nat.Coprime p₂.2 p₂.1 := hp₂.2.2
      have hgcd₁' : Nat.gcd ((n / p₁.1) * p₁.2) n = n / p₁.1 := by
        conv_lhs => rhs; rw [← Nat.div_mul_cancel hd₁]
        rw [Nat.gcd_mul_left, hcop₁, mul_one]
      have hgcd₂' : Nat.gcd ((n / p₂.1) * p₂.2) n = n / p₂.1 := by
        conv_lhs => rhs; rw [← Nat.div_mul_cancel hd₂]
        rw [Nat.gcd_mul_left, hcop₂, mul_one]
      have heq' : (n / p₁.1) * p₁.2 = (n / p₂.1) * p₂.2 := heq
      have hg_eq : n / p₁.1 = n / p₂.1 := by rw [← hgcd₁', ← hgcd₂', heq']
      have hp1_eq : p₁.1 = p₂.1 := by
        have hp1_mul : (n / p₁.1) * p₁.1 = (n / p₂.1) * p₂.1 := by
          rw [Nat.div_mul_cancel hd₁, Nat.div_mul_cancel hd₂]
        rw [hg_eq] at hp1_mul
        have hpos : 0 < n / p₂.1 := Nat.div_pos (Nat.le_of_dvd hn hd₂)
          (Nat.pos_of_dvd_of_pos hd₂ hn)
        exact Nat.eq_of_mul_eq_mul_left hpos hp1_mul
      have hpos : 0 < n / p₁.1 := Nat.div_pos (Nat.le_of_dvd hn hd₁)
        (Nat.pos_of_dvd_of_pos hd₁ hn)
      have hp2_eq : p₁.2 = p₂.2 :=
        Nat.eq_of_mul_eq_mul_left hpos (by rw [← hp1_eq] at heq'; exact heq')
      exact Sigma.ext hp1_eq (heq_of_eq hp2_eq)
    · rcases hdiv_part k hk with ⟨d, hd, a, ha, rfl⟩
      exact ⟨⟨d, a⟩, Finset.mem_sigma.mpr ⟨hd, ha⟩, rfl⟩
    · simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      have hd_dvd : p.1 ∣ n := hp.1.1
      have hnd_ne : ((n / p.1 : ℕ) : ℂ) ≠ 0 := by
        have hd_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hd_dvd hn
        exact Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hn hd_dvd) hd_pos).ne'
      have hn_eq : (n : ℂ) = ((n / p.1 : ℕ) : ℂ) * (p.1 : ℂ) := by
        exact_mod_cast (Nat.div_mul_cancel hd_dvd).symm
      congr 1
      rw [hn_eq, Nat.cast_mul]
      field_simp [hnd_ne]
  have hinv := _root_.ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp
    (fun n hn ↦ (hcG n hn).symm) q hq
  change c q = (μ q : ℂ)
  rw [← hinv]
  have hsingle : ∑ x ∈ q.divisorsAntidiagonal, (μ x.1 : ℂ) * G x.2 = (μ q : ℂ) * G 1 := by
    refine Finset.sum_eq_single (q, 1) (fun x hx hne ↦ ?_) (fun hnot ↦ ?_)
    · have hx_eq := Nat.mem_divisorsAntidiagonal.mp hx
      have hx2_ne1 : x.2 ≠ 1 := by
        intro h1
        apply hne
        ext
        · simpa [h1] using hx_eq.1
        · exact h1
      have hx2_pos : 1 ≤ x.2 := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, mul_zero] at hx_eq; omega
      dsimp only [G]
      rw [sum_Icc_exp_two_pi_I_div_eq hx2_pos]
      simp [hx2_ne1]
    · exfalso; apply hnot
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one q, by omega⟩
  have hG1 : G 1 = 1 := by
    dsimp only [G]
    rw [sum_Icc_exp_two_pi_I_div_eq le_rfl]
    simp
  rw [hsingle, hG1, mul_one]

/-- **Exponential sum over the Farey points `(0, 1]`**:
`∑_{j=1}^{A_N} exp(2πi r_j) = M(N)`. -/
theorem sum_exp_two_pi_I_fareyElem_eq_mertens {N : ℕ} (hN : 1 ≤ N) :
    ∑ j ∈ Finset.Icc 1 (Rat.fareyCard N),
        Complex.exp (2 * Real.pi * Complex.I * (Rat.fareyElem N j : ℂ)) =
      (mertens (N : ℝ) : ℂ) := by
  let A : ℕ := Rat.fareyCard N
  have hsum1 : ∑ j ∈ Finset.Icc 1 A,
        Complex.exp (2 * Real.pi * Complex.I * (Rat.fareyElem N j : ℂ)) =
      ∑ r ∈ Rat.fareyFinset N \ {0}, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) := by
    refine Finset.sum_nbij (fun j ↦ Rat.fareyElem N j) (fun j hj ↦ ?_)
      (fun a ha b hb hab ↦ ?_) (fun r hr ↦ ?_) fun _ _ ↦ rfl
    · simp only [Finset.mem_Icc] at hj
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨Rat.fareyElem_mem_fareyFinset hN hj.2, ?_⟩
      rw [← Rat.fareyElem_zero N]
      exact ((Rat.strictMonoOn_fareyElem hN) (by simp) hj.2 hj.1).ne'
    · exact (Rat.strictMonoOn_fareyElem hN).injOn (Finset.mem_Icc.mp ha).2
        (Finset.mem_Icc.mp hb).2 hab
    · simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_singleton] at hr
      rcases List.mem_iff_getElem.mp (Rat.mem_fareyList.mpr hr.1) with ⟨k, hk_lt, rfl⟩
      have hk_le : k ≤ A := by
        have hlen := Rat.length_fareyList_eq_add_one hN
        omega
      have hk_elem : (Rat.fareyList N)[k] = Rat.fareyElem N k := by
        have hsome := Rat.getElem?_fareyList_eq_some_fareyElem hk_lt
        rw [List.getElem?_eq_getElem hk_lt] at hsome
        exact Option.some.inj hsome
      have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        subst hk0
        exact hr.2 (by rw [hk_elem, Rat.fareyElem_zero])
      exact ⟨k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hk1, hk_le⟩), hk_elem.symm⟩
  let S := (Finset.Icc 1 N).sigma fun q ↦ (Finset.Icc 1 q).filter fun a ↦ Nat.Coprime a q
  have hsum2 : ∑ r ∈ Rat.fareyFinset N \ {0}, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) =
      ∑ p ∈ S, Complex.exp (2 * Real.pi * Complex.I * ((p.2 : ℂ) / (p.1 : ℂ))) := by
    symm
    refine Finset.sum_nbij (fun p ↦ (p.2 : ℚ) / (p.1 : ℚ)) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun r hr ↦ ?_) fun p _ ↦ ?_
    · simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hp
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Rat.mem_fareyFinset]
      have hp1_pos : (0 : ℚ) < p.1 := by exact_mod_cast hp.1.1
      have hp2_pos : (0 : ℚ) < p.2 := by exact_mod_cast hp.2.1.1
      have hdiv_pos : (0 : ℚ) < (p.2 : ℚ) / (p.1 : ℚ) := div_pos hp2_pos hp1_pos
      have hdiv_le : (p.2 : ℚ) / (p.1 : ℚ) ≤ 1 :=
        (div_le_one hp1_pos).mpr (by exact_mod_cast hp.2.1.2)
      have hden_le : ((p.2 : ℚ) / (p.1 : ℚ)).den ≤ p.1 := by
        have hq := ((p.2 : ℚ) / (p.1 : ℚ)).num_div_den
        have hmul : (((p.2 : ℚ) / (p.1 : ℚ)).num : ℤ) * (p.1 : ℤ) =
            (p.2 : ℤ) * (((p.2 : ℚ) / (p.1 : ℚ)).den : ℤ) := by
          have hden_ne : ((((p.2 : ℚ) / (p.1 : ℚ)).den : ℚ)) ≠ 0 :=
            Nat.cast_ne_zero.mpr ((p.2 : ℚ) / (p.1 : ℚ)).pos.ne'
          have hp1_ne : (p.1 : ℚ) ≠ 0 := hp1_pos.ne'
          have h2 : (((p.2 : ℚ) / (p.1 : ℚ)).num : ℚ) * (p.1 : ℚ) =
              (p.2 : ℚ) * (((p.2 : ℚ) / (p.1 : ℚ)).den : ℚ) := by
            calc (((p.2 : ℚ) / (p.1 : ℚ)).num : ℚ) * (p.1 : ℚ)
                = (((p.2 : ℚ) / (p.1 : ℚ)).num : ℚ) / (((p.2 : ℚ) / (p.1 : ℚ)).den : ℚ) *
                    (((p.2 : ℚ) / (p.1 : ℚ)).den : ℚ) * (p.1 : ℚ) := by
                  field_simp [hden_ne]
              _ = ((p.2 : ℚ) / (p.1 : ℚ)) * (((p.2 : ℚ) / (p.1 : ℚ)).den : ℚ) * (p.1 : ℚ) := by
                  rw [hq]
              _ = (p.2 : ℚ) * (((p.2 : ℚ) / (p.1 : ℚ)).den : ℚ) := by
                  field_simp [hp1_ne]
          exact_mod_cast h2
        have hdvd : ((p.2 : ℚ) / (p.1 : ℚ)).den ∣ p.1 := by
          have hred := ((p.2 : ℚ) / (p.1 : ℚ)).reduced
          have hmulZ : ((p.2 : ℚ) / (p.1 : ℚ)).den ∣
              ((p.2 : ℚ) / (p.1 : ℚ)).num.natAbs * p.1 := by
            have hmulN : ((p.2 : ℚ) / (p.1 : ℚ)).num.natAbs * p.1 =
                ((p.2 : ℚ) / (p.1 : ℚ)).den * p.2 := by
              have hnum_pos : 0 < ((p.2 : ℚ) / (p.1 : ℚ)).num := Rat.num_pos.mpr hdiv_pos
              zify [Int.natAbs_of_nonneg hnum_pos.le]
              linarith [hmul]
            exact ⟨p.2, hmulN⟩
          exact hred.symm.dvd_of_dvd_mul_left hmulZ
        exact Nat.le_of_dvd hp.1.1 hdvd
      exact ⟨⟨⟨hdiv_pos.le, hdiv_le⟩, hden_le.trans hp.1.2⟩, hdiv_pos.ne'⟩
    · simp only [S, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc,
        Finset.mem_filter] at hp₁ hp₂
      have hp1_pos : (0 : ℚ) < p₁.1 := by exact_mod_cast hp₁.1.1
      have hp2_pos : (0 : ℚ) < p₂.1 := by exact_mod_cast hp₂.1.1
      have heqN : p₁.2 * p₂.1 = p₂.2 * p₁.1 := by
        have heqQ : (p₁.2 : ℚ) * (p₂.1 : ℚ) = (p₂.2 : ℚ) * (p₁.1 : ℚ) := by
          field_simp [hp1_pos.ne', hp2_pos.ne'] at heq ⊢; exact heq
        exact_mod_cast heqQ
      have hd1 : p₁.1 ∣ p₂.1 := hp₁.2.2.symm.dvd_of_dvd_mul_left ⟨p₂.2, by linarith⟩
      have hd2 : p₂.1 ∣ p₁.1 := hp₂.2.2.symm.dvd_of_dvd_mul_left ⟨p₁.2, by linarith⟩
      have hq : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1 hd2
      have ha : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p₂.1) (by
        simpa [hq] using heqN)
      exact Sigma.ext hq (heq_of_eq ha)
    · simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_singleton, Rat.mem_fareyFinset] at hr
      have hr_pos : 0 < r := lt_of_le_of_ne hr.1.1.1 (Ne.symm hr.2)
      have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
      have heq : (r.num.toNat : ℚ) / (r.den : ℚ) = r := by
        have h2 : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg hnum_pos.le
        calc (r.num.toNat : ℚ) / (r.den : ℚ) = (r.num : ℚ) / (r.den : ℚ) := by
              congr 1; exact_mod_cast h2
          _ = r := r.num_div_den
      have hnum_le : r.num.toNat ≤ r.den := by
        have hden_pos : (0 : ℚ) < r.den := by exact_mod_cast r.pos
        have hle : (r.num.toNat : ℚ) ≤ r.den := by
          calc (r.num.toNat : ℚ) = ((r.num.toNat : ℚ) / (r.den : ℚ)) * (r.den : ℚ) := by
                field_simp [hden_pos.ne']
            _ = r * (r.den : ℚ) := by rw [heq]
            _ ≤ 1 * (r.den : ℚ) := mul_le_mul_of_nonneg_right hr.1.1.2 hden_pos.le
            _ = r.den := one_mul _
        exact_mod_cast hle
      have hcop : Nat.Coprime r.num.toNat r.den := by
        have hnat : r.num.toNat = r.num.natAbs := by
          rw [← Int.ofNat_inj]
          rw [Int.toNat_of_nonneg hnum_pos.le, Int.natAbs_of_nonneg hnum_pos.le]
        rw [hnat]; exact r.reduced
      have hnum1 : 1 ≤ r.num.toNat := by
        have h1 : (0 : ℕ) < r.num.toNat := Int.lt_toNat.mpr (by exact_mod_cast hnum_pos)
        omega
      exact ⟨⟨r.den, r.num.toNat⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨r.pos, hr.1.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnum1, hnum_le⟩, hcop⟩⟩), heq⟩
    · simp only [Rat.cast_div, Rat.cast_natCast]
  rw [hsum1, hsum2]
  dsimp only [S]
  rw [Finset.sum_sigma]
  have hsum_mu : ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
        Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / (q : ℂ))) =
      ∑ q ∈ Finset.Icc 1 N, (μ q : ℂ) := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    simp_rw [← mul_div_assoc]
    exact sum_exp_two_pi_I_coprime_div_eq_moebius (Finset.mem_Icc.mp hq).1
  rw [hsum_mu, mertens_natCast, mertensNat_def]
  push_cast; rfl

/-- **Mikolás (1949) exponential Fourier identity**: for every `N ≥ 1`,
`∫₀¹ D_N(x) e^{2π i x} dx = - M(N) / (2π i)`. -/
theorem integral_fareyDiscrepancy_mul_exp {N : ℕ} (hN : 1 ≤ N) :
    ∫ x in (0 : ℝ)..1,
        (Rat.fareyDiscrepancy N x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) =
      -((mertens (N : ℝ) : ℂ) / (2 * Real.pi * Complex.I)) := by
  let A : ℕ := Rat.fareyCard N
  let E : ℝ → ℂ := fun x ↦ Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have hint : ∀ u v : ℝ, IntervalIntegrable
      (fun x : ℝ ↦ (Rat.fareyDiscrepancy N x : ℂ) * E x) volume u v := fun u v ↦ by
    have hm_c : Measurable (fun x : ℝ ↦ (Rat.fareyDiscrepancy N x : ℂ) * E x) :=
      (Complex.continuous_ofReal.measurable.comp (measurable_fareyDiscrepancy N)).mul
        (by dsimp [E]; fun_prop : Continuous E).measurable
    refine intervalIntegrable_complex_of_measurable_bound _ hm_c u v
      ((Rat.fareyCard N : ℝ) + (max |u| |v|) * (Rat.fareyCard N : ℝ)) fun x hx ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hEn : ‖E x‖ = 1 := by
      dsimp [E]
      rw [show 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hEn, mul_one]
    have hx_abs : |x| ≤ max |u| |v| := by
      rcases Set.mem_uIcc.mp hx with ⟨hux, hxv⟩ | ⟨hvx, hxu⟩
      · exact abs_le.mpr ⟨by linarith [neg_le_abs u, le_max_left |u| |v|],
          by linarith [le_abs_self v, le_max_right |u| |v|]⟩
      · exact abs_le.mpr ⟨by linarith [neg_le_abs v, le_max_right |u| |v|],
          by linarith [le_abs_self u, le_max_left |u| |v|]⟩
    exact (abs_fareyDiscrepancy_le N x).trans (by gcongr)
  have hpart :
      ∫ x in (0 : ℝ)..1, (Rat.fareyDiscrepancy N x : ℂ) * E x =
        ∑ k ∈ Finset.range A,
          ∫ x in (Rat.fareyElem N k : ℝ)..(Rat.fareyElem N (k + 1) : ℝ),
            (Rat.fareyDiscrepancy N x : ℂ) * E x := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun x : ℝ ↦ (Rat.fareyDiscrepancy N x : ℂ) * E x)
      (a := fun k : ℕ ↦ (Rat.fareyElem N k : ℝ)) (n := A) fun k _ ↦ hint _ _
    dsimp only [A] at hsum
    simp only [Rat.fareyElem_zero, Rat.cast_zero, Rat.fareyElem_fareyCard hN, Rat.cast_one] at hsum
    exact hsum.symm
  have hpiece : ∀ k ∈ Finset.range A,
      ∫ x in (Rat.fareyElem N k : ℝ)..(Rat.fareyElem N (k + 1) : ℝ),
          (Rat.fareyDiscrepancy N x : ℂ) * E x =
        ∫ x in (Rat.fareyElem N k : ℝ)..(Rat.fareyElem N (k + 1) : ℝ),
          ((k : ℂ) - (A : ℂ) * (x : ℂ)) * E x := by
    intro k hk
    have hk_lt : k < A := Finset.mem_range.mp hk
    have hle : (Rat.fareyElem N k : ℝ) ≤ (Rat.fareyElem N (k + 1) : ℝ) :=
      Rat.cast_le.mpr ((Rat.strictMonoOn_fareyElem hN).monotoneOn hk_lt.le hk_lt (Nat.le_succ k))
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [fareyDiscrepancy_eq_on_Ioo hN hk_lt hx]
    push_cast; rfl
  let u : ℕ → ℂ := fun k ↦ (k : ℂ) - (A : ℂ) * (Rat.fareyElem N k : ℂ)
  have hu0 : u 0 = 0 := by simp [u, Rat.fareyElem_zero]
  have huA : u A = 0 := by
    dsimp only [u, A]
    rw [Rat.fareyElem_fareyCard hN, Rat.cast_one, mul_one, sub_self]
  have hpiece_eval : ∀ k ∈ Finset.range A,
      ∫ x in (Rat.fareyElem N k : ℝ)..(Rat.fareyElem N (k + 1) : ℝ),
          ((k : ℂ) - (A : ℂ) * (x : ℂ)) * E x =
        (((u (k + 1) - 1) * E (Rat.fareyElem N (k + 1) : ℝ) -
            u k * E (Rat.fareyElem N k : ℝ)) / c) +
          ((A : ℂ) / c ^ 2) * (E (Rat.fareyElem N (k + 1) : ℝ) - E (Rat.fareyElem N k : ℝ)) := by
    intro k _
    let G_k : ℝ → ℂ := fun x ↦
      ((k : ℂ) - (A : ℂ) * (x : ℂ)) * E x / c + (A : ℂ) * E x / c ^ 2
    have hderiv : ∀ x ∈ Set.uIcc (Rat.fareyElem N k : ℝ) (Rat.fareyElem N (k + 1) : ℝ),
        HasDerivAt G_k (((k : ℂ) - (A : ℂ) * (x : ℂ)) * E x) x := fun x _ ↦ by
      have hL : HasDerivAt (fun t : ℝ ↦ (k : ℂ) - (A : ℂ) * (t : ℂ)) (-(A : ℂ)) x := by
        simpa using (hasDerivAt_const x (k : ℂ)).fun_sub
          ((Complex.ofRealCLM.hasDerivAt).const_mul (A : ℂ))
      have hE : HasDerivAt E (c * E x) x := by
        have harg : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) (c * 1) x :=
          (Complex.ofRealCLM.hasDerivAt).const_mul c
        exact (harg.cexp).congr_deriv (by dsimp [E, c]; ring)
      have hG := ((hL.fun_mul hE).div_const c).fun_add ((hE.const_mul (A : ℂ)).div_const (c ^ 2))
      refine hG.congr_deriv ?_
      field_simp [hc_ne]
      ring
    have hcont : Continuous fun x : ℝ ↦ ((k : ℂ) - (A : ℂ) * (x : ℂ)) * E x := by
      dsimp [E]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    dsimp only [G_k, u]
    have hcast : ∀ q : ℚ, (((q : ℝ) : ℂ)) = (q : ℂ) := fun q ↦ by push_cast; rfl
    simp_rw [hcast]
    have hudiff : ((k : ℂ) - (A : ℂ) * (Rat.fareyElem N (k + 1) : ℂ)) =
        (((k + 1 : ℕ) : ℂ) - (A : ℂ) * (Rat.fareyElem N (k + 1) : ℂ)) - 1 := by
      push_cast; ring
    rw [hudiff]
    ring
  rw [hpart, Finset.sum_congr rfl fun k hk ↦ (hpiece k hk).trans (hpiece_eval k hk),
    Finset.sum_add_distrib]
  have hE0 : E (Rat.fareyElem N 0 : ℝ) = 1 := by simp [E, Rat.fareyElem_zero]
  have hEA : E (Rat.fareyElem N A : ℝ) = 1 := by
    dsimp only [E, A]
    simp [Rat.fareyElem_fareyCard hN, Complex.exp_two_pi_mul_I]
  have htelE : ∑ k ∈ Finset.range A,
      (A : ℂ) / c ^ 2 * (E (Rat.fareyElem N (k + 1) : ℝ) - E (Rat.fareyElem N k : ℝ)) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun k : ℕ ↦ E (Rat.fareyElem N k : ℝ)),
      hE0, hEA, sub_self, mul_zero]
  have htel1 : ∑ k ∈ Finset.range A,
      ((u (k + 1) - 1) * E (Rat.fareyElem N (k + 1) : ℝ) -
        u k * E (Rat.fareyElem N k : ℝ)) / c =
      -((mertens (N : ℝ) : ℂ) / c) := by
    rw [← Finset.sum_div]
    have hsplit : ∑ k ∈ Finset.range A,
        ((u (k + 1) - 1) * E (Rat.fareyElem N (k + 1) : ℝ) -
          u k * E (Rat.fareyElem N k : ℝ)) =
        ∑ k ∈ Finset.range A,
          (u (k + 1) * E (Rat.fareyElem N (k + 1) : ℝ) -
            u k * E (Rat.fareyElem N k : ℝ)) -
        ∑ k ∈ Finset.range A, E (Rat.fareyElem N (k + 1) : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have htelu : ∑ k ∈ Finset.range A,
        (u (k + 1) * E (Rat.fareyElem N (k + 1) : ℝ) -
          u k * E (Rat.fareyElem N k : ℝ)) = 0 := by
      rw [Finset.sum_range_sub (fun k : ℕ ↦ u k * E (Rat.fareyElem N k : ℝ)), hu0, huA]
      ring
    have hsumE : ∑ k ∈ Finset.range A, E (Rat.fareyElem N (k + 1) : ℝ) = (mertens (N : ℝ) : ℂ) := by
      rw [← sum_exp_two_pi_I_fareyElem_eq_mertens hN]
      refine (sum_Icc_one_eq_sum_range A fun j ↦
        Complex.exp (2 * Real.pi * Complex.I * (Rat.fareyElem N j : ℂ))).symm.trans ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [E]
    rw [hsplit, htelu, zero_sub, hsumE, neg_div]
  rw [htel1, htelE, add_zero]

/-- **Mikolás (1949) continuous `L^1` lower bound**: for all `N ≥ 1`,
`|M(N)| ≤ 2π * ∫₀¹ |D_N(x)| dx`. -/
theorem abs_mertens_le_two_pi_mul_fareyContL1 {N : ℕ} (hN : 1 ≤ N) :
    |mertens (N : ℝ)| ≤ 2 * Real.pi * fareyContL1 N := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity [Real.pi_pos]
  have hid := congrArg norm (integral_fareyDiscrepancy_mul_exp hN)
  have hrhs : ‖-((mertens (N : ℝ) : ℂ) / (2 * Real.pi * Complex.I))‖ =
      |mertens (N : ℝ)| / (2 * Real.pi) := by
    rw [norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_I, mul_one]
  rw [hrhs] at hid
  have hint_bd :
      ‖∫ x in (0 : ℝ)..1,
          (Rat.fareyDiscrepancy N x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ ≤
        ∫ x in (0 : ℝ)..1,
          ‖(Rat.fareyDiscrepancy N x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ :=
    intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hnorm_integrand : ∀ x : ℝ,
      ‖(Rat.fareyDiscrepancy N x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ =
        |Rat.fareyDiscrepancy N x| := fun x ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  simp_rw [hnorm_integrand] at hint_bd
  change ‖∫ x in (0 : ℝ)..1, _‖ ≤ fareyContL1 N at hint_bd
  rw [hid] at hint_bd
  exact (div_le_iff₀ hpi).mp hint_bd |>.trans_eq (by ring)

end FareyFourthMoment.SecondMoment
