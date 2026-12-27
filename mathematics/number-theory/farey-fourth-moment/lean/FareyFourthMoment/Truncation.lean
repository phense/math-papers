-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.SecondMoment
public import FareyFourthMoment.Rotation
public import PaperLib.NumberTheory.MoebiusAsymptotics.LittlewoodRH
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# A uniform cutoff for the Möbius expansion

The same tail estimate applies to a point and its image under a rational dilation.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Finset PaperLib.ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- All estimates below use a single constant across all orders and scales. -/
structure Control where
  C : ℝ
  ge : 1 ≤ C
  bound : ∀ n : ℕ, |mertens (n : ℝ)| ≤ C * (n : ℝ) ^ (3 / 5 : ℝ)

theorem control_of_rh (rh : RiemannHypothesis) : Nonempty Control := by
  obtain ⟨c, _, hc⟩ :=
    (ArithmeticFunction.riemannHypothesis_iff_norm_mertens_le.mp rh) (1/10) (by norm_num)
  refine ⟨⟨max c 1, le_max_right _ _, ?_⟩⟩
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow (by norm_num : (3/5 : ℝ) ≠ 0)]
  have he := hc n (by exact_mod_cast hn)
  rw [show (1/2 : ℝ) + 1/10 = 3/5 by norm_num] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem Control.pos (b : Control) : 0 < b.C := lt_of_lt_of_le zero_lt_one b.ge

def U (N : ℕ) (x : ℝ) : ℝ := Rat.fareyDiscrepancy N x / N

def cut (N B : ℕ) (x : ℝ) : ℝ :=
  ∑ d ∈ Icc 1 B, (μ d : ℝ) * rotation (N / d) x

theorem cut_swap (N B : ℕ) (x : ℝ) :
    cut N B x = ∑ k ∈ Icc 1 N, mertens ((min B (N / k) : ℕ) : ℝ) * saw (k * x) := by
  have he (d : ℕ) : Icc 1 (N/d) = (Icc 1 N).filter (fun k ↦ k ≤ N/d) := by
    ext k
    simp only [mem_Icc, mem_filter]
    have := Nat.div_le_self N d
    omega
  unfold cut rotation
  simp_rw [he, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  have hk1 := (mem_Icc.mp hk).1
  have he' : (Icc 1 B).filter (fun d ↦ k ≤ N/d) = Icc 1 (min B (N / k)) := by
    ext d
    simp only [mem_filter, mem_Icc, le_min_iff]
    by_cases hd : 1 ≤ d
    · rw [Nat.le_div_iff_mul_le hd, Nat.le_div_iff_mul_le hk1, mul_comm k d]
      tauto
    · simp [hd]
  rw [← sum_filter, he', ← sum_mul, mertens_natCast, mertensNat_def, Int.cast_sum]

-- The mean-value argument in Peter Hense [1], MertensBounds.sum_Ico_rpow_le,
-- with the exact upper endpoint retained.
lemma power_prefix {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (m : ℕ) :
    ∑ n ∈ Icc 1 m, (n : ℝ) ^ (α - 1) ≤ (m : ℝ) ^ α / α := by
  rw [show Icc 1 m = Ico 1 (m + 1) by ext; simp]
  have hstep : ∀ n ∈ Finset.Ico 1 (m + 1),
      (n : ℝ) ^ (α - 1) ≤ ((n : ℝ) ^ α - ((n - 1 : ℕ) : ℝ) ^ α) / α := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    rcases eq_or_lt_of_le hn1 with rfl | hgt
    · simp only [Nat.cast_one, Real.one_rpow, Nat.sub_self, Nat.cast_zero,
        Real.zero_rpow hα0.ne', sub_zero]
      exact (le_div_iff₀ hα0).mpr (by simpa using hα1)
    · have hn_pred : 1 ≤ n - 1 := by omega
      have hpred_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn_pred
      have hlt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by
        have : n - 1 < n := by omega
        exact_mod_cast this
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ α) (Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) :=
        fun t ht ↦ (Real.continuousAt_rpow_const t α
          (Or.inl (hpred_pos.trans_le ht.1).ne')).continuousWithinAt
      have hderiv : ∀ t ∈ Set.Ioo ((n - 1 : ℕ) : ℝ) (n : ℝ),
          HasDerivAt (fun x : ℝ ↦ x ^ α) (α * t ^ (α - 1)) t := fun t ht ↦
        Real.hasDerivAt_rpow_const (Or.inl (hpred_pos.trans ht.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ α) _ hlt hcont hderiv
      have hsub1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub hn1]; ring
      rw [hsub1, div_one] at hslope
      have hdiff : (n : ℝ) ^ α - ((n - 1 : ℕ) : ℝ) ^ α = α * c ^ (α - 1) := hslope.symm
      have hc_pos : 0 < c := hpred_pos.trans hc.1
      have hle_c : (n : ℝ) ^ (α - 1) ≤ c ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
      rw [hdiff, mul_div_cancel_left₀ _ hα0.ne']
      exact hle_c
  calc ∑ n ∈ Finset.Ico 1 (m + 1), (n : ℝ) ^ (α - 1)
      ≤ ∑ n ∈ Finset.Ico 1 (m + 1), ((n : ℝ) ^ α - ((n - 1 : ℕ) : ℝ) ^ α) / α :=
        Finset.sum_le_sum hstep
    _ = (∑ n ∈ Finset.Ico 1 (m + 1), ((n : ℝ) ^ α - ((n - 1 : ℕ) : ℝ) ^ α)) / α := by
        rw [← Finset.sum_div]
    _ = ((m : ℝ) ^ α - ((0 : ℕ) : ℝ) ^ α) / α := by
        congr 1
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_right]
        have hshift : ∑ k ∈ Finset.range m, (((1 + k : ℕ) : ℝ) ^ α - (((1 + k) - 1 : ℕ) : ℝ) ^ α) =
            ∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ) ^ α - (k : ℝ) ^ α) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [show 1 + k = k + 1 by omega, Nat.add_sub_cancel]
        rw [hshift, Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ α)]
    _ = (m : ℝ) ^ α / α := by rw [Nat.cast_zero, Real.zero_rpow hα0.ne', sub_zero]

lemma div_nat_le (N k : ℕ) (hk : 0 < k) :
    ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / k := by
  rw [le_div_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)]
  exact_mod_cast Nat.div_mul_le_self N k

private lemma mertens_div {α C : ℝ} (ha : α ≤ 1) (hc : 0 ≤ C)
    (N : ℕ) (hm : ∀ n : ℕ, n ≤ N → |mertens (n : ℝ)| ≤ C * (n : ℝ) ^ (1-α)) (k r : ℕ) (hk : 1 ≤ k) (hr : r ≤ N / k) :
    |mertens (r : ℝ)| ≤ C * (N : ℝ) ^ (1-α) * (k : ℝ) ^ (α - 1) := by
  have hd : (r : ℝ) ≤ (N : ℝ) / k := (Nat.cast_le.mpr hr).trans (div_nat_le N k hk)
  refine (hm r (hr.trans (Nat.div_le_self N k))).trans ?_
  calc
    _ ≤ C * ((N : ℝ) / k) ^ (1-α) := by have := sub_nonneg.mpr ha; gcongr
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by positivity), show α - 1 = -(1-α) by ring,
        Real.rpow_neg (by positivity)]
      ring

private lemma tail_cost {α C : ℝ} (hp : 0 < α) (ha : α ≤ 1) (hc : 0 ≤ C)
    {N B : ℕ} (hN : 1 ≤ N) (hB : 1 ≤ B) :
    ∑ k ∈ Icc 1 (N / B), C * (N : ℝ) ^ (1-α) * (k : ℝ) ^ (α - 1) ≤
      C / α * N * (B : ℝ) ^ (-α) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hb : (0 : ℝ) < B := by exact_mod_cast hB
  rw [← mul_sum]
  calc
    _ ≤ C * (N : ℝ) ^ (1-α) * (((N / B : ℕ) : ℝ) ^ α / α) :=
      mul_le_mul_of_nonneg_left (power_prefix hp ha _) (by positivity)
    _ ≤ C * (N : ℝ) ^ (1-α) * (((N : ℝ) / B) ^ α / α) := by
      gcongr; exact div_nat_le N B hB
    _ = _ := by
      have hpow : (N : ℝ) ^ (1-α) * (N : ℝ) ^ α = N := by
        rw [← Real.rpow_add hn, show (1-α) + α = 1 by ring, Real.rpow_one]
      rw [Real.div_rpow hn.le hb.le, Real.rpow_neg hb.le]
      calc
        _ = C / α * ((N : ℝ) ^ (1-α) * (N : ℝ) ^ α) *
            ((B : ℝ) ^ α)⁻¹ := by ring
        _ = _ := by rw [hpow]

/-- Uniform in the spatial variable and in the cutoff, even if the cutoff exceeds the order. -/
theorem power_tail_upto {N B : ℕ} {α C : ℝ} (hp : 0 < α) (ha : α ≤ 1) (hc : 0 ≤ C)
    (hm : ∀ n : ℕ, n ≤ N → |mertens (n : ℝ)| ≤ C * (n : ℝ) ^ (1-α))
    (hN : 1 ≤ N) (hB : 1 ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |Rat.fareyDiscrepancy N x + 1 / 2 + cut N B x| ≤
      C / α * N * (B : ℝ) ^ (-α) := by
  rw [SecondMoment.bernoulli1_expansion hN hx.1 hx.2, cut_swap, neg_add_eq_sub,
    ← sum_sub_distrib]
  let f (k : ℕ) := (mertens ((min B (N/k) : ℕ) : ℝ) - mertens ((N/k : ℕ) : ℝ)) * saw (k * x)
  have he : ∑ k ∈ Icc 1 (N / B), f k = ∑ k ∈ Icc 1 N, f k := by
    apply sum_subset (Icc_subset_Icc le_rfl (Nat.div_le_self N B))
    intro k hk hk'
    have h1 := (mem_Icc.mp hk).1
    have h2 : N / k ≤ B := by
      by_contra! h
      have he := (Nat.le_div_iff_mul_le h1).mp h.le
      exact hk' (mem_Icc.mpr ⟨h1, (Nat.le_div_iff_mul_le hB).mpr (by rwa [mul_comm])⟩)
    simp only [f, min_eq_right h2, sub_self, zero_mul]
  change |∑ k ∈ Icc 1 N, (mertens _ * saw (k * x) - mertens _ * saw (k * x))| ≤ _
  simp_rw [← sub_mul]
  rw [← he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (tail_cost hp ha hc hN hB))
  intro k hk
  have hk1 := (mem_Icc.mp hk).1
  dsimp only [f]
  rw [abs_mul]
  refine (mul_le_mul (abs_sub _ _) (abs_saw _) (abs_nonneg _) (by positivity)).trans ?_
  linarith [mertens_div ha hc N hm k (min B (N/k)) hk1 (min_le_right _ _), mertens_div ha hc N hm k (N/k) hk1 le_rfl]

theorem power_tail {α C : ℝ} (hp : 0 < α) (ha : α ≤ 1) (hc : 0 ≤ C)
    (hm : ∀ n : ℕ, |mertens (n : ℝ)| ≤ C * (n : ℝ) ^ (1-α))
    {N B : ℕ} (hN : 1 ≤ N) (hB : 1 ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |Rat.fareyDiscrepancy N x + 1 / 2 + cut N B x| ≤
      C / α * N * (B : ℝ) ^ (-α) :=
  power_tail_upto hp ha hc (fun n _ ↦ hm n) hN hB hx

theorem Control.tail (b : Control) {N B : ℕ} (hN : 1 ≤ N) (hB : 1 ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |Rat.fareyDiscrepancy N x + 1 / 2 + cut N B x| ≤
      5 / 2 * b.C * N * (B : ℝ) ^ (-(2/5 : ℝ)) := by
  have hm : ∀ n : ℕ, |mertens (n : ℝ)| ≤ b.C * (n : ℝ) ^ (1 - 2/5 : ℝ) := by
    rw [show (1 - 2/5 : ℝ) = 3/5 by norm_num]
    exact b.bound
  refine (power_tail (by norm_num : (0 : ℝ) < 2/5) (by norm_num) b.pos.le hm hN hB hx).trans_eq ?_
  ring

theorem Control.uniform (b : Control) {N : ℕ} (hN : 1 ≤ N)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : |U N x| ≤ 4 * b.C := by
  have he := b.tail hN le_rfl hx
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : |rotation N x| ≤ (N : ℝ) / 2 := by
    unfold rotation
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Icc 1 N, (1/2 : ℝ) := sum_le_sum fun _ _ ↦ abs_saw _
      _ = _ := by simp [Nat.card_Icc]; ring
  simp [cut] at he
  rw [U, abs_div, abs_of_pos (by linarith : (0 : ℝ) < N),
    div_le_iff₀ (by linarith : (0 : ℝ) < N), abs_le]
  constructor <;> nlinarith [b.ge, (abs_le.mp he).1, (abs_le.mp he).2,
    (abs_le.mp hs).1, (abs_le.mp hs).2]

end FareyFourthMoment
