module

public import EulerIdonealNumbers.Pole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# An explicit exceptional interval for one class per genus

The prime factors below 32 account for the entire constant in the estimate
for the fifth power of the genus number.
-/

public section

namespace MathPapers.EulerIdonealNumbers.Central

open Real Finset TauCeti.Multiquadratic

noncomputable section

private theorem fifth {q : ℕ} (hq : 1 < q) :
    ((2:ℝ)^(q.primeFactors.card-1))^5 ≤ 6^5 * q := by
  let S := q.primeFactors
  let P := Nat.primesBelow 32
  have hp : (∏ p ∈ P, (32:ℝ) / p) ≤ 12^5 := by
    rw [prod_div_distrib, prod_const, ← Nat.cast_prod,
      show P.card = 11 by decide +kernel,
      show ∏ p ∈ P, p = 200560490130 by decide +kernel]
    norm_num
  have hr : (∏ p ∈ S, (32:ℝ) / p) ≤ 12^5 := by
    calc
      _ ≤ ∏ p ∈ S, if p < 32 then (32:ℝ)/p else 1 := by
        apply prod_le_prod₀ (fun p _ ↦ by positivity)
        intro p _
        split
        · exact le_rfl
        · exact div_le_one_of_le₀ (by exact_mod_cast (by omega : 32 ≤ p)) (by positivity)
      _ ≤ ∏ p ∈ P, (32:ℝ)/p := by
        rw [← prod_filter]
        apply prod_le_prod_of_subset_of_one_le₀ _ (fun p _ ↦ by positivity)
        · intro p h _
          obtain ⟨hl,hh⟩ := Nat.mem_primesBelow.mp h
          exact (one_le_div (by exact_mod_cast hh.pos : 0 < (p:ℝ))).mpr (by exact_mod_cast hl.le)
        · intro p h
          obtain ⟨hh,hl⟩ := mem_filter.mp h
          exact Nat.mem_primesBelow.mpr ⟨hl,Nat.prime_of_mem_primeFactors hh⟩
      _ ≤ _ := hp
  have hc : 0 < q.primeFactors.card := card_pos.mpr (Nat.nonempty_primeFactors.mpr hq)
  have hd : 0 < ∏ p ∈ S, p := prod_pos fun p h ↦ Nat.pos_of_mem_primeFactors h
  have hle : (∏ p ∈ S, p) ≤ q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  rw [prod_div_distrib, prod_const, ← Nat.cast_prod, div_le_iff₀ (by positivity)] at hr
  have h := hr.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (by positivity))
  rw [← pow_mul, mul_comm, pow_mul]
  rw [show (2:ℝ)^5 = 32 by norm_num]
  change (32:ℝ)^q.primeFactors.card ≤ _ at h
  rw [← Nat.sub_add_cancel hc, pow_succ] at h
  linarith

private theorem growth {q : ℕ} (hq : 10^20 ≤ q) {h : ℝ} (hh : 0 < h)
    (hu : h^5 ≤ 6^5 * q) : 3200 * h * log q ≤ √q := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have h10 : log 10 ≤ 5/2 := by
    have hc := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10 / 2^3)
    rw [log_div (by norm_num) (by norm_num), log_pow] at hc
    norm_num at hc
    linarith [log_two_lt_d9]
  have hl : log (10^20) ≤ log q :=
    log_le_log (by norm_num) (by exact_mod_cast hq)
  rw [log_pow] at hl
  have hs := log_le_log (by positivity) hu
  rw [log_pow, log_mul (by positivity) hq'.ne', log_pow] at hs
  have hm := log_le_sub_one_of_pos (show 0 < 6 * √q / (10^6 * h) by positivity)
  rw [log_div (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_mul (by norm_num) hh.ne', log_pow, log_sqrt hq'.le] at hm
  norm_num at hl hs hm
  have hn : log q / 50 ≤ 6 * √q / (10^6 * h) := by linarith only [h10,hl,hs,hm]
  rw [le_div_iff₀ (by positivity)] at hn
  linarith [Real.sqrt_pos.mpr hq']

/-- The window is narrower than 0.00125 / log q for q ≥ 10^20. -/
theorem exceptional_zero {q : ℕ} [NeZero q] (hd : Int.IsFundamentalDiscr (-(q:ℤ)))
    (hi : ambiguous q) (hq : 10^20 ≤ q) :
    letI := hd.neZero_natAbs
    ∃ β ∈ Set.Ioo (0:ℝ) 1, (fundamentalDiscriminantCharCast ℂ _ hd).LFunction β = 0 ∧
      (1-β) * log q < 1/800 := by
  have hp : 0 < (classCount hd : ℝ) := by
    exact_mod_cast (show 0 < classCount hd from Nat.card_pos)
  have hl : 0 < log q := log_pos (by exact_mod_cast (by omega : 1 < q))
  have hs : 0 < √(q:ℝ) := by positivity
  have hg := growth hq hp (by
    rw [genus_count hd hi, Nat.cast_pow, Nat.cast_ofNat]
    exact fifth (by omega))
  obtain ⟨β,hβ,hz⟩ := zero_near_one hd (by omega) (by linarith)
  have hb : (1-β) * log q < 1/800 := by
    have h := mul_lt_mul_of_pos_right (show 1-β < 4 * classCount hd / √q by linarith [hβ.1]) hl
    apply h.trans_le
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]
    linarith
  have h1 : 1/800 < log q := by
    have h : log 2 ≤ log q := log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ q))
    linarith [log_two_gt_d9]
  exact ⟨β,⟨by nlinarith,hβ.2⟩,hz,hb⟩

end
end MathPapers.EulerIdonealNumbers.Central
