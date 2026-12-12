module

public import EulerIdonealNumbers.Balance
public import EulerIdonealNumbers.Results
import all EulerIdonealNumbers.Factors
import all EulerIdonealNumbers.Gaussian
import PaperLib.NumberTheory.LSeries.DirichletEta.LandauPositivity
import Mathlib.Tactic.Linarith

/-!
# A zero to the right of 11/12

A single six-coordinate inequality applies once the odd part reaches 9^6.
This module does not import the finite sieve or a zero-free theorem.
-/

@[expose] public section

namespace MathPapers.EulerIdonealNumbers.Central

open Real List TauCeti.Multiquadratic
noncomputable section

private theorem six :
    25/11 * (2:ℝ)^6 < signs kernel (replicate 6 (scaled 2197)) (scaled (-694)) := by
  have h : 25 * (360 * 4000^6) * (2:ℤ)^6 <
      11 * evalSigns (replicate 6 2197) (-694) := by decide +kernel
  have hr : 25 * (360 * 4000^6) * (2:ℝ)^6 <
      11 * (evalSigns (replicate 6 2197) (-694) : ℝ) := by exact_mod_cast h
  rw [evalSigns_eq, map_replicate] at hr
  linarith only [hr]

private theorem double_signs (xs : List ℝ) (t : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    2 * signs kernel xs t ≤ signs kernel (a :: xs) t := by
  simpa only [two_mul, add_zero, sub_zero, signs] using
    spread (convex_signs convex_kernel xs) t le_rfl ha

private theorem balanced (ps : List ℕ) {t : ℝ} (ht : scaled (-694) ≤ t)
    (hn : 6 ≤ ps.length) (hp : 9^ps.length ≤ ps.prod) :
    25/11 * (2:ℝ)^ps.length < signs kernel (ps.map coord) t := by
  have ha : 0 ≤ scaled 2197 := by norm_num [scaled]
  have h (n : ℕ) (h6 : 6 ≤ n) :
      25/11 * (2:ℝ)^n < signs kernel (replicate n (scaled 2197)) (scaled (-694)) := by
    induction n, h6 using Nat.le_induction with
    | base => exact six
    | succ n _ ih =>
      rw [replicate_succ, pow_succ', mul_left_comm]
      exact (mul_lt_mul_of_pos_left ih (by norm_num)).trans_le (double_signs _ _ ha)
  have he (l : List ℕ) (hl : 0 < l.prod) : (l.map coord).sum = coord l.prod := by
    induction l with
    | nil => simp [coord]
    | cons x l ih =>
      rw [prod_cons] at hl
      have hl : 0 < x ∧ 0 < l.prod := ⟨Nat.pos_of_mul_pos_right hl, Nat.pos_of_mul_pos_left hl⟩
      rw [map_cons, sum_cons, prod_cons, coord_mul hl.1 hl.2, ih hl.2]
  have hl : scaled 2197 ≤ coord 9 := by
    unfold scaled coord
    norm_num
    have := log_bound 9 3 (1/17) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at this
    linarith
  have hs : (ps.map coord).length * scaled 2197 ≤ (ps.map coord).sum := by
    rw [length_map, he ps (lt_of_lt_of_le (by positivity) hp)]
    apply le_trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg ps.length))
    have hc := log_le_log (by positivity : 0 < ((9^ps.length : ℕ) : ℝ)) (Nat.cast_le.mpr hp)
    rw [Nat.cast_pow, log_pow] at hc
    unfold coord
    norm_num at hc ⊢
    linarith
  have hb := signs_balance convex_kernel (ps.map coord) ha hs t
  rw [length_map] at hb
  exact (h _ hn).trans_le ((signs_mono mono_kernel _ ht).trans hb)

private theorem many (ps : List ℕ) (ho : Ordered ps) (hn : 7 ≤ ps.length) :
    9^ps.length ≤ ps.prod := by
  match ps with
  | a::b::c::d::e::f::g::rest =>
    obtain ⟨hl, hp⟩ := ho
    simp only [pairwise_cons, mem_cons, forall_eq_or_imp] at hl
    have ha := gaps (hp a (by simp))
    have hb := gaps (hp b (by simp))
    have hc := gaps (hp c (by simp))
    have hd := gaps (hp d (by simp))
    have he := gaps (hp e (by simp))
    have hf := gaps (hp f (by simp))
    have hg := gaps (hp g (by simp))
    have hr : 9^rest.length ≤ rest.prod := by
      have hh : ∀ p ∈ rest, 9 ≤ p := by
        intro p h
        have := hl.2.2.2.2.2.2.1 p h
        omega
      clear * - hh
      induction rest with
      | nil => simp
      | cons x xs ih =>
        rw [length_cons, pow_succ', prod_cons]
        exact Nat.mul_le_mul (hh x (by simp)) (ih (fun p h ↦ hh p (by simp [h])))
    simp only [length_cons,prod_cons]
    calc
      _ ≤ 3*(5*(7*(11*(13*(17*(19*9^rest.length)))))) := by
        simp only [pow_succ]
        ring_nf
        omega
      _ ≤ _ := by gcongr <;> omega
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] => simp at hn

private theorem odd_product (ps : List ℕ) (ho : Ordered ps) (hp : 9^6 ≤ ps.prod)
    {t : ℝ} (ht : scaled (-694) ≤ t) :
    25/11 * (2:ℝ)^ps.length < signs kernel (ps.map coord) t := by
  by_cases hn : 7 ≤ ps.length
  · exact balanced ps ht (by omega) (many ps ho hn)
  let k := 6 - ps.length
  have hk : k + ps.length = 6 := by unfold k; omega
  have h := balanced (replicate k 1 ++ ps) ht
    (by simp [hk]) (by simpa [hk] using hp)
  have norm (n : ℕ) : signs kernel ((replicate n 1 ++ ps).map coord) t =
      2^n * signs kernel (ps.map coord) t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [replicate_succ, cons_append, map_cons, signs, show coord 1 = 0 by simp [coord],
        add_zero, sub_zero, ih, pow_succ']
      ring
  rw [norm, length_append, length_replicate, pow_add, mul_left_comm] at h
  exact (mul_lt_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^k)).mp h

/-- The odd part alone controls the sign at 11/12. -/
theorem negative_at_eleven_twelfths {m : ℕ} (hm : Idoneal m)
    (hd : Int.IsFundamentalDiscr (-((4*m : ℕ) : ℤ)))
    (hp : 9^6 ≤ if m % 2 = 0 then m / 2 else m) : realValue hd (11/12) < 0 := by
  let r := if m % 2 = 0 then m / 2 else m
  let t := if m % 2 = 0 then 0 else -coord 2
  have heq : -((4*m : ℕ) : ℤ) = -4 * (m : ℤ) := by push_cast; ring
  have hD : Int.IsFundamentalDiscr (-4 * (m : ℤ)) := heq ▸ hd
  have hs := hD
  rw [show -4 * (m : ℤ) = 4 * (-(m : ℤ)) by ring, Int.isFundamentalDiscr_four_mul] at hs
  have hsf : Squarefree m := by simpa using Int.squarefree_natAbs.mpr hs.1
  have hr : Squarefree r ∧ ¬2 ∣ r := by
    unfold r
    split
    · exact ⟨hsf.squarefree_of_dvd ⟨2, by omega⟩, by omega⟩
    · exact ⟨hsf, by omega⟩
  have ht : scaled (-694) ≤ t := by
    unfold t
    split
    · norm_num [scaled]
    exact shift
  have h := odd_product _ (ordered_factors hr.1 hr.2)
    (by rw [Nat.prod_primeFactorsList hr.1.ne_zero]; exact hp) ht
  have h2 : 0 ≤ coord 2 := div_nonneg (log_nonneg (by norm_num)) (by norm_num)
  have hl : 25/11 * (2 * (2:ℝ)^r.primeFactorsList.length) < truncated m := by
    rw [mul_left_comm]
    exact ((mul_lt_mul_of_pos_left h (by norm_num)).trans_le
      (double_signs _ _ h2)).trans_le (score_le_theta _ _)
  have hm' : 462 < m := by split at hp <;> omega
  have hle := comparison m hm' hm hD
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    PaperLib.DirichletEta.riemannZeta_half_re_neg.le), neg_neg] at hle
  by_contra! hsign
  have : NeZero (4*m) := ⟨by omega⟩
  have hz := center_of_sign_at (by omega : 4 < 4*m)
    hd (by norm_num) (by norm_num) hsign
  have hb : exp (base (4*m)) = (m:ℝ) ^ (1/4:ℝ) := by
    rw [base_four hm.1, coord, rpow_def_of_pos (by exact_mod_cast hm.1)]
    congr 1
    ring
  have hv : value hd = centralValue hD := value_congr heq hd hD
  rw [hv, hb, even_genus_count hd hm, Nat.cast_pow, Nat.cast_ofNat] at hz
  unfold r at hl
  linarith only [hl,hle,hz]

end
end MathPapers.EulerIdonealNumbers.Central
