module

public import EulerIdonealNumbers.Central
public import EulerIdonealNumbers.Criterion
import Mathlib.Tactic.Linarith

/-!
# Prime factors in the central-value inequality

The two estimates below take the inequality as a hypothesis. Their proofs use
convexity, the ordering of odd primes and two congruence obstructions.
-/

@[expose] public section

namespace MathPapers.EulerIdonealNumbers.Central

open Real

noncomputable section

def coord (p : ℕ) : ℝ := log p / 4

/-- The extra coordinate comes from the ramification of 2 in both cases. -/
def score (ps : List ℕ) (t : ℝ) : ℝ := signs kernel (coord 2 :: ps.map coord) t

private theorem certificate (ls : List ℤ) (s : ℤ)
    {xs : List ℝ} {t : ℝ} (h : 0 < evalSigns ls s)
    (hl : List.Forall₂ (fun a b ↦ 0 ≤ a ∧ a ≤ b) (ls.map scaled) xs)
    (ht : scaled s ≤ t) : 0 < signs kernel xs t := by
  have he : (0 : ℝ) < evalSigns ls s := by exact_mod_cast h
  rw [evalSigns_eq] at he
  exact lt_of_lt_of_le (pos_of_mul_pos_right he (by norm_num))
    ((signs_le hl _).trans (signs_mono mono_kernel _ ht))

private theorem log_bound (n k : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1)
    (he : (1+x)/(1-x) = (n:ℝ)/2^k) (hn : 0 < n) :
    2 * (x + x^3/3 + x^5/5 + x^7/7) + k * 0.693147 ≤ Real.log n := by
  have h := Real.sum_range_le_log_div hx hx' 4
  rw [he, Real.log_div (by positivity) (by positivity), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  have h2 := mul_le_mul_of_nonneg_left (show 0.693147 ≤ Real.log 2 by
    linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) k)
  linarith

private theorem lower {n p : ℕ} {a : ℤ} (ha : 0 ≤ a) (hn : 0 < n)
    (h : scaled a ≤ coord n) (hp : n ≤ p) : 0 ≤ scaled a ∧ scaled a ≤ coord p :=
  ⟨by unfold scaled; positivity, h.trans
    (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast hp))
      (by norm_num))⟩


private theorem l2 {p : ℕ} (h : 2 ≤ p) : 0 ≤ scaled 693 ∧ scaled 693 ≤ coord p := by
  refine lower (by decide) (by decide : 0 < 2) ?_ h
  have hb := log_bound 2 1 (0/4) (by norm_num) (by norm_num) (by norm_num) (by decide)
  norm_num [scaled, coord] at hb ⊢
  linarith

private theorem l3 {p : ℕ} (h : 3 ≤ p) : 0 ≤ scaled 1098 ∧ scaled 1098 ≤ coord p := by
  refine lower (by decide) (by decide : 0 < 3) ?_ h
  have hb := log_bound 3 1 (1/5) (by norm_num) (by norm_num) (by norm_num) (by decide)
  norm_num [scaled, coord] at hb ⊢
  linarith

private theorem l5 {p : ℕ} (h : 5 ≤ p) : 0 ≤ scaled 1609 ∧ scaled 1609 ≤ coord p := by
  refine lower (by decide) (by decide : 0 < 5) ?_ h
  have hb := log_bound 5 2 (1/9) (by norm_num) (by norm_num) (by norm_num) (by decide)
  norm_num [scaled, coord] at hb ⊢
  linarith

private theorem l7 {p : ℕ} (h : 7 ≤ p) : 0 ≤ scaled 1945 ∧ scaled 1945 ≤ coord p := by
  refine lower (by decide) (by decide : 0 < 7) ?_ h
  have hb := log_bound 7 2 (3/11) (by norm_num) (by norm_num) (by norm_num) (by decide)
  norm_num [scaled, coord] at hb ⊢
  linarith

private theorem l11 {p : ℕ} (h : 11 ≤ p) : 0 ≤ scaled 2397 ∧ scaled 2397 ≤ coord p := by
  refine lower (by decide) (by decide : 0 < 11) ?_ h
  have hb := log_bound 11 3 (3/19) (by norm_num) (by norm_num) (by norm_num) (by decide)
  norm_num [scaled, coord] at hb ⊢
  linarith

private theorem l13 {p : ℕ} (h : 13 ≤ p) : 0 ≤ scaled 2564 ∧ scaled 2564 ≤ coord p := by
  refine lower (by decide) (by decide : 0 < 13) ?_ h
  have hb := log_bound 13 3 (5/21) (by norm_num) (by norm_num) (by norm_num) (by decide)
  norm_num [scaled, coord] at hb ⊢
  linarith

private theorem l14 {p : ℕ} (h : 14 ≤ p) : 0 ≤ scaled 2639 ∧ scaled 2639 ≤ coord p := by
  refine lower (by decide) (by decide : 0 < 14) ?_ h
  have hb := log_bound 14 3 (6/22) (by norm_num) (by norm_num) (by norm_num) (by decide)
  norm_num [scaled, coord] at hb ⊢
  linarith

private theorem l17 {p : ℕ} (h : 17 ≤ p) : 0 ≤ scaled 2833 ∧ scaled 2833 ≤ coord p := by
  refine lower (by decide) (by decide : 0 < 17) ?_ h
  have hb := log_bound 17 4 (1/33) (by norm_num) (by norm_num) (by norm_num) (by decide)
  norm_num [scaled, coord] at hb ⊢
  linarith

private theorem l23 {p : ℕ} (h : 23 ≤ p) : 0 ≤ scaled 3135 ∧ scaled 3135 ≤ coord p := by
  refine lower (by decide) (by decide : 0 < 23) ?_ h
  have hb := log_bound 23 4 (7/39) (by norm_num) (by norm_num) (by norm_num) (by decide)
  norm_num [scaled, coord] at hb ⊢
  linarith

private theorem shift : scaled (-694) ≤ -coord 2 := by
  norm_num [scaled, coord]
  linarith [Real.log_two_lt_d9]

private theorem zero_shift : scaled 0 ≤ 0 := by norm_num [scaled]

private theorem small_even {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : 231 < a*b) :
    0 < score [a,b] 0 := by
  let m := (coord a + coord b) / 2
  have hm : scaled 2639 ≤ m := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ) < 14^2)
      (show (14:ℝ)^2 ≤ a*b by exact_mod_cast (show 14^2 ≤ a*b by omega))
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at hh
    have hl := (l14 le_rfl).2
    norm_num [coord, m] at hh hl ⊢
    linarith
  have hh : 0 < signs kernel [coord 2,m,m] 0 :=
    certificate [693,2639,2639] 0 (by decide +kernel)
      (.cons (l2 le_rfl) (.cons ⟨(l14 le_rfl).1, hm⟩ (.cons ⟨(l14 le_rfl).1, hm⟩ .nil))) zero_shift
  exact hh.trans_le (add_le_add (balance_two _ _ _) (balance_two _ _ _))

private theorem small_odd {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : 1365 < a*b*c) : 0 < score [a,b,c] (-coord 2) := by
  let m := (coord a + coord b + coord c) / 3
  have hm : scaled 2397 ≤ m := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ) < 11^3)
      (show (11:ℝ)^3 ≤ a*b*c by exact_mod_cast (show 11^3 ≤ a*b*c by omega))
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at hh
    have hl := (l11 le_rfl).2
    norm_num [coord, m] at hh hl ⊢
    linarith
  have hu := And.intro (l11 le_rfl).1 hm
  have hh : 0 < signs kernel [coord 2,m,m,m] (-coord 2) :=
    certificate [693,2397,2397,2397] (-694) (by decide +kernel)
      (.cons (l2 le_rfl) (.cons hu (.cons hu (.cons hu .nil)))) shift
  exact hh.trans_le (add_le_add (balance_three _ _ _ _) (balance_three _ _ _ _))

private theorem even_3_5_23 {a b c : ℕ}
    (ha : 3 ≤ a) (hb : 5 ≤ b) (hc : 23 ≤ c) :
    0 < score [a,b,c] 0 :=
  certificate [693,1098,1609,3135] 0 (by decide +kernel)
    (.cons (l2 le_rfl) (.cons (l3 ha) (.cons (l5 hb) (.cons (l23 hc) .nil))))
    zero_shift

private theorem even_3_7_17 {a b c : ℕ}
    (ha : 3 ≤ a) (hb : 7 ≤ b) (hc : 17 ≤ c) :
    0 < score [a,b,c] 0 :=
  certificate [693,1098,1945,2833] 0 (by decide +kernel)
    (.cons (l2 le_rfl) (.cons (l3 ha) (.cons (l7 hb) (.cons (l17 hc) .nil))))
    zero_shift

private theorem even_5_7_11 {a b c : ℕ}
    (ha : 5 ≤ a) (hb : 7 ≤ b) (hc : 11 ≤ c) :
    0 < score [a,b,c] 0 :=
  certificate [693,1609,1945,2397] 0 (by decide +kernel)
    (.cons (l2 le_rfl) (.cons (l5 ha) (.cons (l7 hb) (.cons (l11 hc) .nil))))
    zero_shift

private theorem even_3_11_13 {a b c : ℕ}
    (ha : 3 ≤ a) (hb : 11 ≤ b) (hc : 13 ≤ c) :
    0 < score [a,b,c] 0 :=
  certificate [693,1098,2397,2564] 0 (by decide +kernel)
    (.cons (l2 le_rfl) (.cons (l3 ha) (.cons (l11 hb) (.cons (l13 hc) .nil))))
    zero_shift

private theorem even_3_5_7_11 {a b c d : ℕ}
    (ha : 3 ≤ a) (hb : 5 ≤ b) (hc : 7 ≤ c) (hd : 11 ≤ d) :
    0 < score [a,b,c,d] 0 :=
  certificate [693,1098,1609,1945,2397] 0 (by decide +kernel)
    (.cons (l2 le_rfl) (.cons (l3 ha) (.cons (l5 hb) (.cons (l7 hc) (.cons (l11 hd) .nil)))))
    zero_shift

private theorem odd_3_5_7_17 {a b c d : ℕ}
    (ha : 3 ≤ a) (hb : 5 ≤ b) (hc : 7 ≤ c) (hd : 17 ≤ d) :
    0 < score [a,b,c,d] (-coord 2) :=
  certificate [693,1098,1609,1945,2833] (-694) (by decide +kernel)
    (.cons (l2 le_rfl) (.cons (l3 ha) (.cons (l5 hb) (.cons (l7 hc) (.cons (l17 hd) .nil)))))
    shift

private theorem odd_3_5_11_13 {a b c d : ℕ}
    (ha : 3 ≤ a) (hb : 5 ≤ b) (hc : 11 ≤ c) (hd : 13 ≤ d) :
    0 < score [a,b,c,d] (-coord 2) :=
  certificate [693,1098,1609,2397,2564] (-694) (by decide +kernel)
    (.cons (l2 le_rfl) (.cons (l3 ha) (.cons (l5 hb) (.cons (l11 hc) (.cons (l13 hd) .nil)))))
    shift

private theorem odd_3_5_7_11_13 {a b c d e : ℕ}
    (ha : 3 ≤ a) (hb : 5 ≤ b) (hc : 7 ≤ c) (hd : 11 ≤ d) (he : 13 ≤ e) :
    0 < score [a,b,c,d,e] (-coord 2) :=
  certificate [693,1098,1609,1945,2397,2564] (-694) (by decide +kernel)
    (.cons (l2 le_rfl) (.cons (l3 ha) (.cons (l5 hb) (.cons (l7 hc) (.cons (l11 hd) (.cons (l13 he) .nil))))))
    shift

private theorem gaps {p : ℕ} (h : 3 ≤ p ∧ p.Prime) :
    3 ≤ p ∧ p % 2 = 1 ∧ p ≠ 9 ∧ p ≠ 15 ∧ p ≠ 21 := by
  obtain ⟨hl, hp⟩ := h
  refine ⟨hl, hp.eq_two_or_odd.resolve_left (by omega), ?_, ?_, ?_⟩ <;>
    rintro rfl <;> revert hp <;> decide

private theorem extend {xs : List ℕ} {t : ℝ} (h : 0 < score xs t) (ys : List ℕ) :
    0 < score (xs ++ ys) t := by
  unfold score
  rw [List.map_append, ← List.cons_append]
  exact signs_append_pos h _

private theorem pad {xs : List ℕ} {t : ℝ} (h : 0 < score (1 :: xs) t) :
    0 < score xs t := by
  have he : coord 1 = 0 := by simp [coord]
  simp only [score, List.map_cons, signs, he, add_zero, sub_zero] at h ⊢
  linarith

/-- The factor 2 is kept separate. The two congruences use only 5 and 7. -/
theorem even_bound (ps : List ℕ) (ho : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, 3 ≤ p ∧ p.Prime) (hi : Idoneal (2 * ps.prod))
    (hs : score ps 0 ≤ 0) : 2 * ps.prod ≤ 462 := by
  by_contra! h
  apply hs.not_gt
  have hg := fun p hmem ↦ gaps (hp p hmem)
  match ps with
  | [] => simp at h
  | [a] =>
    simp at h
    exact pad (small_even (by decide : 0 < 1) (by omega) (by omega))
  | [a,b] =>
    simp at h
    exact small_even (by by_contra! hn; simp [show a = 0 by omega] at h)
      (by by_contra! hn; simp [show b = 0 by omega] at h) (by omega)
  | [a,b,c] =>
    have ha := hg a (by simp)
    have hb := hg b (by simp)
    have hc := hg c (by simp)
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at ho
    simp only [List.prod_cons, List.prod_nil, mul_one] at h hi
    by_cases h5 : 5 ≤ a
    · exact even_5_7_11 h5 (by omega) (by omega)
    have ea : a = 3 := by omega
    subst a
    by_cases h11 : 11 ≤ b
    · exact even_3_11_13 le_rfl h11 (by omega)
    rcases (show b = 5 ∨ b = 7 by omega) with rfl | rfl
    · have h7 : ¬7 ∣ 2*(3*(5*c)) + 1*1 :=
        fun hd ↦ not_idoneal_of_dvd (by decide : 0 < 1) (by decide) (by decide)
          (by omega) hd hi
      have h7' : ¬7 ∣ 2*(3*(5*c)) + 2*2 :=
        fun hd ↦ not_idoneal_of_dvd (by decide : 0 < 2) (by decide) (by decide)
          (by omega) hd hi
      have hres : c % 7 ≠ 3 ∧ c % 7 ≠ 5 := by
        constructor
        · intro hr
          exact h7 ⟨30 * (c/7) + 13, by omega⟩
        · intro hr
          exact h7' ⟨30 * (c/7) + 22, by omega⟩
      apply even_3_5_23 le_rfl le_rfl
      by_contra! hsmall
      have hq : c / 7 = 2 := by omega
      omega
    · have h5' : ¬5 ∣ 2*(3*(7*c)) + 2*2 :=
        fun hd ↦ not_idoneal_of_dvd (by decide : 0 < 2) (by decide) (by decide)
          (by omega) hd hi
      exact even_3_7_17 le_rfl le_rfl (by omega)
  | a::b::c::d::ys =>
    have ha := hg a (by simp)
    have hb := hg b (by simp)
    have hc := hg c (by simp)
    have hd := hg d (by simp)
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at ho
    exact extend (even_3_5_7_11 ha.1 (by omega) (by omega) (by omega)) ys

/-- A squarefree odd candidate above 1365 violates the signed sum inequality. -/
theorem odd_bound (ps : List ℕ) (ho : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, 3 ≤ p ∧ p.Prime)
    (hs : score ps (-coord 2) ≤ 0) : ps.prod ≤ 1365 := by
  by_contra! h
  apply hs.not_gt
  have hg := fun p hmem ↦ gaps (hp p hmem)
  match ps with
  | [] => simp at h
  | [a] =>
    simp at h
    exact pad (pad (small_odd (by decide : 0 < 1) (by decide : 0 < 1) (by omega) (by omega)))
  | [a,b] =>
    have ha := hg a (by simp)
    have hb := hg b (by simp)
    simp at h
    exact pad (small_odd (by decide : 0 < 1) (by omega) (by omega) (by simpa))
  | [a,b,c] =>
    have ha := hg a (by simp)
    have hb := hg b (by simp)
    have hc := hg c (by simp)
    exact small_odd (by omega) (by omega) (by omega) (by simpa [mul_assoc] using h)
  | [a,b,c,d] =>
    have ha := hg a (by simp)
    have hb := hg b (by simp)
    have hc := hg c (by simp)
    have hd := hg d (by simp)
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at ho
    by_cases h11 : 11 ≤ c
    · exact odd_3_5_11_13 ha.1 (by omega) h11 (by omega)
    obtain ⟨rfl,rfl,rfl⟩ : a = 3 ∧ b = 5 ∧ c = 7 := by omega
    simp only [List.prod_cons, List.prod_nil, mul_one] at h
    exact odd_3_5_7_17 le_rfl le_rfl le_rfl (by omega)
  | a::b::c::d::e::ys =>
    have ha := hg a (by simp)
    have hb := hg b (by simp)
    have hc := hg c (by simp)
    have hd := hg d (by simp)
    have he := hg e (by simp)
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at ho
    exact extend (odd_3_5_7_11_13 ha.1 (by omega) (by omega) (by omega) (by omega)) ys

private theorem l19 {p : ℕ} (h : 19 ≤ p) : 0 ≤ scaled 2944 ∧ scaled 2944 ≤ coord p := by
  refine lower (by decide) (by decide : 0 < 19) ?_ h
  have hb := log_bound 19 4 (3/35) (by norm_num) (by norm_num) (by norm_num) (by decide)
  norm_num [scaled, coord] at hb ⊢
  linarith

private theorem l29 {p : ℕ} (h : 29 ≤ p) : 0 ≤ scaled 3367 ∧ scaled 3367 ≤ coord p := by
  refine lower (by decide) (by decide : 0 < 29) ?_ h
  have hb := log_bound 29 4 (13/45) (by norm_num) (by norm_num) (by norm_num) (by decide)
  norm_num [scaled, coord] at hb ⊢
  linarith

private theorem l41 {p : ℕ} (h : 41 ≤ p) : 0 ≤ scaled 3713 ∧ scaled 3713 ≤ coord p := by
  refine lower (by decide) (by decide : 0 < 41) ?_ h
  have hb := log_bound 41 5 (9/73) (by norm_num) (by norm_num) (by norm_num) (by decide)
  norm_num [scaled, coord] at hb ⊢
  linarith

/- For an odd field discriminant there is no coordinate at 2. -/
private theorem field_shift : scaled (-1388) ≤ -(2 * coord 2) := by
  norm_num [scaled, coord]
  linarith [Real.log_two_lt_d9]

private def fieldScore (ps : List ℕ) := signs kernel (ps.map coord) (-(2 * coord 2))

private theorem field_small {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : 3315 < a*b*c) : 0 < fieldScore [a,b,c] := by
  let m := (coord a + coord b + coord c) / 3
  have hm : scaled 2639 ≤ m := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ) < 14^3)
      (show (14:ℝ)^3 ≤ a*b*c by exact_mod_cast (show 14^3 ≤ a*b*c by omega))
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at hh
    have hl := (l14 le_rfl).2
    norm_num [coord, m] at hh hl ⊢
    linarith
  have hu := And.intro (l14 le_rfl).1 hm
  exact lt_of_lt_of_le (certificate [2639,2639,2639] (-1388) (by decide +kernel)
    (.cons hu (.cons hu (.cons hu .nil))) field_shift) (balance_three _ _ _ _)

private theorem field_pad {xs : List ℕ} (h : 0 < fieldScore (1 :: xs)) :
    0 < fieldScore xs := by
  simp only [fieldScore, List.map_cons, signs, show coord 1 = 0 by simp [coord],
    add_zero, sub_zero] at h ⊢
  linarith

private theorem field_3_5_7_41 {a b c d : ℕ}
    (ha : 3 ≤ a) (hb : 5 ≤ b) (hc : 7 ≤ c) (hd : 41 ≤ d) :
    0 < fieldScore [a,b,c,d] :=
  certificate [1098, 1609, 1945, 3713] (-1388) (by decide +kernel)
    (.cons (l3 ha) (.cons (l5 hb) (.cons (l7 hc) (.cons (l41 hd) .nil)))) field_shift

private theorem field_3_5_11_29 {a b c d : ℕ}
    (ha : 3 ≤ a) (hb : 5 ≤ b) (hc : 11 ≤ c) (hd : 29 ≤ d) :
    0 < fieldScore [a,b,c,d] :=
  certificate [1098, 1609, 2397, 3367] (-1388) (by decide +kernel)
    (.cons (l3 ha) (.cons (l5 hb) (.cons (l11 hc) (.cons (l29 hd) .nil)))) field_shift

private theorem field_3_5_13_23 {a b c d : ℕ}
    (ha : 3 ≤ a) (hb : 5 ≤ b) (hc : 13 ≤ c) (hd : 23 ≤ d) :
    0 < fieldScore [a,b,c,d] :=
  certificate [1098, 1609, 2564, 3135] (-1388) (by decide +kernel)
    (.cons (l3 ha) (.cons (l5 hb) (.cons (l13 hc) (.cons (l23 hd) .nil)))) field_shift

private theorem field_3_5_17_19 {a b c d : ℕ}
    (ha : 3 ≤ a) (hb : 5 ≤ b) (hc : 17 ≤ c) (hd : 19 ≤ d) :
    0 < fieldScore [a,b,c,d] :=
  certificate [1098, 1609, 2833, 2944] (-1388) (by decide +kernel)
    (.cons (l3 ha) (.cons (l5 hb) (.cons (l17 hc) (.cons (l19 hd) .nil)))) field_shift

private theorem field_3_7_11_23 {a b c d : ℕ}
    (ha : 3 ≤ a) (hb : 7 ≤ b) (hc : 11 ≤ c) (hd : 23 ≤ d) :
    0 < fieldScore [a,b,c,d] :=
  certificate [1098, 1945, 2397, 3135] (-1388) (by decide +kernel)
    (.cons (l3 ha) (.cons (l7 hb) (.cons (l11 hc) (.cons (l23 hd) .nil)))) field_shift

private theorem field_3_7_13_19 {a b c d : ℕ}
    (ha : 3 ≤ a) (hb : 7 ≤ b) (hc : 13 ≤ c) (hd : 19 ≤ d) :
    0 < fieldScore [a,b,c,d] :=
  certificate [1098, 1945, 2564, 2944] (-1388) (by decide +kernel)
    (.cons (l3 ha) (.cons (l7 hb) (.cons (l13 hc) (.cons (l19 hd) .nil)))) field_shift

private theorem field_3_11_13_17 {a b c d : ℕ}
    (ha : 3 ≤ a) (hb : 11 ≤ b) (hc : 13 ≤ c) (hd : 17 ≤ d) :
    0 < fieldScore [a,b,c,d] :=
  certificate [1098, 2397, 2564, 2833] (-1388) (by decide +kernel)
    (.cons (l3 ha) (.cons (l11 hb) (.cons (l13 hc) (.cons (l17 hd) .nil)))) field_shift

private theorem field_5_7_11_17 {a b c d : ℕ}
    (ha : 5 ≤ a) (hb : 7 ≤ b) (hc : 11 ≤ c) (hd : 17 ≤ d) :
    0 < fieldScore [a,b,c,d] :=
  certificate [1609, 1945, 2397, 2833] (-1388) (by decide +kernel)
    (.cons (l5 ha) (.cons (l7 hb) (.cons (l11 hc) (.cons (l17 hd) .nil)))) field_shift

private theorem field_3_5_7_11_13 {a b c d e : ℕ}
    (ha : 3 ≤ a) (hb : 5 ≤ b) (hc : 7 ≤ c) (hd : 11 ≤ d) (he : 13 ≤ e) :
    0 < fieldScore [a,b,c,d,e] :=
  certificate [1098, 1609, 1945, 2397, 2564] (-1388) (by decide +kernel)
    (.cons (l3 ha) (.cons (l5 hb) (.cons (l7 hc) (.cons (l11 hd) (.cons (l13 he) .nil))))) field_shift

set_option maxHeartbeats 650000 in
/-- For odd discriminants the two exceptions admit the forms [13,1,73] and [2,1,491]. -/
theorem odd_field_positive (ps : List ℕ) (ho : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, 3 ≤ p ∧ p.Prime) (hm : ps.prod % 4 = 3)
    (hx : ps.prod ≠ 3795) (hy : ps.prod ≠ 3927) (h : 3315 < ps.prod) :
    0 < signs kernel (ps.map coord) (-(2 * coord 2)) := by
  have hg := fun p hmem ↦ gaps (hp p hmem)
  match ps with
  | [] => simp at h
  | [a] =>
    simp at h
    exact field_pad (field_pad (field_small (by decide : 0 < 1) (by decide : 0 < 1)
      (by omega) (by omega)))
  | [a,b] =>
    have ha := hg a (by simp)
    have hb := hg b (by simp)
    simp at h
    exact field_pad (field_small (by decide : 0 < 1) (by omega) (by omega) (by simpa))
  | [a,b,c] =>
    have ha := hg a (by simp)
    have hb := hg b (by simp)
    have hc := hg c (by simp)
    exact field_small (by omega) (by omega) (by omega) (by simpa [mul_assoc] using h)
  | [a,b,c,d] =>
    have ha := hg a (by simp)
    have hb := hg b (by simp)
    have hc := hg c (by simp)
    have hd := hg d (by simp)
    have hdp := (hp d (by simp)).2
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at ho
    simp only [List.prod_cons, List.prod_nil, mul_one] at h hm hx hy
    by_cases h5 : 5 ≤ a
    · by_cases h17 : 17 ≤ d
      · exact field_5_7_11_17 h5 (by omega) (by omega) h17
      obtain ⟨rfl,rfl,rfl,rfl⟩ : a = 5 ∧ b = 7 ∧ c = 11 ∧ d = 13 := by omega
      contradiction
    obtain rfl : a = 3 := by omega
    by_cases h11 : 11 ≤ b
    · exact field_3_11_13_17 le_rfl h11 (by omega) (by omega)
    rcases (show b = 5 ∨ b = 7 by omega) with rfl | rfl
    · by_cases h17 : 17 ≤ c
      · exact field_3_5_17_19 le_rfl le_rfl h17 (by omega)
      rcases (show c = 7 ∨ c = 11 ∨ c = 13 by omega) with rfl | rfl | rfl
      · have hn : d ≠ 33 ∧ d ≠ 35 ∧ d ≠ 39 := by
          refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> revert hdp <;> decide
        exact field_3_5_7_41 le_rfl le_rfl le_rfl (by omega)
      · have hn : d ≠ 25 ∧ d ≠ 27 := by
          constructor <;> rintro rfl <;> revert hdp <;> decide
        exact field_3_5_11_29 le_rfl le_rfl le_rfl (by omega)
      · exact field_3_5_13_23 le_rfl le_rfl le_rfl (by omega)
    · by_cases h17 : 17 ≤ c
      · exact field_3_7_13_19 le_rfl le_rfl (by omega) (by omega)
      rcases (show c = 11 ∨ c = 13 by omega) with rfl | rfl
      · exact field_3_7_11_23 le_rfl le_rfl le_rfl (by omega)
      · exact field_3_7_13_19 le_rfl le_rfl le_rfl (by omega)
  | a::b::c::d::e::ys =>
    have ha := hg a (by simp)
    have hb := hg b (by simp)
    have hc := hg c (by simp)
    have hd := hg d (by simp)
    have he := hg e (by simp)
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at ho
    exact signs_append_pos (field_3_5_7_11_13 ha.1 (by omega) (by omega) (by omega)
      (by omega)) (ys.map coord)

end
end MathPapers.EulerIdonealNumbers.Central
