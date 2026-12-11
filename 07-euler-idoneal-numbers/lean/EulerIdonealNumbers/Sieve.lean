module

public import EulerIdonealNumbers.List

/-!
# Excluding integers by periodic sets of residues

A bit in position n certifies the existence of a form. No primality test is
needed for the moduli. Coprimality of the first two coefficients suffices.
-/

public section

namespace MathPapers.EulerIdonealNumbers

theorem not_idoneal_of_dvd {n a b : ℕ} (hb : 0 < b) (ha : 2 * b < a)
    (hg : a.gcd (2 * b) = 1) (hl : a * a ≤ n) (hd : a ∣ n + b * b) :
    ¬ Idoneal n := by
  intro hi
  apply hi.2 a b ((n + b * b) / a)
  refine ⟨hb, ha, Nat.lt_of_mul_lt_mul_left (a := a) ?_, Nat.mul_div_cancel' hd, ?_⟩
  · rw [Nat.mul_div_cancel' hd]
    exact lt_of_le_of_lt hl (Nat.lt_add_of_pos_right (Nat.mul_pos hb hb))
  · rw [← Nat.gcd_assoc, hg, Nat.gcd_one_left]

private def unionBits (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => f x ||| unionBits f xs

private theorem bit_union {f : ℕ → ℕ} {xs : List ℕ} {n : ℕ}
    (h : (unionBits f xs).testBit n = true) : ∃ a ∈ xs, (f a).testBit n = true := by
  induction xs with
  | nil => simp [unionBits] at h
  | cons a xs ih =>
    rw [unionBits, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ha | hs
    · exact ⟨a, by simp, ha⟩
    · obtain ⟨b, hb, he⟩ := ih hs
      exact ⟨b, List.mem_cons_of_mem _ hb, he⟩

private def residues (a : ℕ) : ℕ :=
  unionBits (fun b ↦ if 0 < b ∧ a.gcd (2 * b) = 1 then 2 ^ ((a - b * b % a) % a)
    else 0) (List.range ((a + 1) / 2))

private def tile (a : ℕ) : ℕ → ℕ
  | 0 => residues a
  | k + 1 =>
    let t := tile a k
    t ||| (t <<< (a * 2 ^ k))

private theorem bit_tile {a k n : ℕ} (h : (tile a k).testBit n = true) :
    ∃ b, 0 < b ∧ 2 * b < a ∧ a.gcd (2 * b) = 1 ∧ a ∣ n + b * b := by
  induction k generalizing n with
  | zero =>
    rw [tile, residues] at h
    obtain ⟨b, hb, he⟩ := bit_union h
    rw [List.mem_range] at hb
    split at he
    next hg =>
      have ha : 0 < a := by omega
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at he
      refine ⟨b, hg.1, by omega, hg.2, Nat.dvd_iff_mod_eq_zero.mpr ?_⟩
      rw [← he, Nat.mod_add_mod, ← Nat.add_mod_mod _ (b * b),
        Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ ha)), Nat.mod_self]
    next => simp at he
  | succ k ih =>
    simp only [tile, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hn, h⟩
    · exact ih h
    obtain ⟨b, hp, hb, hg, hd⟩ := ih h
    refine ⟨b, hp, hb, hg, ?_⟩
    rw [show n + b * b = (n - a * 2 ^ k + b * b) + a * 2 ^ k by omega]
    exact Nat.dvd_add hd (Nat.dvd_mul_right a (2 ^ k))

private def moduli : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113]

-- At offset s the first usable position for a is max(0, a² - s).
-- If s ≥ a², discard the first (s - a²) mod a bits of the periodic mask instead.
private def sieve (s : ℕ) : ℕ :=
  unionBits (fun a ↦ (tile a (20 - a.log2) >>> ((s - a * a) % a)) <<< (a * a - s)) moduli

private theorem excluded {s i : ℕ} (h : (sieve s).testBit i = true) :
    ¬ Idoneal (s + i) := by
  obtain ⟨a, -, ha⟩ := bit_union h
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight] at ha
  obtain ⟨b, hp, hb, hg, hd⟩ := bit_tile ha.2
  apply not_idoneal_of_dvd hp hb hg (by omega)
  have he := Nat.mod_add_div (s - a * a) a
  have hd' := Nat.dvd_add hd (Nat.dvd_mul_right a (a + (s - a * a) / a))
  rw [Nat.mul_add] at hd'
  rw [show s + i + b * b =
    (s - a * a) % a + (i - (a * a - s)) + b * b + (a * a + a * ((s - a * a) / a)) by omega]
  exact hd'

private def checked (j : ℕ) : Bool :=
  let mask := 2 ^ 1000000 - 1
  (sieve (1849 + j * 1000000) &&& mask) == mask

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem coverage : (List.range 100).all checked = true := by
  decide +kernel

/-- Exact classification below the threshold of the analytic theorem. -/
theorem classification {n : ℕ} (h : n < 10 ^ 8) :
    Idoneal n ↔ n ∈ euler := by
  by_cases hs : n ≤ 1848
  · exact classification_initial hs
  refine ⟨fun hi ↦ ?_, idoneal_of_mem⟩
  let j := (n - 1849) / 1000000
  let i := (n - 1849) % 1000000
  have hj : j < 100 := by unfold j; omega
  have hi' : i < 1000000 := by unfold i; omega
  have he := List.all_eq_true.mp coverage j (List.mem_range.mpr hj)
  simp only [checked, beq_iff_eq] at he
  have hb := congrArg (fun x : ℕ ↦ x.testBit i) he
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi', Bool.and_true] at hb
  have hn : n = 1849 + j * 1000000 + i := by unfold j i; omega
  exact (excluded hb (hn ▸ hi)).elim

end MathPapers.EulerIdonealNumbers
