import EulerIdonealNumbers.List
import Weinberger.Statement

/-!
# The ternary criterion in Formal Conjectures

The assertion about distinct triples excludes even imprimitive forms. For the
65 listed numbers we therefore run a second, smaller check without a gcd test.
-/

namespace MathPapers.EulerIdonealNumbers

theorem of_triples {n : ℕ} (ht : _root_.Idoneal.IsIdoneal n) : Idoneal n := by
  refine ⟨ht.1, ?_⟩
  rintro a b c ⟨hb, ha, hc, he, -⟩
  obtain ⟨u, rfl⟩ : ∃ u, a = b + u := ⟨a - b, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, c = b + v := ⟨c - b, by omega⟩
  exact ht.2 ⟨b, u, v, hb, by omega, by omega, by nlinarith⟩

private def noTriple (n : ℕ) : Bool :=
  (List.range 50).all fun a ↦
    (List.range ((a + 1) / 2)).all fun b ↦
      decide (b = 0 ∨ n + b * b ≤ a * a ∨ (n + b * b) % a ≠ 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem noTriple_list : euler.all noTriple = true := by decide +kernel

theorem triples_of_mem {n : ℕ} (h : n ∈ euler) : _root_.Idoneal.IsIdoneal n := by
  refine ⟨(idoneal_of_mem h).1, ?_⟩
  rintro ⟨b, u, v, hb, hu, hv, he⟩
  have hn : n ≤ 1848 := (show ∀ m ∈ euler, m ≤ 1848 by decide +kernel) n h
  have ha : b + u < 50 := by nlinarith
  have ht := List.all_eq_true.mp noTriple_list n h
  have hc := List.all_eq_true.mp ht (b + u) (List.mem_range.mpr ha)
  have hd := List.all_eq_true.mp hc b (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq] at hd
  have heq : n + b * b = (b + u) * (b + v) := by nlinarith
  have hlt : (b + u) * (b + u) < n + b * b := by nlinarith
  have hm : (n + b * b) % (b + u) = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp ⟨b + v, heq⟩
  omega

set_option maxRecDepth 8192 in
theorem euler_eq_known : euler.toFinset = _root_.Idoneal.knownIdonealNumbers := by
  decide +kernel

end MathPapers.EulerIdonealNumbers
