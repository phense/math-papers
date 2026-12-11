module

public import EulerIdonealNumbers.List
import all EulerIdonealNumbers.Sieve

/-!
# An independent finite classification below 10⁸

The global proof in Core does not import this module. This comparison uses
all 29 moduli in the sieve and retains the original GRH-free range.
-/

public section

namespace MathPapers.EulerIdonealNumbers

private def checked (j : ℕ) : Bool :=
  let mask := 2 ^ 1000000 - 1
  (sieve 20 moduli (1849 + j * 1000000) &&& mask) == mask

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem coverage : (List.range 100).all checked = true := by
  decide +kernel

/-- GRH-free classification through 99,999,999. The analytic proof only uses classification_below. -/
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
