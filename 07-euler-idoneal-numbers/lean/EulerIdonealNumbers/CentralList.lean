import EulerIdonealNumbers.Results
import EulerIdonealNumbers.Triples

/-!
# Classification from the quadratic sign condition

Only the two searches through 1848 enter this proof of completeness.
-/

namespace MathPapers.EulerIdonealNumbers.Central

theorem classification (h : CentralSign) (n : ℕ) : Idoneal n ↔ n ∈ euler :=
  ⟨fun hi ↦ (classification_initial (sharp_bounds h hi).1).mp hi, idoneal_of_mem⟩

theorem triples_classification (h : CentralSign) (n : ℕ) :
    _root_.Idoneal.IsIdoneal n ↔ n ∈ _root_.Idoneal.knownIdonealNumbers := by
  rw [← euler_eq_known, List.mem_toFinset]
  exact ⟨fun hi ↦ (classification h n).mp (of_triples hi), triples_of_mem⟩

theorem completeness (h : CentralSign) : _root_.Idoneal.IdonealCompletenessStatement :=
  fun n ↦ (triples_classification h n).mp

end MathPapers.EulerIdonealNumbers.Central
