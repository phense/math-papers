import EulerIdonealNumbers.Quasi
import EulerIdonealNumbers.Sieve
import EulerIdonealNumbers.Triples
import PaperLib.NumberTheory.RiemannHypothesis.DirichletQuasi

/-!
# Real zeros forced by an addition to Euler's list

The finite part is the same residue sieve used by the split-prime proof.
-/

namespace MathPapers.EulerIdonealNumbers.Central

open TauCeti.Multiquadratic

theorem zero_of_extra {n : ℕ} (hi : Idoneal n) (hn : n ∉ euler) :
    ∃ m : ℕ, 34^4 ≤ m ∧ Idoneal m ∧ (n = m ∨ n = 4*m) ∧
      ∃ hd : Int.IsFundamentalDiscr (-((4*m : ℕ) : ℤ)),
        let := hd.neZero_natAbs
        ∃ β ∈ Set.Ioo (11/12 : ℝ) 1, (fundamentalDiscriminantCharCast ℂ _ hd).LFunction β = 0 := by
  have hn' : 34^4 ≤ n := le_of_not_gt fun h ↦ hn ((classification_below h).mp hi)
  obtain ⟨m,_,hmi,hs,hmod⟩ := hi.reduce (by omega) (by omega)
  have hm : 34^4 ≤ m := by
    by_contra! h
    have he : ∀ k ∈ euler, k ≤ 1848 := by decide +kernel
    have := he m ((classification_below h).mp hmi)
    omega
  have hd : Int.IsFundamentalDiscr (-((4*m : ℕ) : ℤ)) := by
    rw [show -((4*m : ℕ) : ℤ) = 4 * (-(m:ℤ)) by push_cast; ring, Int.isFundamentalDiscr_four_mul]
    exact ⟨Int.squarefree_natAbs.mp (by simpa using hs), by omega⟩
  exact ⟨m,hm,hmi,by omega,hd,zero_of_negative hd (by omega) _
    (negative_at_eleven_twelfths hmi hd (by split <;> omega))⟩

/-- Only the real interval for the indicated negative fundamental discriminants is needed. -/
theorem classification_of_real_nonvanishing
    (h : ∀ m : ℕ, 34^4 ≤ m → ∀ hd : Int.IsFundamentalDiscr (-((4*m : ℕ) : ℤ)),
      letI := hd.neZero_natAbs
      ∀ β ∈ Set.Ioo (11/12 : ℝ) 1, (fundamentalDiscriminantCharCast ℂ _ hd).LFunction β ≠ 0)
    (n : ℕ) : Idoneal n ↔ n ∈ euler := by
  refine ⟨fun hi ↦ ?_, idoneal_of_mem⟩
  by_contra hn
  obtain ⟨m,hm,_,_,hd,β,hβ,hz⟩ := zero_of_extra hi hn
  exact h m hm hd β hβ hz

theorem classification_of_quasi (h : GeneralizedQuasiRiemannHypothesis (11/12)) (n : ℕ) :
    Idoneal n ↔ n ∈ euler := by
  apply classification_of_real_nonvanishing
  intro m _ hd
  let := hd.neZero_natAbs
  intro β hβ
  exact h.LFunction_ne_zero _ (s := (β:ℂ)) hβ.1 (.inr (by simpa using hβ.2.ne))

theorem completeness_of_quasi (h : GeneralizedQuasiRiemannHypothesis (11/12)) :
    _root_.Idoneal.IdonealCompletenessStatement := by
  intro n hi
  rw [← euler_eq_known, List.mem_toFinset]
  exact (classification_of_quasi h n).mp (of_triples hi)

end MathPapers.EulerIdonealNumbers.Central
