module

public import OneSidedSmoothing.DualPointwise

/-!
# Finite dual witnesses for the continuous extremal problem
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


open Trial

variable {l : Vec} {b : ℤ} {N : ℕ} {c : ℕ → ℝ} {a : ℝ}

theorem Weights.dual_integral (hc : Weights N c) (hM : 0 < (total l:ℝ))
    (h : 2*(size l * size l) < b) (m : ℕ) :
    total l * (∫ t in Ioc 0 π, reduction N c t) ≤
      bins N c (fun i ↦ debit l (i+m)) +
      mean N c / (2 * total l) * debit (fee b l) l.length := by
  obtain ⟨hi,he⟩ := bins_integral (f := fun i ↦ cosine l (i+m))
    (fun i ↦ (cosine_integral _ _).1) N c
  obtain ⟨hi',he'⟩ := cosine_integral (fee b l) l.length
  have hh := integral_mono_ae (hc.reduction_integrable.const_mul (total l:ℝ))
    (hi.add (hi'.const_mul (mean N c / (2 * total l)))) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hc.dual_pointwise hM h m ht)
  rw [integral_const_mul,integral_add' hi (hi'.const_mul _),integral_const_mul,he,he'] at hh
  simpa only [(cosine_integral _ _).2] using hh

/-- All tests are against the individual bins. No sign condition on the
polynomial, PSD factorization or continuous feasibility check is required. -/
theorem dual_witness (ha : 0 < a) (hN : 6*a ≤ N) (hM : 0 < (total l:ℝ))
    (h : 2*(size l * size l) < b) {m : ℕ} {A B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ i < N, debit l (i+m) ≤ A+B*(i+1/2)) :
    log 4 + log a - (A+B*(a+1/(12*a)) + debit (fee b l) l.length / (2*total l)) / total l ≤
      seriesValue := by
  obtain ⟨c,⟨hc,hd,hs⟩,hj⟩ := family_upper ha hN
  have hg := hc.bins_le ht
  rw [bins_affine] at hg
  have he := hc.dual_integral hM h m
  have hl := mul_le_mul_of_nonneg_right hs hB
  refine le_trans ?_ hj
  rw [hc.grid_value hd]
  refine sub_le_sub_left ((div_le_div_iff₀ hd hM).mpr ?_) _
  calc
    _ ≤ mean N c*A + second N c*B/2 + mean N c / (2 * total l) *
         debit (fee b l) l.length := by linarith only [he,hg]
    _ ≤ mean N c*A + 2*mean N c*(a+1/(12*a))*B/2 + mean N c / (2 * total l) *
         debit (fee b l) l.length := by linarith only [hl]
    _ = _ := by ring

theorem oddSum_mono : Monotone oddSum := by
  apply monotone_nat_of_le_succ
  intro n
  rw [oddSum]
  exact le_add_of_nonneg_right (by positivity)

theorem oddSum_dyadic (n : ℕ) : oddSum (2^n) ≤ 2 + n := by
  have hstep (i j : ℕ) (hi : 0 < i) :
      oddSum (i+j) ≤ oddSum i + j/i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc,oddSum,Nat.cast_succ,add_div]
      have he : (2:ℝ)/(2*(↑(i+j):ℝ)+1) ≤ 1/i := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) j]
      linarith
  induction n with
  | zero => norm_num [oddSum]
  | succ n ih =>
    rw [pow_succ,mul_two,Nat.cast_succ]
    have he := hstep (2^n) (2^n) (by positivity)
    rw [div_self (by positivity)] at he
    linarith

theorem debit_size (l : Vec) {k m : ℕ} (hm : m ≤ 2^k) (hl : l.length ≤ m+2^k+1) :
    debit l m ≤ size l * (2+(k:ℝ)) := by
  refine (le_abs_self _).trans (dot_bound _ _ ?_)
  intro i hi
  have hj : 0 ≤ oddSum (gap i m) := (show 0 ≤ oddSum 0 by rw [oddSum]).trans
    (oddSum_mono (Nat.zero_le _))
  rw [abs_of_nonneg hj]
  exact (oddSum_mono (by unfold gap; omega : gap i m ≤ 2^k)).trans (oddSum_dyadic k)

theorem fee_size (l : Vec) (b : ℤ) {k : ℕ} (hl : l.length ≤ 2^k) :
    debit (fee b l) l.length ≤ size (fee b l) * (2+(k:ℝ)) := by
  apply debit_size _ hl
  simp only [fee,negative,List.length_map,correlate,multiply,length_unpack,List.length_cons,
    List.length_reverse]
  omega

end Histogram

end MathPapers.OneSidedSmoothing
