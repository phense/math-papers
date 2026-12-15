module

public import SignedAbelRemainder.Rank
public import SignedAbelRemainder.Signs
import Mathlib.Data.Nat.Squarefree

/-! # Bias, genuine oscillation and the missing orders -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

lemma mob_nonzero {n : ℕ} : mob n ≠ 0 ↔ Squarefree n := by
  unfold mob
  exact_mod_cast (ArithmeticFunction.moebius_ne_zero_iff_squarefree (n := n))

theorem active_iff {n : ℕ} (hn : 2 ≤ n) :
    coeff n ≠ 0 ↔ 2 ∣ n ∧ Squarefree (n/2) := by
  have hp : (0:ℝ) < ((n/2:ℕ):ℝ) := by exact_mod_cast (show 0 < n/2 by omega)
  constructor
  · intro h
    have he := active_even h
    rw [coeff,ite_eq_left he] at h
    exact ⟨he,mob_nonzero.mp (right_ne_zero_of_mul h)⟩
  · rintro ⟨he,hm⟩
    rw [coeff,ite_eq_left he]
    exact mul_ne_zero (neg_ne_zero.mpr hp.ne') (mob_nonzero.mpr hm)

lemma squarefree_double (d : ℕ) :
    Squarefree (2*d) ↔ Odd d ∧ Squarefree d := by
  simp only [Nat.squarefree_mul_iff,Nat.coprime_two_left,Nat.prime_two.squarefree,true_and]

/-- Exactly the orders 4d with odd squarefree d have oscillation but no bias. -/
theorem unbiased_active {n : ℕ} (hn : 2 ≤ n) :
    mob n = 0 ∧ coeff n ≠ 0 ↔ ∃ d : ℕ, n = 4*d ∧ Odd d ∧ Squarefree d := by
  rw [active_iff hn,← not_not (a := mob n = 0),show (¬mob n = 0) ↔ Squarefree n from mob_nonzero]
  constructor
  · rintro ⟨h,⟨j,rfl⟩,hj⟩
    rw [Nat.mul_div_cancel_left j (by decide : 0 < 2)] at hj
    have he : 2 ∣ j := by
      by_contra ht
      apply h
      rw [squarefree_double]
      exact ⟨by rw [Nat.odd_iff]; omega,hj⟩
    obtain ⟨d,rfl⟩ := he
    exact ⟨d,by ring,(squarefree_double d).mp hj⟩
  · rintro ⟨d,rfl,hd,hs⟩
    rw [show 4*d = 2*(2*d) by ring,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    refine ⟨?_,dvd_mul_right _ _,(squarefree_double d).mpr ⟨hd,hs⟩⟩
    rw [squarefree_double,Nat.odd_iff]
    omega

theorem absent_term {n : ℕ} (hn : 2 ≤ n) (hm : mob n = 0) (ha : coeff n = 0)
    (r u : ℝ) : T r n u = 0 := by
  by_cases he : 2 ∣ n
  · have hs : mob (n/2) = 0 := by
      by_contra h
      exact ((active_iff hn).mpr ⟨he,mob_nonzero.mp h⟩) ha
    simp [T,hm,he,hs]
  · simp [T,hm,he]

lemma model_bound (rh : RiemannHypothesis) (n : ℕ) (u : ℝ) :
    |model n u| ≤ n * Complex.ramanujanTau := by
  have hc : |coeff n| ≤ (n:ℝ) := by
    unfold coeff
    split
    · rw [abs_mul,abs_neg,Nat.abs_cast]
      refine (mul_le_of_le_one_right (Nat.cast_nonneg _) (mob_abs _)).trans ?_
      exact_mod_cast Nat.div_le_self n 2
    · simp
  rw [model,abs_mul]
  exact mul_le_mul hc (A_bound rh _ _) (abs_nonneg _) (Nat.cast_nonneg _)

/-- The uncentered remainder has the Möbius sign at every squarefree order. -/
theorem squarefree_sign (rh : RiemannHypothesis) {n : ℕ} (hn : 2 ≤ n) (hs : Squarefree n)
    {r : ℝ} (hr : 0 < r) (c : ℝ) :
    ∀ᶠ u in atTop, 0 < mob n * (D r c u - through r (n-1) u) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ht := profile_limit rh hr c hn
  filter_upwards [eventually_gt_atTop (0:ℝ),Metric.tendsto_nhds.mp ht 1 one_pos] with u hu he
  rw [dist_zero_right,Real.norm_eq_abs] at he
  have hR : |R r c n u| < n := by
    have hm := model_bound rh n u
    have hw := mul_le_mul_of_nonneg_left Complex.ramanujanTau_lt.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    linarith [abs_sub_abs_le_abs_sub (R r c n u) (model n u)]
  have hs' := scale_pos (speed n) r hu
  have hmo : |mob n| = 1 := by
    unfold mob
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hs
  have h := (abs_lt.mp (show |mob n * R r c n u| < n from by
    rw [abs_mul,hmo,one_mul]; exact hR)).1
  have hm : mob n ^ 2 = 1 := by rw [← sq_abs,hmo,one_pow]
  have hpos : 0 < mob n * (D r c u - through r (n-1) u) / scale (speed n) r u := by
    rw [R,mul_sub] at h
    rw [mul_left_comm (mob n) (n:ℝ) (mob n),← sq,hm,mul_one,← mul_div_assoc] at h
    linarith
  exact (div_pos_iff_of_pos_right hs').mp hpos

end
end MathPapers.SignedAbel
