module

public import SignedAbelRemainder.Endpoint

/-! # Exact regrouping by exponential order -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

/-- At n = 2j the pole at n and the zeros at j have the same exponential order. -/
def T (r : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  mob n * I r n u - if 2 ∣ n then mob (n/2) * Z r (n/2) u else 0

def through (r : ℝ) (N : ℕ) (u : ℝ) : ℝ := ∑ n ∈ Finset.Icc 2 N, T r n u

private def keep (r : ℝ) (N j : ℕ) (u : ℝ) : ℝ :=
  I r j u - if 2*j ≤ N then Z r j u else 0

private lemma regroup (r : ℝ) {N : ℕ} (hN : 2 ≤ N) (u : ℝ) :
    through r N u = (∑ j ∈ Finset.Icc 1 N, mob j * keep r N j u) - I r 1 u := by
  have he : (∑ n ∈ Finset.Icc 2 N,
      if 2 ∣ n then mob (n/2) * Z r (n/2) u else 0) =
      ∑ j ∈ Finset.Icc 1 N, if 2*j ≤ N then mob j * Z r j u else 0 := by
    rw [← Finset.sum_filter,← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun j _ ↦ 2*j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter,Finset.mem_Icc] at hj ⊢
      omega
    · intro i _ j _ h; omega
    · intro n hn
      simp only [Finset.mem_filter,Finset.mem_Icc] at hn
      exact ⟨n/2, by simp only [Finset.mem_filter,Finset.mem_Icc]; omega,by omega⟩
    · intro j _
      rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  have hs : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext j
    simp only [Finset.mem_insert,Finset.mem_Icc]; omega
  unfold through T keep
  simp_rw [mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib]
  rw [he,hs]
  simp only [Finset.sum_insert (by simp : (1:ℕ) ∉ Finset.Icc 2 N)]
  have hm : mob 1 = 1 := by simp [mob]
  simp only [hm,one_mul]
  ring

private lemma keep_error (rh : RiemannHypothesis) {r : ℝ} (hr : 0 < r)
    (N : ℕ) {j : ℕ} (hj : 0 < j) :
    (fun u ↦ psiIntegral r j u - keep r N j u) =O[atTop] scale (speed (N+1)) r := by
  have ha := speed_pos (show 0 < N+1 by omega)
  have he := single_scale rh hr hj ha
  by_cases h : 2*j ≤ N
  · simpa only [keep,ite_eq_left h,sub_sub_eq_add_sub,add_sub_right_comm] using he
  · have hs : speed (2*j) ≤ speed (N+1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show N+1 ≤ 2*j by omega))
    have hz := (Z_bound rh hj r).trans (scale_mono hs r)
    simpa only [keep,ite_eq_right h,sub_zero,add_sub_cancel_right] using he.sub hz

lemma sum_bound {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (h : ∀ i ∈ s, f i =O[atTop] g) :
    (fun u ↦ ∑ i ∈ s, f i u) =O[atTop] g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsBigO.of_bound 0 (by simp)
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- The order N is arbitrary but fixed before passing to the limit. -/
theorem expansion (rh : RiemannHypothesis) {r : ℝ} (hr : 0 < r) (c : ℝ)
    {N : ℕ} (hN : 2 ≤ N) :
    (fun u ↦ D r c u - through r N u) =O[atTop] scale (speed (N+1)) r := by
  have h := sum_bound (Finset.Icc 1 N)
    (f := fun j u ↦ mob j * (psiIntegral r j u - keep r N j u))
    (fun j hj ↦ (keep_error rh hr N (Finset.mem_Icc.mp hj).1).const_mul_left _)
  refine (((const_scale (speed_pos (show 0 < N+1 by omega)) r c).add
    (weighted_tail r N)).add h).congr' ?_ .rfl
  filter_upwards [eventually_ge_atTop b] with u hu
  rw [integrated_inversion r c N hu,regroup r hN u]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  ring

/-- Argument x, lower limit 2, the original signed counting error. -/
theorem defect_expansion (rh : RiemannHypothesis) {N : ℕ} (hN : 2 ≤ N) :
    (fun x ↦ VonKochPrimeError.defect x - ∑ n ∈ Finset.Icc 2 N, T 2 n (log x))
      =O[atTop] (fun x : ℝ ↦ x ^ (1 / ((N:ℝ)+1)) / log x ^ 2) := by
  refine ((expansion rh (by norm_num : (0:ℝ) < 2) (2/b) hN).comp_tendsto
    tendsto_log_atTop).congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    have hp : 0 < x := by linarith
    simp only [Function.comp_apply,D_two (show b ≤ log x from log_le_log (by norm_num) hx),
      exp_log hp,through]
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    have hp : 0 < x := by linarith
    have hl := log_pos (one_lt_two.trans_le hx)
    simp only [Function.comp_apply,scale,speed,wt,rpow_neg hl.le,rpow_two,rpow_def_of_pos hp,
      Nat.cast_add,Nat.cast_one]
    rw [mul_comm _ (log x)]
    simp only [div_eq_mul_inv]

end
end MathPapers.SignedAbel
