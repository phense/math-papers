module

public import VonKochPrimeError.ChangeRates
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Transferring a rate through Abel summation in both directions

The jumps of the normalized prime count and of theta cancel exactly.
One can therefore compare right derivatives on a closed interval,
with no differentiability assumption at the primes. All exponents k
in this file are real, and the power β can be any positive number.
-/

@[expose] public section
open Real Set Filter Chebyshev Asymptotics
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

lemma error_pos {β k x : ℝ} (hx : 1 < x) : 0 < errorScale β k x :=
  mul_pos (rpow_pos_of_pos (by linarith) _) (rpow_pos_of_pos (log_pos hx) _)

lemma error_deriv (β k : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (errorScale β k) ((β+k/log x) * (errorScale β k x / x)) x := by
  have hp : 0 < x := by linarith
  have hl := log_pos hx
  refine ((Real.hasDerivAt_rpow_const (p := β) (Or.inl hp.ne')).mul
    ((Real.hasDerivAt_log hp.ne').rpow_const (p := k) (Or.inl hl.ne'))).congr_deriv ?_
  rw [errorScale,rpow_sub_one hp.ne',rpow_sub_one hl.ne']
  field_simp

lemma error_previous (β k : ℝ) {x : ℝ} (hx : 1 < x) :
    errorScale β (k-1) x = errorScale β k x / log x := by
  rw [errorScale,errorScale,rpow_sub_one (log_pos hx).ne',mul_div_assoc]

theorem error_previous_little (β k : ℝ) :
    errorScale β (k-1) =o[atTop] errorScale β k := by
  refine IsLittleO.of_bound fun C hC => ?_
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (1/C)),
    eventually_gt_atTop 1] with x hx hx'
  have hl := log_pos hx'
  have hh : 1 ≤ C * log x := by rw [mul_comm]; exact (div_le_iff₀ hC).mp hx
  rw [error_previous β k hx',norm_div,Real.norm_eq_abs (log x),abs_of_pos hl,
    div_le_iff₀ hl,mul_comm C,mul_assoc]
  exact le_mul_of_one_le_right (norm_nonneg _) hh

/-- A positive power absorbs integration in logarithmic time.
The dyadic variation of f need not be controlled separately. -/
theorem right_integral_rate {f D : ℝ → ℝ} {β k : ℝ} (hb : 0 < β)
    (hc : ∀ x : ℝ, 2 ≤ x → ContinuousOn f (Icc 2 x))
    (hd : ∀ x : ℝ, 2 ≤ x → HasDerivWithinAt f (D x) (Ici x) x)
    (h : D =O[atTop] (fun x => errorScale β k x / x)) :
    f =O[atTop] errorScale β k := by
  obtain ⟨C,hC,hc'⟩ := h.exists_pos
  have ht := ((tendsto_const_nhds (x := k)).div_atTop tendsto_log_atTop).const_add β
  rw [add_zero] at ht
  obtain ⟨X,hX⟩ := eventually_atTop.mp ((eventually_ge_atTop (2:ℝ)).and (hc'.bound.and
    (ht.eventually (lt_mem_nhds (show β/2 < β by linarith)))))
  have hx := (hX X le_rfl).1
  let B := max (C / (β/2)) (‖f X‖ / errorScale β k X)
  have he : C / (β/2) ≤ B := le_max_left ..
  have hB := lt_of_lt_of_le (by positivity) he
  have hi : ‖f X‖ ≤ B * errorScale β k X :=
    (div_le_iff₀ (error_pos (one_lt_two.trans_le hx))).mp (le_max_right ..)
  have hd' (t : ℝ) (ht : X ≤ t) :
      HasDerivAt (fun u => B * errorScale β k u)
        (B * ((β+k/log t) * (errorScale β k t / t))) t :=
    (error_deriv β k (one_lt_two.trans_le (hx.trans ht))).const_mul B
  refine IsBigO.of_bound B ?_
  filter_upwards [eventually_ge_atTop X] with x hx'
  rw [Real.norm_eq_abs (errorScale β k x),abs_of_pos (error_pos (one_lt_two.trans_le
    (hx.trans hx')))]
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := f) (f' := D) ((hc x (hx.trans hx')).mono (Icc_subset_Icc_left hx))
    (fun t ht => hd t (hx.trans ht.1)) (B := fun u => B * errorScale β k u)
    (B' := fun t => B * ((β+k/log t) * (errorScale β k t / t))) hi
    (fun t ht => (hd' t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hd' t ht.1).hasDerivWithinAt) ?_ ⟨hx',le_rfl⟩
  intro t ht
  have hp := one_lt_two.trans_le (hx.trans ht.1)
  have hu := (hX t ht.1).2
  have hg := div_pos (error_pos (β := β) (k := k) hp) (zero_lt_one.trans hp)
  refine hu.1.trans ?_
  rw [Real.norm_eq_abs,abs_of_pos hg,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (((div_le_iff₀ (by positivity : 0 < β/2)).mp he).trans
    (mul_le_mul_of_nonneg_left hu.2.le hB.le)) hg.le

def countError (c x : ℝ) : ℝ :=
  ((⌊x⌋₊.primeCounting:ℝ) - TauCeti.Real.logIntegral x - c) * log x

def abelError (c x : ℝ) : ℝ := (defect x - c) * log x

theorem abelError_eq (c : ℝ) {x : ℝ} (hx : 1 < x) :
    abelError c x = countError c x - (theta x - x) := by
  have hp := log_pos hx
  unfold abelError countError defect
  field_simp
  ring

private lemma defect_continuous (x : ℝ) (hx : 2 ≤ x) : ContinuousOn defect (Icc 2 x) := by
  have h := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_theta_sub_div_mul_log_sq hx) left_mem_uIcc
  rw [uIcc_of_le hx] at h
  exact ((continuousOn_const (c := 2 / log 2)).add h).congr fun t ht => defect_eq ht.1

theorem abel_right (c : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    HasDerivWithinAt (abelError c) (countError c x / (x * log x)) (Ici x) x := by
  have hx₀ : 0 < x := by linarith
  have hl := log_pos (one_lt_two.trans_le hx)
  refine (((right_defect hx).sub_const c).mul
    (Real.hasDerivAt_log hx₀.ne').hasDerivWithinAt).congr_deriv ?_
  unfold countError defect
  field_simp
  ring

variable {β k : ℝ}

/-- The forward Abel remainder saves one logarithm relative to
the assumed rate for theta. -/
theorem abel_of_theta (hb : 0 < β) (c : ℝ)
    (h : (fun x => theta x - x) =O[atTop] errorScale β k) :
    abelError c =O[atTop] errorScale β (k-1) := by
  have he : (fun x => defect x - c) =O[atTop] errorScale β (k-1-1) := by
    refine right_integral_rate (D := fun x => (theta x - x)/(x * log x^2)) hb
      (fun x hx => (defect_continuous x hx).sub continuousOn_const)
      (fun x hx => (right_defect hx).sub_const c) ?_
    obtain ⟨C,hC,hc⟩ := h.exists_pos
    refine IsBigO.of_bound C ?_
    filter_upwards [hc.bound,eventually_gt_atTop 1] with x hx hx'
    rw [error_previous β (k-1) hx',error_previous β k hx',norm_div,norm_mul,norm_pow,
      norm_div,norm_div,norm_div]
    refine (div_le_div_of_nonneg_right hx (by positivity)).trans_eq ?_
    ring
  obtain ⟨C,hC,hc⟩ := he.exists_pos
  refine IsBigO.of_bound C ?_
  filter_upwards [hc.bound,eventually_gt_atTop 1] with x hx hx'
  rw [error_previous β (k-1) hx',norm_div,← mul_div_assoc] at hx
  rw [abelError,norm_mul]
  exact (le_div_iff₀ (norm_pos_iff.mpr (log_pos hx').ne')).mp hx

/-- The reverse Abel remainder also saves one logarithm. -/
theorem abel_of_count (hb : 0 < β) {c : ℝ}
    (h : countError c =O[atTop] errorScale β k) :
    abelError c =O[atTop] errorScale β (k-1) := by
  refine right_integral_rate (D := fun x => countError c x / (x * log x)) hb
    (fun x hx => ((defect_continuous x hx).sub continuousOn_const).mul
      (continuousOn_id.log (fun t ht => by change t ≠ 0; linarith [ht.1])))
    (fun _ hx => abel_right c hx) ?_
  obtain ⟨C,hC,hc⟩ := h.exists_pos
  refine IsBigO.of_bound C ?_
  filter_upwards [hc.bound,eventually_gt_atTop 1] with x hx hx'
  rw [error_previous β k hx',norm_div,norm_mul,norm_div,norm_div]
  refine (div_le_div_of_nonneg_right hx (by positivity)).trans_eq ?_
  ring

private lemma abel_eventually (c : ℝ) :
    abelError c =ᶠ[atTop] fun x => countError c x - (theta x - x) :=
  (eventually_gt_atTop 1).mono fun _ hx => abelError_eq c hx

theorem count_theta_big_iff (hb : 0 < β) (c k : ℝ) :
    countError c =O[atTop] errorScale β k ↔
      (fun x => theta x - x) =O[atTop] errorScale β k := by
  constructor
  · intro h
    have hh := ((abel_of_count hb h).trans (error_previous_little β k).isBigO)
    rw [isBigO_congr (abel_eventually c) EventuallyEq.rfl] at hh
    simpa using h.sub hh
  · intro h
    have hh := ((abel_of_theta hb c h).trans (error_previous_little β k).isBigO)
    rw [isBigO_congr (abel_eventually c) EventuallyEq.rfl] at hh
    simpa using hh.add h

theorem count_theta_little_iff (hb : 0 < β) (c k : ℝ) :
    countError c =o[atTop] errorScale β k ↔
      (fun x => theta x - x) =o[atTop] errorScale β k := by
  constructor
  · intro h
    have hh := (abel_of_count hb h.isBigO).trans_isLittleO (error_previous_little β k)
    rw [isLittleO_congr (abel_eventually c) EventuallyEq.rfl] at hh
    simpa using h.sub hh
  · intro h
    have hh := (abel_of_theta hb c h.isBigO).trans_isLittleO (error_previous_little β k)
    rw [isLittleO_congr (abel_eventually c) EventuallyEq.rfl] at hh
    simpa using hh.add h

private lemma count_normalize (c β k C : ℝ) {x : ℝ} (hx : 1 < x) :
    ‖(⌊x⌋₊.primeCounting:ℝ) - TauCeti.Real.logIntegral x - c‖ ≤ C * ‖errorScale β (k-1) x‖ ↔
      ‖countError c x‖ ≤ C * ‖errorScale β k x‖ := by
  rw [countError,norm_mul,error_previous β k hx,norm_div,← mul_div_assoc,
    le_div_iff₀ (norm_pos_iff.mpr (log_pos hx).ne')]

/-- Every fixed offset c is allowed, including both standard choices
for the logarithmic integral. -/
theorem prime_count_big_iff (hb : 0 < β) (c k : ℝ) :
    (fun x => (⌊x⌋₊.primeCounting:ℝ) - TauCeti.Real.logIntegral x - c) =O[atTop]
      errorScale β (k-1) ↔ (fun x => theta x - x) =O[atTop] errorScale β k := by
  rw [← count_theta_big_iff hb c k,isBigO_iff,isBigO_iff]
  exact exists_congr fun C => eventually_congr
    ((eventually_gt_atTop 1).mono fun _ hx => count_normalize c β k C hx)

theorem prime_count_little_iff (hb : 0 < β) (c k : ℝ) :
    (fun x => (⌊x⌋₊.primeCounting:ℝ) - TauCeti.Real.logIntegral x - c) =o[atTop]
      errorScale β (k-1) ↔ (fun x => theta x - x) =o[atTop] errorScale β k := by
  rw [← count_theta_little_iff hb c k,isLittleO_iff,isLittleO_iff]
  exact forall_congr' fun C => forall_congr' fun _ => eventually_congr
    ((eventually_gt_atTop 1).mono fun _ hx => count_normalize c β k C hx)

end
end MathPapers.VonKochPrimeError.Single
