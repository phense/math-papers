module

public import VonKochPrimeError.MomentError

/-!
# Pointwise improvement from a fixed window

Only one triple at the unit interval containing x is needed to
test a rate uniformly. Reconstruction of an individual value from
a finite collection of these triples is in Readout.
-/

@[expose] public section
open Real Set Filter Chebyshev Asymptotics
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

/-- Direct interpretation of the square-root cost after normalization. -/
theorem bias_relative (rh : RiemannHypothesis) {x : ℝ} (hx : 200000000 ≤ x) :
    |(psi x - x)/x - bias x| ≤ 5/2 * (1/√x) := by
  have hx₀ : 0 < x := by linarith
  rw [div_sub' hx₀.ne',abs_div,abs_of_pos hx₀,div_le_iff₀ hx₀]
  refine (bias_psi rh hx).trans_eq ?_
  have h := sqrt_pos_of_pos hx₀
  field_simp
  rw [sq_sqrt hx₀.le]

def relative (x : ℝ) : ℝ := (psi x - x)/x

theorem residual_bound (rh : RiemannHypothesis) :
    (fun x => relative x - bias x) =O[atTop] (fun x => 1/√x) := by
  refine IsBigO.of_bound (5/2) ?_
  filter_upwards [eventually_ge_atTop 200000000] with x hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 1/√x)]
  exact bias_relative rh hx

private lemma unit_big {k : ℝ} (hk : 0 ≤ k) :
    (fun x => 1/√x) =O[atTop] scale k := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hx
  have hp := one_le_rpow hx hk
  have hl : 0 ≤ log x := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,scale,one_mul,abs_of_nonneg
    (by positivity : 0 ≤ 1/√x),abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right hp (sqrt_nonneg x)

private lemma unit_little {k : ℝ} (hk : 0 < k) :
    (fun x => 1/√x) =o[atTop] scale k := by
  refine IsLittleO.of_bound fun C hC => ?_
  have ht := (tendsto_rpow_atTop hk).comp tendsto_log_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (1/C)),eventually_gt_atTop 1] with x hx hl
  have hp := log_pos hl
  have hh : 1 ≤ C * log x ^ k := by
    rw [mul_comm]
    exact (div_le_iff₀ hC).mp hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,scale,abs_of_nonneg
    (by positivity : 0 ≤ 1/√x),abs_of_nonneg (by positivity),← mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (sqrt_nonneg x)

private lemma relative_bound (C k : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖relative x‖ ≤ C * ‖scale k x‖ ↔ ‖psi x - x‖ ≤ C * ‖√x * log x ^ k‖ := by
  have hs := sqrt_pos_of_pos hx
  rw [relative,scale,norm_div,norm_div,norm_mul,Real.norm_eq_abs x,abs_of_pos hx,
    Real.norm_eq_abs (√x),abs_of_pos hs,div_le_iff₀ hx]
  have he : C * (‖log x ^ k‖ / √x) * x = C * (√x * ‖log x ^ k‖) := by
    field_simp
    rw [sq_sqrt hx.le]
  rw [he]

private lemma observed_eventually {q : ℕ} (hq : 1 < q) :
    observed q =ᶠ[atTop] difference q bias := by
  filter_upwards [eventually_ge_atTop 1] with x hx
  exact observed_eq hq hx

/-- The equivalence includes k = 0. Littlewood oscillations rule out
the bound at this endpoint. -/
theorem observed_big_iff (rh : RiemannHypothesis) {q : ℕ} (hq : 1 < q) {k : ℝ} (hk : 0 ≤ k) :
    observed q =O[atTop] scale k ↔
      (fun x => psi x - x) =O[atTop] (fun x => √x * log x ^ k) := by
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hh := (residual_bound rh).trans (unit_big hk)
  have he : relative =O[atTop] scale k ↔
      (fun x => psi x - x) =O[atTop] (fun x => √x * log x ^ k) := by
    rw [isBigO_iff,isBigO_iff]
    exact exists_congr fun C => eventually_congr
      ((eventually_gt_atTop 0).mono fun _ hx => relative_bound C k hx)
  rw [← he,← isBigO_congr (observed_eventually hq).symm EventuallyEq.rfl,
    difference_big_iff hq' (scale_contracts hq' k) (bias_zero rh)]
  constructor
  · intro h
    simpa using hh.add h
  · intro h
    simpa using h.sub hh

/-- Any positive logarithmic power is allowed, including k = 2. -/
theorem observed_little_iff (rh : RiemannHypothesis) {q : ℕ} (hq : 1 < q) {k : ℝ} (hk : 0 < k) :
    observed q =o[atTop] scale k ↔
      (fun x => psi x - x) =o[atTop] (fun x => √x * log x ^ k) := by
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hh := (residual_bound rh).trans_isLittleO (unit_little hk)
  have he : relative =o[atTop] scale k ↔
      (fun x => psi x - x) =o[atTop] (fun x => √x * log x ^ k) := by
    rw [isLittleO_iff,isLittleO_iff]
    exact forall_congr' fun C => forall_congr' fun _ => eventually_congr
      ((eventually_gt_atTop 0).mono fun _ hx => relative_bound C k hx)
  rw [← he,← isLittleO_congr (observed_eventually hq).symm EventuallyEq.rfl,
    difference_little_iff hq' (scale_contracts hq' k) (bias_zero rh)]
  constructor
  · intro h
    simpa using hh.add h
  · intro h
    simpa using h.sub hh

end
end MathPapers.VonKochPrimeError.Single
