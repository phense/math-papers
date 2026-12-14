module

public import VonKochPrimeError.SquarePrecision
public import VonKochPrimeError.SingleCriterion

/-!
# Precision for the sign of a sampled prime sum

The sign alone tolerates much larger errors than recovery of the
pointwise error. Each fixed power uses the inverse square root scale
in its argument. Only the eventual error bound matters.
-/

@[expose] public section
open Real Set Filter
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

def Near (q a C : ℝ) (U : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, √((n:ℝ)^a) * |U n - primeSum q ((n:ℝ)^a)| ≤ C

variable {q a C : ℝ} {U : ℕ → ℝ}

lemma powers_grow (ha : 0 < a) : Tendsto (fun n : ℕ => (n:ℝ)^a) atTop atTop :=
  (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop

/-- Errors below the gap constant preserve the strict sign. -/
theorem Near.strict (h : Near q a C U) (hq : 1 < q) (ha : 0 < a)
    (hC : C < 2/5 * (√q-1)) (rh : RiemannHypothesis) :
    ∀ᶠ n in atTop, U n < log q := by
  filter_upwards [h,(powers_grow ha).eventually (eventually_ge_atTop q)] with n hn he
  have hh := primeSum_saving rh hq he
  exact lt_of_mul_lt_mul_left (by
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (U n - primeSum q ((n:ℝ)^a)))
      (sqrt_nonneg ((n:ℝ)^a))]) (sqrt_nonneg ((n:ℝ)^a))

theorem Near.rh (h : Near q a C U) (hq : 1 < q) (ha : 0 < a)
    (hu : ∀ᶠ n in atTop, U n ≤ log q) : RiemannHypothesis := by
  apply quasiRiemannHypothesis_half_iff.mp
  refine (primeSum_power_iff_quasi hq ha le_rfl (by norm_num)).mp ⟨|C|+1,by positivity,?_⟩
  filter_upwards [h,hu,eventually_gt_atTop 0] with n hn hs hn'
  have hp : (0:ℝ) < n := by exact_mod_cast hn'
  have hl : 0 < √((n:ℝ)^a) := by positivity
  have he : (n:ℝ)^(a*(1/2-1)) = 1/√((n:ℝ)^a) := by
    rw [show (1:ℝ)/2-1 = -(1/2) by ring,mul_neg,rpow_neg hp.le,
      rpow_mul hp.le,← sqrt_eq_rpow,one_div]
  rw [he,← mul_div_assoc,mul_one,← sub_le_iff_le_add',le_div_iff₀ hl]
  linarith [le_abs_self C,mul_le_mul_of_nonneg_left hs hl.le,
    mul_le_mul_of_nonneg_left (neg_le_abs (U n - primeSum q ((n:ℝ)^a))) hl.le]

theorem Near.sign_iff (h : Near q a C U) (hq : 1 < q) (ha : 0 < a)
    (hC : C < 2/5 * (√q-1)) :
    (∀ᶠ n in atTop, U n ≤ log q) ↔ VonKoch :=
  (show (∀ᶠ n in atTop, U n ≤ log q) ↔ RiemannHypothesis from
    ⟨h.rh hq ha,fun rh => (h.strict hq ha hC rh).mono fun _ ht => ht.le⟩).trans rh_iff_von_koch

/-- Data accurate enough for the reconstruction automatically meet
every positive tolerance for the sign. -/
theorem Accurate.near {M : ℝ} (h : Accurate q M U) (hC : 0 < C) : Near q 2 C U := by
  have ht := (tendsto_pow_atTop (α := ℝ) (by decide : (2:ℕ) ≠ 0)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (M/C)),eventually_gt_atTop 0] with n hn hp
  have hp' : (0:ℝ) < n := by exact_mod_cast hp
  have he := (div_le_iff₀ hC).mp (show M/C ≤ (n:ℝ)^2 from hn)
  rw [Real.rpow_two,Real.sqrt_sq hp'.le]
  refine (mul_le_mul_of_nonneg_left (h n hp) hp'.le).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left he hp'.le]

theorem Accurate.sign_iff {M : ℝ} (h : Accurate q M U) (hq : 1 < q) :
    (∀ᶠ n in atTop, U n ≤ log q) ↔ VonKoch := by
  have hs : 1 < √q := by simpa using sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hq
  exact (h.near (show 0 < (√q-1)/5 by linarith)).sign_iff hq (by norm_num) (by linarith)

/-- The order of the tolerance cannot be increased for arbitrary
perturbations. A large enough constant of that order can change
every sufficiently late sign. -/
theorem reversed_sign (rh : RiemannHypothesis) (hq : 1 < q) (ha : 0 < a)
    (hC : 10 * (√q-1) < C) :
    ∃ U : ℕ → ℝ, Near q a C U ∧ ∀ᶠ n in atTop, log q < U n := by
  let U (n : ℕ) := primeSum q ((n:ℝ)^a) + C / √((n:ℝ)^a)
  have hs : 1 < √q := by simpa using sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hq
  have hc : 0 < C := by linarith
  have hp : 0 < q := by linarith
  refine ⟨U,?_,?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    unfold U
    rw [add_sub_cancel_left,abs_of_pos (by positivity),mul_div_cancel₀ _ (by positivity)]
  · filter_upwards [(powers_grow ha).eventually (eventually_ge_atTop (200000000*q))]
      with n hn
    let x := (n:ℝ)^a
    have hx : 0 < x := (by positivity : 0 < 200000000*q).trans_le hn
    have he : 200000000 ≤ exp (log x - log q) := by
      rw [exp_sub,exp_log hx,exp_log hp,le_div_iff₀ hp]
      exact hn
    have hu := (scaled_gap rh (log_pos hq).le he).2
    rw [sample_log hq hx,exp_half,exp_half,exp_log hx,exp_log hp] at hu
    change log q < primeSum q x + C / √x
    rw [← sub_lt_iff_lt_add',lt_div_iff₀ (sqrt_pos_of_pos hx),mul_comm]
    exact hu.trans_lt hC

end
end MathPapers.VonKochPrimeError.Single
