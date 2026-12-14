module

public import VonKochPrimeError.GapRecurrence
public import VonKochPrimeError.NoisyPowers

/-!
# The exact tolerance for one sign on powers of integers

Every fixed power has the same threshold. Its defining infimum
ranges over a single absolutely convergent wave on the real line.
The threshold itself is admissible because the contribution of
prime cubes is positive and larger than the error.
-/

@[expose] public section
open Real Set Filter
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

def threshold (q : ℝ) : ℝ := sInf (range (profile (log q)))

/-- All sufficiently late signs must be strictly correct, for
every sequence meeting the stated eventual accuracy. -/
def Stable (q a C : ℝ) : Prop :=
  ∀ U : ℕ → ℝ, Near q a C U → ∀ᶠ n in atTop, U n < log q

variable {q a C : ℝ}

lemma profile_bdd (rh : RiemannHypothesis) (hq : 1 < q) :
    BddBelow (range (profile (log q))) := by
  refine ⟨(8/3-4*Complex.ramanujanTau) * (exp (log q/2)-1),?_⟩
  rintro _ ⟨t,rfl⟩
  exact (profile_bounds rh (log_pos hq).le t).1

lemma threshold_le (rh : RiemannHypothesis) (hq : 1 < q) (t : ℝ) :
    threshold q ≤ profile (log q) t :=
  csInf_le (profile_bdd rh hq) (mem_range_self t)

theorem threshold_bounds (rh : RiemannHypothesis) (hq : 1 < q) :
    (8/3-4*Complex.ramanujanTau) * (√q-1) ≤ threshold q ∧
    threshold q ≤ (8/3+4*Complex.ramanujanTau) * (√q-1) := by
  have he : exp (log q / 2) = √q := by rw [exp_half,exp_log (by linarith : 0 < q)]
  rw [← he]
  constructor
  · apply le_csInf (range_nonempty _)
    rintro _ ⟨t,rfl⟩
    exact (profile_bounds rh (log_pos hq).le t).1
  · exact (threshold_le rh hq 0).trans (profile_bounds rh (log_pos hq).le 0).2

theorem threshold_pos (rh : RiemannHypothesis) (hq : 1 < q) : 0 < threshold q := by
  have hs : 1 < √q := by simpa using sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hq
  exact lt_of_lt_of_le (mul_pos (by linarith [Complex.ramanujanTau_lt]) (sub_pos.mpr hs))
    (threshold_bounds rh hq).1

theorem threshold_strict (rh : RiemannHypothesis) (hq : 1 < q) :
    ∀ᶠ x in atTop, threshold q < √x * (log q - primeSum q x) := by
  filter_upwards [tendsto_log_atTop.eventually (profile_lt_scaled rh (log_pos hq)),
    eventually_gt_atTop 0] with x hx hx'
  rw [← scaled_log hq hx']
  exact (threshold_le rh hq _).trans_lt hx

/-- A pointwise margin on any power sequence cannot exceed the
minimum limit level. Return times hold for the same q as the data. -/
theorem le_threshold_of_margin (rh : RiemannHypothesis) (hq : 1 < q) (ha : 0 < a)
    (h : ∀ᶠ n in atTop, C ≤ powerGap q a n) : C ≤ threshold q := by
  refine le_csInf (range_nonempty _) ?_
  rintro _ ⟨t,rfl⟩
  obtain ⟨n,hn,hs⟩ := power_return rh ha t
  exact ge_of_tendsto (hs q hq) (hn.eventually h)

theorem margin_iff (hq : 1 < q) (ha : 0 < a) (hC : 0 ≤ C) :
    (∀ᶠ n in atTop, C ≤ powerGap q a n) ↔ RiemannHypothesis ∧ C ≤ threshold q := by
  constructor
  · intro h
    have hu : ∀ᶠ n : ℕ in atTop, primeSum q ((n:ℝ)^a) ≤ log q := by
      filter_upwards [h,eventually_gt_atTop 0] with n hn hn'
      have hn₀ : (0:ℝ) < n := by exact_mod_cast hn'
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hC.trans hn)
        (by positivity : 0 < √((n:ℝ)^a)))
    have rh := (primeSum_iff_rh hq ha).mp hu
    exact ⟨rh,le_threshold_of_margin rh hq ha h⟩
  · rintro ⟨rh,hh⟩
    exact ((powers_grow ha).eventually (threshold_strict rh hq)).mono fun _ he =>
      hh.trans he.le

def upperData (q a C : ℝ) (n : ℕ) : ℝ :=
  primeSum q ((n:ℝ)^a) + C / √((n:ℝ)^a)

lemma upperData_near (q a : ℝ) (hC : 0 ≤ C) : Near q a C (upperData q a C) := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [upperData,add_sub_cancel_left,abs_of_nonneg (by positivity),
    mul_div_cancel₀ _ (by positivity)]

lemma upperData_sign {n : ℕ} (hn : 0 < n) :
    upperData q a C n ≤ log q ↔ C ≤ powerGap q a n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [upperData,powerGap,← le_sub_iff_add_le',div_le_iff₀ (by positivity),mul_comm (log q - _)]

/-- Both the necessity and sufficiency include equality at the
infimum. Neither implication imports the arithmetic comparison. -/
theorem stable_iff (hq : 1 < q) (ha : 0 < a) (hC : 0 ≤ C) :
    Stable q a C ↔ RiemannHypothesis ∧ C ≤ threshold q := by
  constructor
  · intro h
    apply (margin_iff hq ha hC).mp
    filter_upwards [h _ (upperData_near q a hC),eventually_gt_atTop 0] with n hn hn'
    exact (upperData_sign hn').mp hn.le
  · rintro ⟨rh,hh⟩ U h
    filter_upwards [h,(powers_grow ha).eventually (threshold_strict rh hq)] with n hn he
    exact lt_of_mul_lt_mul_left (by
      linarith [mul_le_mul_of_nonneg_left (le_abs_self (U n - primeSum q ((n:ℝ)^a)))
        (sqrt_nonneg ((n:ℝ)^a))]) (sqrt_nonneg ((n:ℝ)^a))

theorem above_threshold (hq : 1 < q) (ha : 0 < a) (hC : 0 ≤ C) (hh : threshold q < C) :
    Near q a C (upperData q a C) ∧ ∃ᶠ n in atTop, log q < upperData q a C n := by
  refine ⟨upperData_near q a hC,?_⟩
  by_contra hn
  rw [not_frequently] at hn
  push Not at hn
  apply hh.not_ge
  refine ((margin_iff hq ha hC).mp ?_).2
  filter_upwards [hn,eventually_gt_atTop 0] with n he hn'
  exact (upperData_sign hn').mp he

end
end MathPapers.VonKochPrimeError.Single
