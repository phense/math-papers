module

public import LindelofHypothesis.PrimeSample
import Mathlib.Analysis.Calculus.MeanValue

/-!
# One fixed window for the logarithmic prime measure

The difference of two shifted squared ramps has total periodized
mass one. Its translates telescope in the dilation variable. Its
derivative comes from the first Riesz mean of the prime measure.
-/

@[expose] public section
open Real Set Filter Finset
open scoped Topology
open MathPapers.LindelofHypothesis

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

def ramp (v : ℝ) : ℝ := max 0 (1 - exp (-v)) ^ 2

def rate (v : ℝ) : ℝ := 2 * max 0 (1 - exp (-v)) * exp (-v)

def window (P u : ℝ) : ℝ := ramp (-u) - ramp (-u-P)

lemma ramp_zero {v : ℝ} (hv : v ≤ 0) : ramp v = 0 := by
  have he := Real.one_le_exp_iff.mpr (neg_nonneg.mpr hv)
  rw [ramp,max_eq_left (sub_nonpos.mpr he)]
  norm_num

lemma rate_zero {v : ℝ} (hv : v ≤ 0) : rate v = 0 := by
  have he := Real.one_le_exp_iff.mpr (neg_nonneg.mpr hv)
  rw [rate,max_eq_left (sub_nonpos.mpr he),mul_zero,zero_mul]

lemma ramp_nonneg (v : ℝ) : 0 ≤ ramp v := sq_nonneg _

lemma ramp_le_one (v : ℝ) : ramp v ≤ 1 := by
  have h : max 0 (1 - exp (-v)) ≤ 1 := max_le zero_le_one (by linarith [exp_pos (-v)])
  exact (pow_le_pow_left₀ (le_max_left ..) h 2).trans_eq (one_pow _)

lemma rate_bounds (v : ℝ) : 0 ≤ rate v ∧ rate v ≤ 1/2 := by
  unfold rate
  constructor
  · positivity
  rcases le_total (1-exp (-v)) 0 with h|h
  · rw [max_eq_left h]
    norm_num
  rw [max_eq_right h]
  nlinarith [sq_nonneg (2*exp (-v)-1)]

private lemma square_posPart (x : ℝ) :
    HasDerivAt (fun t : ℝ => max 0 t ^ 2) (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [max_eq_left h.le,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    simp [max_eq_left ht.le]
  · rw [max_self,mul_zero,hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
    filter_upwards [gt_mem_nhds hc] with t ht
    simp only [max_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,
      smul_zero,Real.norm_eq_abs]
    rcases le_total t 0 with h|h
    · rw [max_eq_left h]
      norm_num
      positivity
    · rw [max_eq_right h,abs_of_nonneg (sq_nonneg t),abs_of_nonneg h,sq]
      exact mul_le_mul_of_nonneg_right ht.le h
  · rw [max_eq_right h.le]
    have he : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
      simpa using (hasDerivAt_id' x).fun_pow 2
    apply he.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht
    rw [max_eq_right ht.le]

theorem ramp_deriv (v : ℝ) : HasDerivAt ramp (rate v) v := by
  have hh : HasDerivAt (fun t : ℝ => 1-exp (-t)) (exp (-v)) v := by
    simpa using ((hasDerivAt_id' v).neg.exp).const_sub 1
  exact (square_posPart _).comp v hh

lemma ramp_monotone : Monotone ramp := by
  refine monotone_of_deriv_nonneg (fun v => (ramp_deriv v).differentiableAt) ?_
  intro v
  rw [(ramp_deriv v).deriv]
  exact (rate_bounds v).1

lemma ramp_lip (x y : ℝ) : |ramp x - ramp y| ≤ (1/2) * |x-y| := by
  have hd : ∀ t ∈ Set.univ, DifferentiableAt ℝ ramp t :=
    fun t _ => (ramp_deriv t).differentiableAt
  have hb : ∀ t ∈ Set.univ, ‖deriv ramp t‖ ≤ 1/2 := by
    intro t _
    rw [(ramp_deriv t).deriv,Real.norm_eq_abs,abs_of_nonneg (rate_bounds _).1]
    exact (rate_bounds _).2
  simpa only [Real.norm_eq_abs] using (convex_univ.norm_image_sub_le_of_norm_deriv_le hd hb
    (Set.mem_univ y) (Set.mem_univ x))

private lemma telescoping {f : ℤ → ℝ} (hf : Antitone f) (hn : ∀ i, 0 ≤ f i)
    (s : Finset ℤ) (b : ℤ) (hb : ∀ i ∈ s, b ≤ i) :
    ∑ i ∈ s, (f i - f (i+1)) ≤ f b := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty]
      exact hn _
    let i := s.min' h
    have hi : i ∈ s := min'_mem s h
    have h₁ : ∀ j ∈ s.erase i, i+1 ≤ j := by
      intro j hj
      have h₂ : i ≤ j := min'_le s j (mem_of_mem_erase hj)
      have h₃ := (mem_erase.mp hj).1
      omega
    rw [← sum_erase_add _ _ hi]
    linarith [ih (s.erase i) (erase_ssubset hi) (i+1) h₁,hf (hb i hi)]

/-- A fixed admissible window for every prescribed period, including log 2. -/
theorem admissible {P : ℝ} (hp : 0 < P) : LogWindow P (window P) := by
  constructor
  · intro x
    exact sub_nonneg.mpr (ramp_monotone (by linarith : -x-P ≤ -x))
  · intro x y
    have h₁ := (le_abs_self _).trans (ramp_lip (-x) (-y))
    have h₂ := (le_abs_self _).trans (ramp_lip (-y-P) (-x-P))
    rw [show -x - -y = y-x by ring,abs_sub_comm] at h₁
    rw [show -y-P-(-x-P) = x-y by ring] at h₂
    unfold window
    linarith
  · intro x s
    let f (i : ℤ) := ramp (-(x+i*P))
    have ha : Antitone f := by
      intro i j hij
      apply ramp_monotone
      have he : (i:ℝ) ≤ j := by exact_mod_cast hij
      linarith [mul_le_mul_of_nonneg_right he hp.le]
    obtain ⟨b,hb⟩ := s.finite_toSet.bddBelow
    refine le_trans (le_of_eq ?_) ((telescoping ha (fun _ => ramp_nonneg _) s b
      (fun i hi => hb (show i ∈ (s:Set ℤ) from hi))).trans (ramp_le_one _))
    apply sum_congr rfl
    intro i _
    rw [window]
    unfold f
    push_cast
    rw [show -(x + i*P)-P = -(x+((i:ℝ)+1)*P) by ring]


/-- The same prime weight as in the averaged tests of Paper 01. -/
def weight (n : ℕ) : ℝ := ((n:ℝ)-1)/(n:ℝ)^2 * log n

def accumulate (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' p : Nat.Primes, primeLogWeight p * h (t-log p.val)

def sample (P t : ℝ) : ℝ := accumulate ramp t - accumulate ramp (t-P)

lemma accumulate_summable {h : ℝ → ℝ} (hz : ∀ v ≤ 0, h v = 0) (t : ℝ) :
    Summable (fun p : Nat.Primes => primeLogWeight p * h (t-log p.val)) := by
  apply summable_of_hasFiniteSupport
  refine ((Set.finite_Iic ⌊exp t⌋₊).preimage Nat.Primes.coe_nat_injective.injOn).subset ?_
  intro p hp
  apply Nat.le_floor
  rw [← log_le_iff_le_exp (by exact_mod_cast p.prop.pos)]
  by_contra! hlt
  exact hp (mul_eq_zero.mpr (Or.inr (hz (t-log p.val) (by linarith))))

theorem accumulate_eq_right {h : ℝ → ℝ} (hz : ∀ v < 0, h v = 0) {t b : ℝ} (ht : t ≤ b) :
    accumulate h t = ∑ p ∈ ⌊exp b⌋₊.primesLE, weight p * h (t-log p) := by
  let S := (Set.Iic ⌊exp b⌋₊).preimage (fun p : Nat.Primes => p.val)
  have hfin : S.Finite := (Set.finite_Iic _).preimage Nat.Primes.coe_nat_injective.injOn
  have hs (p : Nat.Primes) : p ∈ hfin.toFinset ↔ p.val ≤ ⌊exp b⌋₊ := hfin.mem_toFinset
  calc
    _ = ∑ p ∈ hfin.toFinset, primeLogWeight p * h (t-log p.val) := by
      refine tsum_eq_sum fun p hp => ?_
      have he : b < log p.val := by
        by_contra! hle
        exact hp ((hs p).mpr (Nat.le_floor
          ((log_le_iff_le_exp (by exact_mod_cast p.prop.pos : (0:ℝ) < p.val)).mp hle)))
      rw [hz _ (by linarith),mul_zero]
    _ = _ := by
      refine sum_bij (fun p _ => p.val) ?_ ?_ ?_ ?_
      · exact fun p hp => Nat.mem_primesLE.mpr ⟨(hs p).mp hp,p.prop⟩
      · exact fun _ _ _ _ h => Nat.Primes.coe_nat_injective h
      · intro p hp
        obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hp
        exact ⟨⟨p,h₂⟩,(hs _).mpr h₁,rfl⟩
      · exact fun _ _ => rfl

theorem accumulate_eq {h : ℝ → ℝ} (hz : ∀ v ≤ 0, h v = 0) {t b : ℝ} (ht : t ≤ b) :
    accumulate h t = ∑ p ∈ ⌊exp b⌋₊.primesLE, weight p * h (t-log p) :=
  accumulate_eq_right (fun v hv => hz v hv.le) ht

theorem accumulate_deriv (t : ℝ) :
    HasDerivAt (accumulate ramp) (accumulate rate t) t := by
  have he : t ≤ t+1 := by linarith
  rw [accumulate_eq (fun _ => rate_zero) he]
  have h (p : ℕ) (_ : p ∈ ⌊exp (t+1)⌋₊.primesLE) :
      HasDerivAt (fun u : ℝ => weight p * ramp (u-log p)) (weight p * rate (t-log p)) t := by
    have hg := ((ramp_deriv _).comp t ((hasDerivAt_id' t).sub_const (log p))).const_mul (weight p)
    simpa only [Function.comp_def,mul_one] using hg
  refine (HasDerivAt.fun_sum h).congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds (show t < t+1 by linarith)] with u hu
  exact accumulate_eq (fun _ => ramp_zero) hu.le

lemma sample_continuous (P : ℝ) : Continuous (sample P) := by
  have h : Continuous (accumulate ramp) := continuous_iff_continuousAt.mpr fun t =>
    (accumulate_deriv t).continuousAt
  exact h.sub (h.comp (continuous_id.sub continuous_const))

theorem sample_eq (P t : ℝ) :
    sample P t = ∑' p : Nat.Primes, primeLogWeight p * window P (log p.val - t) := by
  rw [sample,accumulate,accumulate,← (accumulate_summable (fun _ => ramp_zero) t).tsum_sub
    (accumulate_summable (fun _ => ramp_zero) (t-P))]
  refine tsum_congr fun p => ?_
  rw [window,neg_sub,mul_sub,sub_right_comm t P]

theorem finite_sample {P : ℝ} (hp : 0 < P) (t : ℝ) :
    sample P t = ∑ p ∈ ⌊exp t⌋₊.primesLE,
      weight p * (ramp (t-log p) - ramp (t-P-log p)) := by
  rw [sample,accumulate_eq (fun _ => ramp_zero) (le_refl t),
    accumulate_eq (fun _ => ramp_zero) (show t-P ≤ t by linarith)]
  simp only [mul_sub,Finset.sum_sub_distrib]

/-- Every window evaluation is already a finite sample with the
original symmetric cutoff. The upper half contributes zero. -/
theorem hard_sample {P : ℝ} (hp : 0 < P) (t : ℝ) :
    sample P t = primeSample (window P) t 0 t := by
  rw [sample_eq,primeSample]
  apply tsum_congr
  intro p
  have hl := log_pos (show (1:ℝ) < p.val by exact_mod_cast p.prop.one_lt)
  rw [sampleTerm,add_zero]
  split
  · rfl
  next h =>
    have hu : t ≤ log p.val := by
      by_contra! h'
      exact h (abs_le.mpr ⟨by linarith,by linarith⟩)
    rw [window,ramp_zero (by linarith),ramp_zero (by linarith),sub_zero]

end
end MathPapers.VonKochPrimeError.Single
