module

public import PaperLib.NumberTheory.Prime.Mersenne.Wagstaff
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Mersenne prime exponents

Historical predictions are propositions. The cube-root decomposition and moment
bounds are unconditional. Every proposed distribution input is an explicit premise.
The accompanying research note gives the sources and the exponent convention.
-/

public section

open Filter Topology PaperLib.Nat
noncomputable section
namespace MersennePrimes

/-- Endpoints in exponent space. Only the first endpoint is prime. -/
def boundary (n : ℕ) : ℝ := 2 ^ (2 ^ n : ℕ)

/-- Strict interval count. PaperLib counts strictly below its input, so remove 2 once. -/
def block (n : ℕ) : ℝ :=
  (mersennePrimeCount (boundary (n+1)) : ℝ) - mersennePrimeCount (boundary n) -
    (if n = 0 then 1 else 0)

def Zhou : Prop := ∀ n : ℕ, block n = (2 : ℝ) ^ (n+1) - 1

def Rate (c : ℝ) : Prop :=
  Tendsto (fun x : ℝ ↦ (mersennePrimeCount x : ℝ) / Real.log x)
    atTop (𝓝 (c / Real.log 2))

/-- The counting prediction, without the stronger probabilistic model. -/
def Gillies : Prop := Rate 2

theorem exp_gamma_lt_two : Real.exp Real.eulerMascheroniConstant < 2 := by
  rw [← Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
  exact Real.eulerMascheroniConstant_lt_two_thirds.trans (by linarith [Real.log_two_gt_d9])

theorem rate_unique {a b : ℝ} (ha : Rate a) (hb : Rate b) : a = b :=
  (div_left_inj₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne').mp
    (tendsto_nhds_unique ha hb)

theorem lpw_not_gillies (h : LenstraPomeranceWagstaffConjecture) : ¬ Gillies := by
  intro hg
  exact exp_gamma_lt_two.ne (rate_unique
    (a := Real.exp Real.eulerMascheroniConstant)
    (lenstraPomeranceWagstaffConjecture_iff_tendsto_div_log.mp h) hg)

/-- The excluded residue class in Ramanujan's note, in exponent notation. -/
def RamanujanExclusion : Prop := ∀ p : ℕ, IsMersennePrimeExponent p → p % 12 ≠ 11

theorem exponent107 : IsMersennePrimeExponent 107 := by
  rw [isMersennePrimeExponent_iff_mersenne_prime]
  exact lucas_lehmer_sufficiency 107 (by decide) (by norm_num)

theorem not_ramanujan : ¬ RamanujanExclusion :=
  fun h ↦ h 107 exponent107 (by decide)

theorem boundary_tendsto : Tendsto boundary atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2))

theorem endpoint_rate {c : ℝ} (h : Rate c) :
    Tendsto (fun n : ℕ ↦ (mersennePrimeCount (boundary n) : ℝ) / 2 ^ n) atTop (𝓝 c) := by
  have ht := ((show Tendsto _ _ _ from h).comp boundary_tendsto).mul_const (Real.log 2)
  have hl := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [div_mul_cancel₀ _ hl] at ht
  refine ht.congr' (Eventually.of_forall fun n ↦ ?_)
  simp only [Function.comp_apply, boundary, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

theorem block_rate {c : ℝ} (h : Rate c) :
    Tendsto (fun n : ℕ ↦ block n / 2 ^ n) atTop (𝓝 c) := by
  have ht := endpoint_rate h
  have hs := ((ht.comp (tendsto_add_atTop_nat 1)).mul_const 2).sub ht
  rw [show c * 2 - c = c by ring] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, block, ite_eq_right hn.ne', sub_zero, pow_succ]
  ring

theorem zhou_rate (h : Zhou) :
    Tendsto (fun n : ℕ ↦ block n / 2 ^ n) atTop (𝓝 2) := by
  have hi := tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have ht := (tendsto_const_nhds (x := (2 : ℝ))).sub hi
  rw [sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n ↦ ?_)
  simp only [Function.comp_apply, h n, pow_succ]
  field_simp

theorem lpw_not_zhou (h : LenstraPomeranceWagstaffConjecture) : ¬ Zhou := by
  intro hz
  exact exp_gamma_lt_two.ne (tendsto_nhds_unique
    (block_rate (c := Real.exp Real.eulerMascheroniConstant)
      (lenstraPomeranceWagstaffConjecture_iff_tendsto_div_log.mp h)) (zhou_rate hz))

/-- Alternation beginning with the three-term geometric sum 7. -/
def Tartaglia : Prop := ∀ n : ℕ, 3 ≤ n → ((mersenne n).Prime ↔ Odd n)

theorem not_tartaglia : ¬ Tartaglia := by
  intro h
  have hp := (h 9 (by decide)).mpr (by decide)
  exact (by norm_num : ¬ Nat.Prime 511) hp

/-- Count a fixed multiplier, including a prime Mersenne number equal to the divisor. -/
@[expose] def fixedCount (k : ℕ) (x : ℝ) : ℕ :=
  ((Finset.range ⌈x⌉₊).filter fun p ↦ p.Prime ∧ (2*k*p+1).Prime ∧
    2*k*p+1 ∣ mersenne p).card

/-- Qualitative part of the fixed-multiplier prediction. -/
def FixedGrowth : Prop := ∀ k : ℕ, 0 < k → k % 4 ≠ 2 →
  Tendsto (fixedCount k) atTop atTop

/-- Prime exponents surviving removal of all factors at most the cube root. -/
def survivors (x : ℝ) : Finset ℕ :=
  (Finset.range ⌈x⌉₊).filter fun p ↦ p.Prime ∧ mersenne p < (mersenne p).minFac ^ 3

/-- Survivors with an actual factor at most the square root. -/
def band (x : ℝ) : Finset ℕ :=
  (survivors x).filter fun p ↦ (mersenne p).minFac ^ 2 ≤ mersenne p

theorem cube_split (x : ℝ) :
    (band x).card + mersennePrimeCount x = (survivors x).card := by
  let f := fun p : ℕ ↦ (mersenne p).minFac ^ 2 ≤ mersenne p
  have he : ((survivors x).filter fun p ↦ ¬ f p) =
      ((Finset.range ⌈x⌉₊).filter (fun p ↦ p.Prime ∧ (mersenne p).Prime)) := by
    ext p
    simp only [survivors, Finset.mem_filter, f]
    constructor
    · rintro ⟨⟨hx, hp, _⟩, h⟩
      exact ⟨hx, hp, by_contra fun hc ↦ h (Nat.minFac_sq_le_self
        (mersenne_pos.mpr hp.pos) hc)⟩
    · rintro ⟨hx, hp, hm⟩
      rw [hm.minFac_eq]
      have h := hm.one_lt
      have h2 : mersenne p < mersenne p ^ 2 := by nlinarith
      have h3 : mersenne p < mersenne p ^ 3 := by
        exact h2.trans (pow_lt_pow_right₀ h (by decide))
      exact ⟨⟨hx, hp, h3⟩, h2.not_ge⟩
  have ht := Finset.card_filter_add_card_filter_not (s := survivors x) f
  rw [he] at ht
  exact ht

def Density (s : ℝ → Finset ℕ) (c : ℝ) : Prop :=
  Tendsto (fun x : ℝ ↦ ((s x).card : ℝ) / Real.log x) atTop (𝓝 c)

theorem rate_of_split {a b : ℝ} (ha : Density survivors a) (hb : Density band b) :
    Tendsto (fun x : ℝ ↦ (mersennePrimeCount x : ℝ) / Real.log x) atTop (𝓝 (a - b)) := by
  unfold Density at ha hb
  refine (ha.sub hb).congr' (Eventually.of_forall fun x ↦ ?_)
  rw [← cube_split x, Nat.cast_add, add_div, add_sub_cancel_left]

@[expose] def constantLPW : ℝ := Real.exp Real.eulerMascheroniConstant / Real.log 2

theorem lpw_of_split {b : ℝ} (ha : Density survivors (constantLPW + b))
    (hb : Density band b) : LenstraPomeranceWagstaffConjecture := by
  have ht := rate_of_split ha hb
  rw [add_sub_cancel_right] at ht
  exact lenstraPomeranceWagstaffConjecture_iff_tendsto_div_log.mpr ht

/-- A growing surplus along any sequence suffices. No convergence is assumed. -/
theorem infinite_of_surplus
    (h : ∀ k : ℕ, ∃ x : ℝ, (band x).card + k < (survivors x).card) :
    {p : ℕ | IsMersennePrimeExponent p}.Infinite := by
  intro hf
  obtain ⟨x, hx⟩ := h hf.toFinset.card
  have hle : mersennePrimeCount x ≤ hf.toFinset.card := by
    rw [mersennePrimeCount_def]
    refine Finset.card_le_card ?_
    intro p hp
    exact hf.mem_toFinset.mpr (Finset.mem_filter.mp hp).2
  rw [← cube_split x] at hx
  omega

/-- Weight the least prime factor by its fraction of the full logarithm. -/
def share (p : ℕ) : ℝ := Real.log (mersenne p).minFac / Real.log (mersenne p)

def moment (j : ℕ) (x : ℝ) : ℝ := ∑ p ∈ survivors x, share p ^ j

theorem share_pos {p : ℕ} (hp : p.Prime) : 0 < share p := by
  have hm := one_lt_mersenne.mpr hp.one_lt
  exact div_pos (Real.log_pos (by exact_mod_cast (Nat.minFac_prime hm.ne').one_lt))
    (Real.log_pos (by exact_mod_cast hm))

theorem share_of_prime {p : ℕ} (hp : (mersenne p).Prime) : share p = 1 := by
  rw [share, hp.minFac_eq, div_self (Real.log_pos (by exact_mod_cast hp.one_lt)).ne']

theorem share_le_half {p : ℕ} (hp : p.Prime) (hs : (mersenne p).minFac ^ 2 ≤ mersenne p) :
    share p ≤ 1 / 2 := by
  have hm := one_lt_mersenne.mpr hp.one_lt
  have hl : 0 < Real.log (mersenne p) := Real.log_pos (by exact_mod_cast hm)
  have hq : (0 : ℝ) < (mersenne p).minFac := by exact_mod_cast Nat.minFac_pos _
  have h := Real.log_le_log (pow_pos hq 2) (by exact_mod_cast hs :
    ((mersenne p).minFac : ℝ) ^ 2 ≤ mersenne p)
  rw [Real.log_pow] at h
  rw [share, div_le_iff₀ hl]
  norm_num at h
  linarith

theorem moment_split (j : ℕ) (x : ℝ) :
    moment j x = (mersennePrimeCount x : ℝ) + ∑ p ∈ band x, share p ^ j := by
  let f := fun p : ℕ ↦ (mersenne p).minFac ^ 2 ≤ mersenne p
  let t := (survivors x).filter (fun p ↦ ¬ f p)
  have hc : t.card = mersennePrimeCount x := by
    have hh : (band x).card + t.card = (survivors x).card :=
      Finset.card_filter_add_card_filter_not (s := survivors x) f
    exact Nat.add_left_cancel (hh.trans (cube_split x).symm)
  have he : ∑ p ∈ t, share p ^ j = (mersennePrimeCount x : ℝ) := by
    calc
      _ = ∑ _p ∈ t, (1 : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro p hp
        obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hp
        have hprime := (Finset.mem_filter.mp hs).2.1
        have hm : (mersenne p).Prime := by
          by_contra h
          exact hn (Nat.minFac_sq_le_self (mersenne_pos.mpr hprime.pos) h)
        rw [share_of_prime hm, one_pow]
      _ = _ := by simp [hc]
  rw [moment, ← Finset.sum_filter_add_sum_filter_not (survivors x) f, add_comm, ← he]
  rfl

theorem moment_bounds (j : ℕ) (x : ℝ) :
    (mersennePrimeCount x : ℝ) ≤ moment j x ∧
    moment j x ≤ mersennePrimeCount x + (band x).card * (1 / 2 : ℝ) ^ j := by
  rw [moment_split]
  constructor
  · refine le_add_of_nonneg_right (Finset.sum_nonneg fun p hp ↦ ?_)
    exact (pow_pos (share_pos (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1) j).le
  · refine add_le_add le_rfl ?_
    calc
      _ ≤ ∑ _p ∈ band x, (1 / 2 : ℝ) ^ j := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hs, hq⟩ := Finset.mem_filter.mp hp
        have hprime := (Finset.mem_filter.mp hs).2.1
        exact pow_le_pow_left₀ (share_pos hprime).le (share_le_half hprime hq) j
      _ = _ := by simp

/-- Consecutive moments bound the prime count without a bound on the number of composites. -/
theorem moment_squeeze (j : ℕ) (x : ℝ) :
    2 * moment (j+1) x - moment j x ≤ mersennePrimeCount x ∧
      (mersennePrimeCount x : ℝ) ≤ moment (j+1) x := by
  refine ⟨?_, (moment_bounds (j+1) x).1⟩
  have ht : 2 * (∑ p ∈ band x, share p ^ (j+1)) ≤ ∑ p ∈ band x, share p ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hs, hq⟩ := Finset.mem_filter.mp hp
    have hprime := (Finset.mem_filter.mp hs).2.1
    have hm := share_le_half hprime hq
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hm (pow_pos (share_pos hprime) j).le]
  rw [moment_split, moment_split]
  linarith

/-- Only iterated limits are needed. Each fixed moment may have its own threshold. -/
def MomentLaw (m : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, Tendsto (fun x : ℝ ↦ moment j x / Real.log x) atTop (𝓝 (m j))

theorem lpw_of_moments {m : ℕ → ℝ} (hm : MomentLaw m)
    (hc : Tendsto m atTop (𝓝 constantLPW)) : LenstraPomeranceWagstaffConjecture := by
  apply lenstraPomeranceWagstaffConjecture_iff_tendsto_div_log.mpr
  change Tendsto _ _ (𝓝 constantLPW)
  have hs := hc.comp (tendsto_add_atTop_nat 1)
  have hl := (hs.const_mul 2).sub hc
  rw [show 2 * constantLPW - constantLPW = constantLPW by ring] at hl
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨j, hj⟩ := (hl.eventually (lt_mem_nhds ha)).exists
    have ht := ((hm (j+1)).const_mul 2).sub (hm j)
    filter_upwards [ht.eventually (lt_mem_nhds hj), eventually_gt_atTop 1] with x hx hx1
    refine lt_of_lt_of_le hx ?_
    rw [← mul_div_assoc, ← sub_div]
    exact div_le_div_of_nonneg_right (moment_squeeze j x).1 (Real.log_pos hx1).le
  · intro b hb
    obtain ⟨j, hj⟩ := (hs.eventually (gt_mem_nhds hb)).exists
    filter_upwards [(hm (j+1)).eventually (gt_mem_nhds hj), eventually_gt_atTop 1] with x hx hx1
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (moment_squeeze j x).2 (Real.log_pos hx1).le) hx

/-- A one-sided test of two observables suffices even along a sparse subsequence. -/
theorem infinite_of_signed_moment (j : ℕ)
    (h : ∀ k : ℕ, ∃ x : ℝ, (k : ℝ) < 2 * moment (j+1) x - moment j x) :
    {p : ℕ | IsMersennePrimeExponent p}.Infinite := by
  apply infinite_of_surplus
  intro k
  obtain ⟨x, hx⟩ := h k
  have hh : k < mersennePrimeCount x := by
    exact_mod_cast hx.trans_le (moment_squeeze j x).1
  refine ⟨x, ?_⟩
  rw [← cube_split x]
  omega

theorem infinite_of_zhou (h : Zhou) :
    {p : ℕ | IsMersennePrimeExponent p}.Infinite := by
  apply infinite_of_surplus
  intro k
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    |>.eventually (eventually_gt_atTop ((k : ℝ) + 2))).exists
  have hb := h n
  unfold block at hb
  rw [pow_succ] at hb
  have hk : (k : ℝ) < mersennePrimeCount (boundary (n+1)) := by
    have h0 : (0 : ℝ) ≤ mersennePrimeCount (boundary n) := by positivity
    split at hb <;> linarith
  refine ⟨boundary (n+1), ?_⟩
  rw [← cube_split]
  have hnat : k < mersennePrimeCount (boundary (n+1)) := by exact_mod_cast hk
  omega

end MersennePrimes
