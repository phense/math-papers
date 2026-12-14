module

public import VonKochPrimeError.ErrorTests
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# What changing the excess margin can detect

For sparse success only the upper power order matters. For eventual
success only the lower power order matters. In particular any fixed
logarithmic factor in the margin leaves both criteria unchanged.
-/

@[expose] public section
open Real Set Filter
open scoped Topology
open MathPapers.LindelofHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace MathPapers.VonKochPrimeError
noncomputable section

variable {ι : Type*} [Fintype ι] {D : DilationMix ι} {J q : ℕ} {β : ℝ} {M : ℕ → ℝ}

/-- Success at one base and regularity, with a prescribed margin.
For each admissible band and window some dilation breaks the excess. -/
def Succeeds (D : DilationMix ι) (q J : ℕ) (M : ℕ → ℝ) (k : ℝ) (b : ℕ) : Prop :=
  ∀ H, RegularH b (b^J) k H → ∀ W, LogWindow (log q) W →
    ∃ s ∈ H.carrier, primeSample (mixWindow D W) (log (Xval b (b^J))) (log s) (log b / 2)
      < log q + M b

/-- Exponents characterize the upper order without taking log of M. -/
def UpperOrder (M : ℕ → ℝ) (r : ℝ) : Prop :=
  (∀ a : ℝ, r < a → ∀ᶠ b : ℕ in atTop, M b ≤ exp (a * log b)) ∧
  (∀ a : ℝ, a < r → ∃ᶠ b : ℕ in atTop, exp (a * log b) ≤ M b)

def LowerOrder (M : ℕ → ℝ) (r : ℝ) : Prop :=
  (∀ a : ℝ, r < a → ∃ᶠ b : ℕ in atTop, M b ≤ exp (a * log b)) ∧
  (∀ a : ℝ, a < r → ∀ᶠ b : ℕ in atTop, exp (a * log b) ≤ M b)

private theorem small_margins_fail (hq : 1 < q) (hJ : 0 < J)
    (hl : 1/2 ≤ β) (vis : VisibleAbove D β) (hn : ¬ QuasiRiemannHypothesis β) :
    ∃ k a : ℝ, 0 < k ∧ (β-1)*edge J < a ∧ ∀ᶠ b : ℕ in atTop, ∀ M : ℕ → ℝ,
      M b ≤ exp (a * log b) → ¬ Succeeds D q J M k b := by
  rw [quasiRiemannHypothesis_iff] at hn
  push Not at hn
  obtain ⟨z,_,hr,hz,hβ⟩ := hn
  obtain ⟨γ,hγ,hγ'⟩ := exists_between hβ
  obtain ⟨k,hk,h⟩ := excess_at_rate D hJ hq (hl.trans hγ.le) hγ' hr
    (mul_ne_zero (zetaPrimeResidue_nonzero hr hz) (vis z hβ hr))
  refine ⟨k,(γ-1)*edge J,hk,mul_lt_mul_of_pos_right (sub_lt_sub_right hγ 1) (edge_pos J),?_⟩
  filter_upwards [h] with b hb
  obtain ⟨H,hH,W,hw,hex⟩ := hb
  intro M hm hs
  obtain ⟨s,hmem,hlt⟩ := hs H hH W hw
  linarith [hex s hmem,exp_pos ((γ-1)*edge J*log b)]

private theorem large_margins_pass (D : DilationMix ι) (hq : 1 < q) (hJ : 0 < J)
    (hl : 1/2 ≤ β) (hr : β < 1) (h : QuasiRiemannHypothesis β) {k : ℝ} (hk : 0 < k) :
    ∃ a : ℝ, a < (β-1)*edge J ∧ ∀ᶠ b : ℕ in atTop, ∀ M : ℕ → ℝ,
      exp (a * log b) ≤ M b → Succeeds D q J M k b := by
  have ht : ThetaBound β := h.exists_abs_theta_sub_self_le_rpow_mul_log_sq hl hr
  have hK : (β-1)*(edge J+k^2*J) < (β-1)*edge J :=
    mul_lt_mul_of_neg_left (lt_add_of_pos_right _ (by positivity)) (by linarith)
  obtain ⟨a,ha,ha'⟩ := exists_between hK
  refine ⟨a,ha',?_⟩
  filter_upwards [uniform_recovery hJ hr (ht.primeError (by linarith)) hk ha,
    eventually_ge_atTop q] with b hb hb'
  intro M hm H hH W hw
  obtain ⟨s,hs,hgood⟩ := hb H hH
  have hp : 0 < log q := log_pos (by exact_mod_cast hq)
  have he : log q ≤ log b := log_le_log (by positivity) (by exact_mod_cast hb')
  exact ⟨s,hs,(hgood _ hp he _ (logWindow_mix D hw)).trans_le (add_le_add_right hm _)⟩

theorem sparse_iff_of_upperOrder (hq : 1 < q) (hJ : 0 < J)
    (hl : 1/2 ≤ β) (hr : β < 1) (vis : VisibleAbove D β) (hm : UpperOrder M ((β-1)*edge J)) :
    (∀ k : ℝ, 0 < k → ∃ᶠ b : ℕ in atTop, Succeeds D q J M k b) ↔ QuasiRiemannHypothesis β := by
  constructor
  · intro test
    by_contra hn
    obtain ⟨k,a,hk,ha,he⟩ := small_margins_fail hq hJ hl vis hn
    obtain ⟨b,hb,hb',hu⟩ := ((test k hk).and_eventually (he.and (hm.1 a ha))).exists
    exact hb' M hu hb
  · intro h k hk
    obtain ⟨a,ha,he⟩ := large_margins_pass D hq hJ hl hr h hk
    exact ((hm.2 a ha).and_eventually he).mono fun _ hb => hb.2 M hb.1

theorem eventual_iff_of_lowerOrder (hq : 1 < q) (hJ : 0 < J)
    (hl : 1/2 ≤ β) (hr : β < 1) (vis : VisibleAbove D β) (hm : LowerOrder M ((β-1)*edge J)) :
    (∀ k : ℝ, 0 < k → ∀ᶠ b : ℕ in atTop, Succeeds D q J M k b) ↔ QuasiRiemannHypothesis β := by
  constructor
  · intro test
    by_contra hn
    obtain ⟨k,a,hk,ha,he⟩ := small_margins_fail hq hJ hl vis hn
    obtain ⟨b,hu,hb',hb⟩ := ((hm.1 a ha).and_eventually (he.and (test k hk))).exists
    exact hb' M hu hb
  · intro h k hk
    obtain ⟨a,ha,he⟩ := large_margins_pass D hq hJ hl hr h hk
    exact ((hm.2 a ha).and he).mono fun _ hb => hb.2 M hb.1


def logMargin (r A : ℝ) (b : ℕ) : ℝ := (b:ℝ) ^ r * (log b) ^ A

private theorem log_factor_le (A : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, (log b)^A ≤ (b:ℝ)^ε := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop A he).bound (show (0:ℝ) < 1 by norm_num)),
    eventually_gt_atTop 1] with b h hb
  have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hl : 0 < log b := log_pos (by exact_mod_cast hb)
  simpa only [Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos hl A),
    abs_of_pos (rpow_pos_of_pos hp ε),one_mul] using h

theorem logMargin_order (r A : ℝ) :
    UpperOrder (logMargin r A) r ∧ LowerOrder (logMargin r A) r := by
  have upper (a : ℝ) (ha : r < a) :
      ∀ᶠ b : ℕ in atTop, logMargin r A b ≤ exp (a*log b) := by
    filter_upwards [log_factor_le A (sub_pos.mpr ha),eventually_gt_atTop 0] with b h hb
    have hp : (0:ℝ) < b := by exact_mod_cast hb
    refine (mul_le_mul_of_nonneg_left h (rpow_pos_of_pos hp r).le).trans (le_of_eq ?_)
    rw [← rpow_add hp,add_sub_cancel, rpow_def_of_pos hp,mul_comm]
  have lower (a : ℝ) (ha : a < r) :
      ∀ᶠ b : ℕ in atTop, exp (a*log b) ≤ logMargin r A b := by
    filter_upwards [log_factor_le (-A) (sub_pos.mpr ha),eventually_gt_atTop 1] with b h hb
    have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hl : 0 < log b := log_pos (by exact_mod_cast hb)
    rw [logMargin,mul_comm a,← rpow_def_of_pos hp,← div_le_iff₀ (rpow_pos_of_pos hl _),
      div_eq_mul_inv,← rpow_neg hl.le]
    refine (mul_le_mul_of_nonneg_left h (rpow_pos_of_pos hp a).le).trans (le_of_eq ?_)
    rw [← rpow_add hp,add_sub_cancel]
  exact ⟨⟨upper,fun a ha => (lower a ha).frequently⟩,
    ⟨fun a ha => (upper a ha).frequently,lower⟩⟩

/-- Even an arbitrary real logarithmic power in the test margin gives
exactly the same pointwise prime-counting criterion. -/
theorem logarithmic_test_iff_count (A : ℝ) (hq : 1 < q) (hJ : 0 < J)
    (hl : 1/2 ≤ β) (hr : β < 1) (vis : VisibleAbove D β) :
    (∀ k : ℝ, 0 < k → ∃ᶠ b : ℕ in atTop,
      Succeeds D q J (logMargin ((β-1)*edge J) A) k b) ↔ CountBound β :=
  (sparse_iff_of_upperOrder hq hJ hl hr vis (logMargin_order _ _).1).trans
    ((rate_iff_quasi hq hJ hl hr vis).symm.trans (rate_iff_count hq hJ hl hr vis))

theorem eventual_logarithmic_test_iff_count (A : ℝ) (hq : 1 < q) (hJ : 0 < J)
    (hl : 1/2 ≤ β) (hr : β < 1) (vis : VisibleAbove D β) :
    (∀ k : ℝ, 0 < k → ∀ᶠ b : ℕ in atTop,
      Succeeds D q J (logMargin ((β-1)*edge J) A) k b) ↔ CountBound β :=
  (eventual_iff_of_lowerOrder hq hJ hl hr vis (logMargin_order _ _).2).trans
    ((rate_iff_quasi hq hJ hl hr vis).symm.trans (rate_iff_count hq hJ hl hr vis))

end
end MathPapers.VonKochPrimeError
