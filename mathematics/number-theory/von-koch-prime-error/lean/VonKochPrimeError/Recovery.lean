module

public import VonKochPrimeError.Transport
public import PaperLib.NumberTheory.RiemannHypothesis.VonKoch
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Recovering the averaged tests from errors at the primes

The same dilation works for all windows, including windows and mixtures
chosen after seeing the band. The width of the band pays for the logarithms
in the pointwise estimate, even at the boundary exponent.
-/

@[expose] public section
open Real Set Filter Finset MeasureTheory Chebyshev
open scoped Topology
open MathPapers.LindelofHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace MathPapers.VonKochPrimeError
noncomputable section

/-- A pointwise estimate on the whole half-line, including all jumps. -/
def ThetaBound (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → |theta x - x| ≤ C * x ^ β * (log x) ^ 2

/-- A weaker input, with subpower losses and sampled only at primes. -/
def PrimeError (β : ℝ) : Prop :=
  ∀ γ : ℝ, β < γ → ∃ X : ℝ, ∀ p : Nat.Primes, X ≤ (p.val : ℝ) →
    |theta p.val - p.val| + log p.val ≤ (p.val : ℝ) ^ γ

variable {β : ℝ} {J q : ℕ}

theorem ThetaBound.primeError (h : ThetaBound β) (hb : 0 ≤ β) : PrimeError β := by
  obtain ⟨C,hC,h⟩ := h
  intro γ hγ
  have he := ((isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr hγ)).const_mul_left
    (C+1)).bound (show (0:ℝ) < 1 by norm_num)
  obtain ⟨X,hX⟩ := eventually_atTop.1 (he.and (tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ))))
  refine ⟨X,fun p hp => ?_⟩
  let x : ℝ := p.val
  have hx : 2 ≤ x := by unfold x; exact_mod_cast p.prop.two_le
  have hx' : 0 < x := by linarith
  obtain ⟨he',hl⟩ := hX x hp
  change 1 ≤ log x at hl
  have hxβ : 1 ≤ x ^ β := one_le_rpow (by linarith) hb
  have hh : (C+1) * (log x)^2 ≤ x ^ (γ-β) := by
    simpa only [Real.rpow_two,Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ (C+1) * log x ^ 2 by positivity),abs_of_pos (rpow_pos_of_pos hx' _),one_mul]
      using he'
  have hg : x ^ γ = x ^ (γ-β) * x ^ β := by rw [← rpow_add hx',sub_add_cancel]
  have hlog : log x ≤ (log x)^2 * x ^ β :=
    le_trans (by nlinarith : log x ≤ (log x)^2) (le_mul_of_one_le_right (sq_nonneg _) hxβ)
  change |theta x - x| + log x ≤ x ^ γ
  rw [hg]
  linarith [h x hx,mul_le_mul_of_nonneg_right hh (rpow_pos_of_pos hx' β).le]

private theorem transport_margin {K r : ℝ} (hr : r < K) (hr' : r < 0) :
    ∀ᶠ b : ℕ in atTop, exp (r*log b) ≤ 1/2 ∧
      ∀ P : ℝ, 0 < P → P ≤ log b →
        (1+exp (r*log b)) * (P + (2*(log b/2)+2) * (2*exp (r*log b))) <
          P + exp (K*log b) := by
  have hbase : Tendsto (fun b : ℕ => log b) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := tendsto_exp_atBot.comp (hbase.const_mul_atTop_of_neg hr')
  have hg := ((isLittleO_log_rpow_atTop (sub_pos.mpr hr)).const_mul_left
    8).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [hsmall.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    tendsto_natCast_atTop_atTop.eventually hg, hbase.eventually (eventually_ge_atTop 2),
    eventually_gt_atTop 0] with b he h hl hb
  change 2 ≤ log b at hl
  change exp (r*log b) < 1/2 at he
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have h8 : 8 * log b ≤ exp ((K-r)*log b) := by
    rw [mul_comm (K-r),← rpow_def_of_pos hb']
    simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ 8*log b by linarith),
      abs_of_pos (rpow_pos_of_pos hb' _),one_mul] using h
  let η := exp (r*log b)
  have he' : 0 < η := exp_pos _
  have hx : 8 * log b * η ≤ exp (K*log b) := by
    refine (mul_le_mul_of_nonneg_right h8 he'.le).trans (le_of_eq ?_)
    unfold η
    rw [← exp_add]
    congr 1
    ring
  refine ⟨he.le,fun P _ hP => ?_⟩
  change (1+η) * (P+(2*(log b/2)+2)*(2*η)) < P + exp (K*log b)
  have ht : (1+η)*((2*(log b/2)+2)*(2*η)) ≤ (3/2)*((2*log b)*(2*η)) := by
    have hh : η < 1/2 := he
    have hl' : 0 < log b := by linarith
    gcongr <;> linarith
  linarith [mul_le_mul_of_nonneg_right hP he'.le,mul_pos (show 0 < log b by linarith) he']


/-- Recovery is uniform in the period up to log b. It holds with any
exponent strictly larger than the one at the first possible prime for
the chosen dilation. The window can be picked after the dilation. -/
theorem uniform_recovery (hJ : 0 < J) (hb : β < 1) (h : PrimeError β)
    {k : ℝ} (hk : 0 < k) {K : ℝ} (hK : (β-1)*(edge J+k^2*J) < K) :
    ∀ᶠ b : ℕ in atTop, ∀ H, RegularH b (b^J) k H →
      ∃ s ∈ H.carrier, ∀ P : ℝ, 0 < P → P ≤ log b → ∀ W, LogWindow P W →
        primeSample W (log (Xval b (b^J))) (log s) (log b / 2) <
          P + exp (K*log b) := by
  let A := edge J + k^2*J
  have ha : 0 < A := add_pos_of_pos_of_nonneg (edge_pos _) (by positivity)
  have hc : β < 1 + K/A := by linarith [(lt_div_iff₀ ha).mpr hK]
  obtain ⟨γ,hγ,hu⟩ := exists_between (lt_min hb hc)
  obtain ⟨hu₁,hu₂⟩ := lt_min_iff.mp hu
  let r := (γ-1)*A
  have hr : r < K := (lt_div_iff₀ ha).mp (by linarith : γ-1 < K/A)
  have hr' : r < 0 := mul_neg_of_neg_of_pos (by linarith) ha
  obtain ⟨X,hX⟩ := h γ hγ
  have hbase : Tendsto (fun b : ℕ => log b) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1,transport_margin hr hr',
    (tendsto_exp_atTop.comp (hbase.const_mul_atTop ha)).eventually
      (eventually_ge_atTop X)] with b hb' he hx
  intro H hH
  obtain ⟨s,hs,hlog⟩ := regular_dilation hb' hJ hk hH
  refine ⟨s,hs,fun P hp hp' W hw => ?_⟩
  have hl : 0 < log b := log_pos (by exact_mod_cast hb')
  refine lt_of_le_of_lt (primeSample_le_of_theta hp (by positivity) (exp_pos _).le he.1
    ?_ hw) (he.2 P hp hp')
  intro p hcut
  have ht : A * log b ≤ log p.val := by
    rw [log_scale] at hcut
    unfold A
    linarith [(abs_le.mp hcut).1]
  have hp₀ : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
  have hpx : X ≤ (p.val:ℝ) := le_trans hx ((exp_le_exp.mpr ht).trans (exp_log hp₀).le)
  refine (hX p hpx).trans ?_
  calc
    _ = exp ((γ-1)*log p.val) * p.val := by
      rw [rpow_def_of_pos hp₀]
      rw [show log p.val * γ = (γ-1)*log p.val + log p.val by ring,exp_add,exp_log hp₀]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hp₀.le
      apply exp_le_exp.mpr
      unfold r
      rw [mul_assoc]
      exact mul_le_mul_of_nonpos_left ht (by linarith)

/-- Eventual success for every fixed mixture. -/
theorem eventual_of_primeError {ι : Type*} [Fintype ι] (D : DilationMix ι)
    (hq : 1 < q) (hJ : 0 < J) (hb : β < 1) (h : PrimeError β) :
    EventuallyPassesRate D q J β := by
  intro k hk
  have hK : (β-1)*(edge J+k^2*J) < (β-1)*edge J :=
    mul_lt_mul_of_neg_left (lt_add_of_pos_right _ (by positivity)) (by linarith)
  filter_upwards [uniform_recovery hJ hb h hk hK,eventually_ge_atTop q] with b htest hq'
  intro H hH he
  obtain ⟨s,hs,hu⟩ := htest H hH
  obtain ⟨W,hw,hex⟩ := he
  have hq₀ : 0 < log q := log_pos (by exact_mod_cast hq)
  have hq₁ : log q ≤ log b := log_le_log (by positivity) (by exact_mod_cast hq')
  have hv := hu _ hq₀ hq₁ _ (logWindow_mix D hw)
  linarith [hex s hs,exp_pos ((β-1)*edge J*log b)]

end
end MathPapers.VonKochPrimeError
