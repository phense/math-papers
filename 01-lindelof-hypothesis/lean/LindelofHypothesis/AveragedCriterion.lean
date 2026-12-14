module

public import LindelofHypothesis.DominantAverage
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale

/-! # A prime sum criterion for Lindelöf -/

@[expose] public section
open Real Set Filter Metric Finset
open scoped Topology ComplexConjugate
namespace MathPapers.LindelofHypothesis
noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Selection
variable {ι : Type*} [Fintype ι] (D : DilationMix ι)

/-- The same test function has to work at every dilation of the band. -/
def AveragedExcess (q b m : ℕ) (H : Primes.Band) : Prop :=
  ∃ W, LogWindow (log q) W ∧ ∀ s ∈ H.carrier,
    log q + 2 * ((b:ℝ) / m) ≤
      primeSample (mixWindow D W) (log (Xval b m)) (log s) (log b / 2)

/-- A sparse sequence of exponents suffices. For each exponent and
each regularity constant one may choose a new sequence of scales. -/
def AveragedPrimeTest (q : ℕ) : Prop :=
  ∃ᶠ J : ℕ in atTop, ∀ k : ℝ, 0 < k →
    ∃ᶠ b : ℕ in atTop, ∀ H, RegularH b (b^J) k H → ¬ AveragedExcess D q b (b^J) H

/-- Conversion at a single integer scale using the margins of the
OpenAI selection argument. -/
theorem averaged_excess_at_scale {J b q : ℕ} (hb : 4 ≤ b) {W : ℝ → ℝ}
    (hw : LogWindow (log q) W) {H : Primes.Band}
    (hu : ∀ s ∈ H.carrier, boostedSample D W (log q) (delta J)
      (log (Xval b (b^J))) (log s)) : AveragedExcess D q b (b^J) H := by
  refine ⟨W,hw,fun s hs => ?_⟩
  have he := hu s hs
  obtain ⟨ht,hm⟩ := scale_logs J b
  have hm₀ : 0 < ((b^J : ℕ):ℝ) := by exact_mod_cast pow_pos (show 0 < b by omega) J
  have hmarg := error_margin (by exact_mod_cast hb) hm₀ ht hm
  unfold boostedSample at he
  rw [show delta J * log (Xval b (b ^ J)) / 100 = log b / 2 by linarith] at he
  exact le_trans (by linarith) he

theorem regular_averaged_excess {J q : ℕ} (hJ : 0 < J) (hq : 1 < q)
    (hsmall : delta J < 1/1000) {ρ : ℂ} (hρ : 1/2+10*delta J < ρ.re)
    (hr : ρ.re < 1) (hv : zetaPrimeResidue ρ * primeMask D ρ ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ b : ℕ in atTop, ∃ H, RegularH b (b^J) k H ∧
      AveragedExcess D q b (b^J) H := by
  have hp : 0 < log q := log_pos (by exact_mod_cast hq)
  obtain ⟨lo,hi,L,ℓ,hlo,hw,hhi,hL,hℓ,hs⟩ :=
    boosted_blocks D (delta_pos J) hsmall hρ hr hv hp
  obtain ⟨k,hk,hpack⟩ := pack hlo hw hL hℓ
  refine ⟨k,hk,?_⟩
  have hlog : Tendsto (fun b : ℕ => log ((b ^ J : ℕ) : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop hJ.ne'))
  filter_upwards [eventually_ge_atTop 4,hlog.eventually (eventually_ge_atTop (1/k)),
    (scale_limit J).eventually (eventually_gt_atTop 0),(scale_limit J).eventually hs]
    with b hb hsize ht htest
  obtain ⟨W,hw,hd⟩ := htest
  let T := log (Xval b (b^J))
  change 0 < T at ht
  obtain ⟨hscale,hm⟩ := scale_logs J b
  have hmT : log ((b^J:ℕ):ℝ) ≤ T := hm.le.trans
    (mul_le_of_le_one_left ht.le (by linarith [delta_pos J]))
  have hhiT : hi * T ≤ log b := by linarith [mul_le_mul_of_nonneg_right hhi.le ht.le]
  obtain ⟨H,hH,hgood⟩ := hpack b (b^J) T _ (by omega) hsize hmT hhiT hd
  exact ⟨H,hH,averaged_excess_at_scale D hb hw fun s hs => (hgood s hs).2⟩

theorem not_lh_averaged_excess {q : ℕ} (hq : 1 < q) (hn : ¬_root_.LindelofHypothesis) :
    ∀ᶠ J : ℕ in atTop, ∃ k : ℝ, 0 < k ∧ ∀ᶠ b : ℕ in atTop,
      ∃ H, RegularH b (b^J) k H ∧ AveragedExcess D q b (b^J) H := by
  obtain ⟨ρ,hρ,hr,hzero,hm⟩ := visible_zero D hn
  have hv := mul_ne_zero (zetaPrimeResidue_nonzero hr hzero) hm
  have h₀ := delta_limit.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/1000 by norm_num))
  have h₁ := delta_limit.eventually
    (gt_mem_nhds (div_pos (sub_pos.mpr hρ) (show (0:ℝ) < 10 by norm_num)))
  filter_upwards [eventually_gt_atTop 0,h₀,h₁] with J hJ h₀ h₁
  change delta J < _ at h₁
  exact regular_averaged_excess D hJ hq h₀ (by linarith) hr hv

theorem lh_of_averaged_prime_test {q : ℕ} (hq : 1 < q) (h : AveragedPrimeTest D q) :
    _root_.LindelofHypothesis := by
  by_contra hn
  obtain ⟨J,hJ,k,hk,he⟩ := (h.and_eventually (not_lh_averaged_excess D hq hn)).exists
  obtain ⟨b,hb,H,hH,hw⟩ := ((hJ k hk).and_eventually he).exists
  exact hb H hH hw

end
end MathPapers.LindelofHypothesis
