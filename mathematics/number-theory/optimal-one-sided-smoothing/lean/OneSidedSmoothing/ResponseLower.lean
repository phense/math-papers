module

public import OneSidedSmoothing.ResponseCorrection

/-!
# A sharp lower comparison with the linear response problem
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {p v : ℝ → ℝ} {M t ε b : ℝ} {s : ℕ → Sample p}

theorem corrected_fatou (hp : Best p) (hv : Direction v)
    (hL : Tendsto (fun n ↦ (s n).L) atTop atTop)
    (hM : ∀ n, (s n).L^2 * (s n).delta ≤ M)
    (h : ∀ t, Tendsto (fun n ↦ hat (s n).signal t) atTop (𝓝 (hat v t)))
    (hb : ∀ᶠ n in atTop, (s n).score ≤ b) (he : 0 < ε) (he' : ε ≤ 1) :
    Q p v + ell p v ≤ b + ε*(π*(50000000000*M)+1) := by
  have hh : ∀ᶠ n in atTop, (∫ t in Ioi 0, (s n).corrected ε t) ≤
      b + ε*(π*(50000000000*M)+1) + 2/ε*J (law (smooth p)) := by
    have hl := (delta_limit hp hL hM).const_mul (2/ε)
    rw [mul_zero] at hl
    filter_upwards [hl.eventually (gt_mem_nhds he),hb] with n hn hb'
    unfold Sample.delta at hn
    refine le_trans ((s n).corrected_integral hp (hM n) he).2 ?_
    linarith only [hn,hb']
  have hl := (fatou_pos (F := fun n ↦ (s n).corrected ε)
    (majorant_integrable hp M ε).neg (limit_measurable hp.1 hv ε)
    (fun n ↦ ((s n).corrected_integral hp (hM n) he).1)
    (fun n _ ht ↦ (s n).lower hp (hM n) he he' ht) hh
    (fun t ht ↦ corrected_limit hp ht hL (h t) ε)).2
  rw [limit_integral hp hv] at hl
  linarith only [hl,mul_nonneg he.le (mul_nonneg pi_pos.le (squareMass_nonneg v))]

theorem lower_subsequence (hp : Best p)
    (hL : Tendsto (fun n ↦ (s n).L) atTop atTop)
    (hM : ∀ n, (s n).L^2 * (s n).delta ≤ M)
    (hb : ∀ ε > 0, ∀ᶠ n in atTop, (s n).score ≤ b+ε) :
    ∃ v, Direction v ∧ Q p v + ell p v ≤ b ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ t, Tendsto (fun n ↦ hat (s (k n)).signal t) atTop (𝓝 (hat v t)) := by
  obtain ⟨v,hv,k,hk,h⟩ := extract hp hL hM
  have hl : Tendsto (fun n ↦ (s (k n)).L) atTop atTop := hL.comp hk.tendsto_atTop
  have hM' := fun n ↦ hM (k n)
  have hc := (direction_limit (s := fun n ↦ s (k n)) hp hv hl hM' h).1
  refine ⟨v,hc,?_,k,hk,h⟩
  refine le_of_forall_pos_le_add fun ε he ↦ ?_
  have ht := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const
    (π*(50000000000*M)+1)).const_add (b+ε)
  rw [zero_mul,add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  exact corrected_fatou (s := fun n ↦ s (k n)) hp hc hl hM' h (hk.tendsto_atTop.eventually (hb ε he))
    (inv_pos.mpr (zero_lt_one.trans_le hx)) (inv_le_one_of_one_le₀ hx)

theorem lower_limit (hp : Best p)
    (hL : Tendsto (fun n ↦ (s n).L) atTop atTop)
    (hM : ∀ n, (s n).L^2 * (s n).delta ≤ M)
    (hb : ∀ ε > 0, ∀ᶠ n in atTop, (s n).score ≤ b+ε) :
    ∃ v, Direction v ∧ Q p v + ell p v ≤ b := by
  obtain ⟨v,hv,hh,_⟩ := lower_subsequence hp hL hM hb
  exact ⟨v,hv,hh⟩

theorem low_sample (hp : Best p) (hn : ¬ShapeLower p b) (R : ℝ) :
    ∃ s : Sample p, R ≤ s.L ∧ 2000000000000 ≤ s.L ∧ s.score ≤ b := by
  unfold ShapeLower at hn
  rw [eventually_atTop] at hn
  push Not at hn
  obtain ⟨L,hL,ν,hν,hf,hk,hl⟩ := hn (max R 2000000000000)
  rw [max_le_iff] at hL
  obtain ⟨u,hu⟩ := variation_exists hν hp.1.smooth_window.at_first hf hp.1.smooth_window.finite
  exact ⟨⟨L,ν,u,by linarith only [hL.2],hν,hf,hk,hu⟩,hL.1,hL.2,hl.le⟩

theorem lower_comparison (hp : Best p) (hn : ¬ShapeLower p b) :
    ∃ v, Direction v ∧ Q p v + ell p v ≤ b := by
  choose s hs hL hb using fun n : ℕ ↦ low_sample hp hn n
  exact lower_limit (s := s) hp (tendsto_atTop_mono hs tendsto_natCast_atTop_atTop)
    (fun n ↦ (s n).coercive hp (hL n) (hb n)) (fun _ he ↦ Eventually.of_forall fun n ↦
      (hb n).trans (le_add_of_nonneg_right he.le))

theorem shape_lower_of_form (hp : Best p)
    (h : ∀ v, Direction v → b < Q p v + ell p v) : ShapeLower p b := by
  by_contra hn
  obtain ⟨v,hv,hb⟩ := lower_comparison hp hn
  exact hb.not_gt (h v hv)

end Response

end MathPapers.OneSidedSmoothing
