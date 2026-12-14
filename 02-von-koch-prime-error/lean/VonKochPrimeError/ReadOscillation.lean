module

public import VonKochPrimeError.SquareCriteria
public import VonKochPrimeError.ObservationOscillation

/-!
# Unconditional oscillation in the measurements

If a zero lies beyond a proposed line, each of the two one-sided
tests must fail arbitrarily far out. On the critical line the
Littlewood theorem supplies the endpoint oscillation. The result
applies to arbitrary admissible errors in the square samples.
-/

@[expose] public section
open Real Set Filter Chebyshev Asymptotics
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

variable {q a β k : ℝ} {F : ℝ → ℝ}

/-- In the presence of a zero beyond the line the excursions have
both signs and exceed every fixed multiple of this scale. -/
theorem Reads.spikes_of_zero (hF : Reads q F) (hq : 1 < q) (ha : a ≠ 0)
    (hl : 1/2 ≤ β) (hk : 0 ≤ k) (h : ¬ QuasiRiemannHypothesis β)
    {C : ℝ} (hC : 0 < C) :
    ∃ᶠ x in atTop, C * stripScale β k x < a * F x := by
  by_contra hn
  rw [not_frequently] at hn
  push Not at hn
  exact h (hF.strip hq ha hl hk hC hn)

private lemma littlewood_le_strip :
    ∀ᶠ x : ℝ in atTop, littlewoodScale x ≤ stripScale (1/2) 2 x := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_gt_atTop 1),strip_half 2]
    with x hx he
  rw [he,scale,littlewoodScale,iteratedLog,rpow_two]
  have hp := log_le_sub_one_of_pos (show 0 < log x by linarith)
  refine div_le_div_of_nonneg_right ?_ (sqrt_nonneg _)
  nlinarith [log_le_sub_one_of_pos (log_pos hx)]

private lemma Reads.approx (hF : Reads q F) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x in atTop, |F x - difference q bias x| ≤ c * littlewoodScale x := by
  obtain ⟨C,hC,h⟩ := IsBigO.exists_pos hF
  filter_upwards [h.bound,iteratedLog_limit.eventually (eventually_ge_atTop (C/c))]
    with x hx hl
  have he : C ≤ c * iteratedLog x := by linarith [(div_le_iff₀ hc).mp hl]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 1/√x),
    ← mul_div_assoc,mul_one] at hx
  rw [littlewoodScale,← mul_div_assoc]
  exact hx.trans (div_le_div_of_nonneg_right he (sqrt_nonneg _))

/-- No hypothesis on zeros is needed for either sign. -/
theorem Reads.oscillation (hF : Reads q F) (hq : 1 < q) :
    ∃ c : ℝ, 0 < c ∧ (∃ᶠ x in atTop, c * littlewoodScale x < F x) ∧
      (∃ᶠ x in atTop, F x < -(c * littlewoodScale x)) := by
  by_cases H : QuasiRiemannHypothesis (1/2)
  · obtain ⟨c,hc,hp,hn⟩ := difference_oscillation (quasiRiemannHypothesis_half_iff.mp H) hq
    have hh := hF.approx (show 0 < c/2 by positivity)
    refine ⟨c/2,by positivity,?_,?_⟩
    · refine (hp.and_eventually hh).mono fun x ⟨he,hx⟩ => ?_
      linarith [(abs_le.mp hx).1]
    · refine (hn.and_eventually hh).mono fun x ⟨he,hx⟩ => ?_
      linarith [(abs_le.mp hx).2]
  · have hh (a : ℝ) (ha : a ≠ 0) := (hF.spikes_of_zero hq ha le_rfl
      (by norm_num : (0:ℝ) ≤ 2) H one_pos).and_eventually littlewood_le_strip
    refine ⟨1,one_pos,?_,?_⟩
    · exact (hh 1 one_ne_zero).mono fun x h => by linarith [h.1,h.2]
    · exact (hh (-1) (by norm_num)).mono fun x h => by linarith [h.1,h.2]

theorem Reads.unbounded (hF : Reads q F) (hq : 1 < q) :
    ¬ F =O[atTop] (fun x => 1/√x) := by
  intro h
  obtain ⟨C,hC⟩ := isBigO_iff.mp h
  obtain ⟨c,hc,hp,_⟩ := hF.oscillation hq
  obtain ⟨x,hx,he,hu,hl⟩ := (hp.and_eventually (hC.and ((eventually_gt_atTop 0).and
    (iteratedLog_limit.eventually (eventually_ge_atTop (C/c)))))).exists
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 1/√x)] at he
  rw [littlewoodScale,← mul_div_assoc] at hx
  have hl' : C ≤ c * iteratedLog x := by linarith [(div_le_iff₀ hc).mp hl]
  linarith [div_le_div_of_nonneg_right hl' (sqrt_nonneg x),le_abs_self (F x),
    show C * (1/√x) = C / √x by ring]

end
end MathPapers.VonKochPrimeError.Single
