module

public import VonKochPrimeError.MomentError
import PaperLib.NumberTheory.ArithmeticFunction.LittlewoodOscillation

/-!
# Both signs occur at the Littlewood scale

The prime sums themselves stay strictly below log q. Their differences
on the reciprocal scale have both signs. The rate lost in passing to a
dilation difference can be made arbitrarily close to √q - 1.
-/

@[expose] public section
open Real Set Filter Chebyshev Asymptotics
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

def iteratedLog (x : ℝ) : ℝ := log (log (log x))

def littlewoodScale (x : ℝ) : ℝ := iteratedLog x / √x

lemma iteratedLog_limit : Tendsto iteratedLog atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_log_atTop)

private lemma next_ratio {f g : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hf : Tendsto f atTop atTop)
    (hg : Tendsto g atTop atTop) (hr : Tendsto (fun x => g x / f x) atTop (𝓝 a)) :
    Tendsto (fun x => log (g x) / log (f x)) atTop (𝓝 1) := by
  have he := ((hr.log ha.ne').div_atTop (tendsto_log_atTop.comp hf)).add_const 1
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [hf.eventually (eventually_gt_atTop 1),hg.eventually
    (eventually_gt_atTop 0)] with x hx hy
  have hl := log_pos hx
  rw [Function.comp_apply,log_div hy.ne' (by linarith)]
  field_simp
  ring

theorem littlewood_ratio {q : ℝ} (hq : 1 < q) :
    Tendsto (fun x => littlewoodScale (q*x) / littlewoodScale x) atTop (𝓝 (1/√q)) := by
  have hp : 0 < q := by linarith
  have ht : Tendsto (fun x : ℝ => q*x) atTop atTop := tendsto_id.const_mul_atTop hp
  have h₀ : Tendsto (fun x : ℝ => q*x/x) atTop (𝓝 q) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact (mul_div_cancel_right₀ _ hx.ne').symm
  have h₁ := next_ratio hp tendsto_id ht h₀
  have h₂ := next_ratio one_pos tendsto_log_atTop (tendsto_log_atTop.comp ht) h₁
  have h₃ := next_ratio one_pos (tendsto_log_atTop.comp tendsto_log_atTop)
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp ht)) h₂
  have h : Tendsto (fun x => iteratedLog (q*x) / iteratedLog x) atTop (𝓝 1) := h₃
  refine (h.div_const (√q)).congr' ?_
  filter_upwards [eventually_gt_atTop 0,iteratedLog_limit.eventually (eventually_gt_atTop 0)]
    with x hx hh
  rw [littlewoodScale,littlewoodScale,Real.sqrt_mul hp.le]
  field_simp

/-- A positive excursion of f transmits a negative excursion to its
dilation difference. The constant may approach the exact geometric
factor for the given rate. -/
theorem transfer_excursion {f g : ℝ → ℝ} {q b C : ℝ} (hq : 1 < q)
    (ht : Tendsto f atTop (𝓝 0)) (hb : 0 < b) (hb' : b < 1)
    (hg : ∀ᶠ x in atTop, 0 ≤ g x ∧ g (q*x) ≤ b * g x) (hC : 0 < C)
    (he : ∃ᶠ x in atTop, C * g x < f x) :
    ∃ᶠ x in atTop, difference q f x < -(C * ((1-b)/b) * g x) := by
  by_contra hn
  rw [not_frequently] at hn
  push Not at hn
  obtain ⟨X,hX⟩ := eventually_atTop.mp (hg.and hn)
  obtain ⟨x,hx,hx',hx₀⟩ := (he.and_eventually ((eventually_ge_atTop X).and
    (eventually_gt_atTop 0))).exists
  have hstep (y : ℝ) (hy : X ≤ y) (hy₀ : 0 < y) :
      f y - C*g y ≤ f (q*y) - C*g (q*y) := by
    have hu := (hX y hy).1.2
    have hv := (hX (q*y) (hy.trans (le_mul_of_one_le_left hy₀.le hq.le))).2
    rw [difference,mul_div_cancel_left₀ _ (show q ≠ 0 by linarith)] at hv
    have hm := mul_le_mul_of_nonneg_left hu (div_pos hC hb).le
    have ha : C*((1-b)/b) * g (q*y) + C*g (q*y) = C/b * g (q*y) := by field_simp; ring
    rw [show C/b * (b*g y) = C*g y by field_simp] at hm
    linarith
  have hq₀ : 0 < q := by linarith
  have horbit (n : ℕ) :
      f x - C*g x ≤ f (q^n*x) - C*g (q^n*x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact ih.trans (hstep _ (hx'.trans (le_mul_of_one_le_left hx₀.le (one_le_pow₀ hq.le)))
        (by positivity))
  have hl := ht.comp ((tendsto_pow_atTop_atTop_of_one_lt hq).atTop_mul_const hx₀)
  apply (sub_pos.mpr hx).not_ge
  refine ge_of_tendsto hl (Eventually.of_forall fun n => (horbit n).trans (sub_le_self _
    (mul_nonneg hC.le (hX _ ?_).1.1)))
  exact hx'.trans (le_mul_of_one_le_left hx₀.le (one_le_pow₀ hq.le))

private lemma bias_spikes (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ (∃ᶠ x in atTop, C * littlewoodScale x < bias x) ∧
      (∃ᶠ x in atTop, C * littlewoodScale x < -bias x) := by
  obtain ⟨c,hc,h⟩ := PaperLib.ArithmeticFunction.littlewood_theta_oscillation
  have hp : ∃ᶠ x in atTop, c * √x * iteratedLog x < theta x - x := by
    refine frequently_atTop.mpr fun X => ?_
    obtain ⟨x,hx,hx'⟩ := (h X).1
    exact ⟨x,le_of_max_le_left hx,hx'⟩
  have hn : ∃ᶠ x in atTop, theta x - x < -(c * √x * iteratedLog x) := by
    refine frequently_atTop.mpr fun X => ?_
    obtain ⟨x,hx,hx'⟩ := (h X).2
    exact ⟨x,le_of_max_le_left hx,hx'⟩
  have he : ∀ᶠ x : ℝ in atTop,
      200000000 ≤ x ∧ 0 < x ∧
      x*(c/2 * littlewoodScale x) = c/2 * √x * iteratedLog x ∧
      5/2 * √x ≤ c/2 * √x * iteratedLog x := by
    filter_upwards [eventually_ge_atTop 200000000,
      iteratedLog_limit.eventually (eventually_ge_atTop (5/c))] with x hx hl
    have hx₀ : 0 < x := by linarith
    refine ⟨hx,hx₀,?_,?_⟩
    · have h := sqrt_pos_of_pos hx₀
      rw [littlewoodScale]
      field_simp
      rw [sq_sqrt hx₀.le,mul_comm x]
    · linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hl) (sqrt_nonneg x)]
  refine ⟨c/2,by positivity,?_,?_⟩
  · refine (hp.and_eventually he).mono fun x ⟨h₁,hx,hx₀,h₂,h₃⟩ => ?_
    apply lt_of_mul_lt_mul_left _ hx₀.le
    linarith [(bias_theta_signed rh hx).2,sqrt_nonneg x]
  · refine (hn.and_eventually he).mono fun x ⟨h₁,hx,hx₀,h₂,h₃⟩ => ?_
    apply lt_of_mul_lt_mul_left _ hx₀.le
    linarith [(bias_theta_signed rh hx).1]

/-- Every fixed real dilation exhibits both signs at arbitrarily
large arguments, at least at the triple logarithm scale. -/
theorem difference_oscillation (rh : RiemannHypothesis) {q : ℝ} (hq' : 1 < q) :
    ∃ c : ℝ, 0 < c ∧ (∃ᶠ x in atTop, c * littlewoodScale x < difference q bias x) ∧
      (∃ᶠ x in atTop, difference q bias x < -(c * littlewoodScale x)) := by
  have hs : 1 < √q := by
    simpa using sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hq'
  have hu := (div_lt_one (show 0 < √q by linarith)).mpr hs
  obtain ⟨b,hb,hb'⟩ := exists_between hu
  have hb₀ : 0 < b := lt_trans (by positivity) hb
  have hg : ∀ᶠ x : ℝ in atTop, 0 ≤ littlewoodScale x ∧
      littlewoodScale (q*x) ≤ b * littlewoodScale x := by
    filter_upwards [(littlewood_ratio hq').eventually (gt_mem_nhds hb),
      iteratedLog_limit.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with x he hl hx
    have hp : 0 < littlewoodScale x := div_pos hl (sqrt_pos_of_pos hx)
    exact ⟨hp.le,((div_lt_iff₀ hp).mp he).le⟩
  obtain ⟨C,hC,hp,hn⟩ := bias_spikes rh
  have ht := bias_zero rh
  have ht' : Tendsto (fun x => -bias x) atTop (𝓝 0) := by simpa using ht.neg
  refine ⟨C*((1-b)/b),mul_pos hC (div_pos (by linarith) hb₀),?_,?_⟩
  · have hh := transfer_excursion hq' ht' hb₀ hb' hg hC hn
    refine hh.mono fun x he => ?_
    rw [difference] at he ⊢
    linarith
  · exact transfer_excursion hq' ht hb₀ hb' hg hC hp

/-- Every fixed integral dilation exhibits both signs at arbitrarily
large arguments, at least at the triple logarithm scale. -/
theorem observed_oscillation (rh : RiemannHypothesis) {q : ℕ} (hq : 1 < q) :
    ∃ c : ℝ, 0 < c ∧ (∃ᶠ x in atTop, c * littlewoodScale x < observed q x) ∧
      (∃ᶠ x in atTop, observed q x < -(c * littlewoodScale x)) := by
  obtain ⟨c,hc,hp,hn⟩ := difference_oscillation rh (show (1:ℝ) < q by exact_mod_cast hq)
  refine ⟨c,hc,?_,?_⟩
  · refine (hp.and_eventually (eventually_ge_atTop 1)).mono fun x ⟨he,hx⟩ => ?_
    rw [observed_eq hq hx]
    exact he
  · refine (hn.and_eventually (eventually_ge_atTop 1)).mono fun x ⟨he,hx⟩ => ?_
    rw [observed_eq hq hx]
    exact he

theorem observed_unbounded (rh : RiemannHypothesis) {q : ℕ} (hq : 1 < q) :
    ¬ observed q =O[atTop] (fun x => 1/√x) := by
  intro h
  obtain ⟨C,hC⟩ := isBigO_iff.mp h
  obtain ⟨c,hc,hp,_⟩ := observed_oscillation rh hq
  obtain ⟨x,hx,he,hu,hl⟩ := (hp.and_eventually (hC.and ((eventually_gt_atTop 0).and
    (iteratedLog_limit.eventually (eventually_ge_atTop (C/c)))))).exists
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 1/√x)] at he
  rw [littlewoodScale,← mul_div_assoc] at hx
  have hl' : C ≤ c * iteratedLog x := by linarith [(div_le_iff₀ hc).mp hl]
  linarith [div_le_div_of_nonneg_right hl' (sqrt_nonneg x),le_abs_self (observed q x),
    show C * (1/√x) = C / √x by ring]

end
end MathPapers.VonKochPrimeError.Single
