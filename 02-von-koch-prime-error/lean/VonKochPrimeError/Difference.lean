module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Inverting a dilation difference at a decaying scale

If f tends to zero and the size of g(qx) relative to g(x) stays
strictly between zero and one, taking the difference f(x)-f(x/q)
preserves both O(g) and o(g). The proof compares absolute values
along the orbit of x without interchanging infinite sums.
-/

@[expose] public section
open Real Set Filter Asymptotics
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

def difference (q : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := f x - f (x/q)

variable {q a b : ℝ} {f g : ℝ → ℝ}

/-- The forward estimate uses only a lower bound on the ratio. -/
theorem difference_bound (hq : 1 < q) (ha : 0 < a)
    (hg : ∀ᶠ x in atTop, a * ‖g x‖ ≤ ‖g (q*x)‖)
    {C : ℝ} (hc : 0 < C) (hf : ∀ᶠ x in atTop, ‖f x‖ ≤ C * ‖g x‖) :
    ∀ᶠ x in atTop, ‖difference q f x‖ ≤ C * (1+1/a) * ‖g x‖ := by
  have hq₀ : 0 < q := by linarith
  have ht : Tendsto (fun x : ℝ => x/q) atTop atTop := tendsto_id.atTop_div_const hq₀
  filter_upwards [hf,ht.eventually (hf.and hg)] with x hx h
  obtain ⟨hl,hu⟩ := h
  change a * ‖g (x/q)‖ ≤ ‖g (q*(x/q))‖ at hu
  rw [mul_div_cancel₀ _ hq₀.ne'] at hu
  have hv : ‖g (x/q)‖ ≤ 1/a*‖g x‖ := by
    rw [one_div,le_inv_mul_iff₀ ha]
    exact hu
  refine (norm_sub_le _ _).trans ((add_le_add hx
    (hl.trans (mul_le_mul_of_nonneg_left hv hc.le))).trans_eq ?_)
  ring

/-- In the reverse direction, |f| - D |g| cannot decrease on the
forward orbit. Its upper limit there is at most zero. -/
theorem inverse_bound (hq : 1 < q) (hb : b < 1)
    (hg : ∀ᶠ x in atTop, ‖g (q*x)‖ ≤ b * ‖g x‖) (ht : Tendsto f atTop (𝓝 0))
    {C : ℝ} (hc : 0 < C) (hd : ∀ᶠ x in atTop, ‖difference q f x‖ ≤ C * ‖g x‖) :
    ∀ᶠ x in atTop, ‖f x‖ ≤ C/(1-b) * ‖g x‖ := by
  let D := C/(1-b)
  have he : D * (1-b) = C := div_mul_cancel₀ _ (by linarith)
  have hD : 0 < D := div_pos hc (by linarith)
  have hq₀ : 0 < q := by linarith
  obtain ⟨X,hX⟩ := eventually_atTop.mp (hg.and hd)
  have hstep (y : ℝ) (hy : X ≤ y) (hy₀ : 0 < y) :
      ‖f y‖ - D*‖g y‖ ≤ ‖f (q*y)‖ - D*‖g (q*y)‖ := by
    have hu := (hX y hy).1
    have hv := (hX (q*y) (hy.trans (le_mul_of_one_le_left hy₀.le hq.le))).2
    rw [difference,mul_div_cancel_left₀ _ hq₀.ne',norm_sub_rev] at hv
    have h₁ := (norm_le_norm_sub_add (f y) (f (q*y))).trans (add_le_add_left hv _)
    have h₂ : ‖g (q*y)‖ ≤ ‖g y‖ := hu.trans (mul_le_of_le_one_left (norm_nonneg _) hb.le)
    linarith [mul_le_mul_of_nonneg_left h₂ hc.le,mul_le_mul_of_nonneg_left hu hD.le,
      congrArg (· * ‖g y‖) he]
  filter_upwards [eventually_ge_atTop X,eventually_gt_atTop 0] with x hx hx₀
  have horbit (n : ℕ) :
      ‖f x‖ - D*‖g x‖ ≤ ‖f (q^n*x)‖ - D*‖g (q^n*x)‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact ih.trans (hstep _ (hx.trans (le_mul_of_one_le_left hx₀.le (one_le_pow₀ hq.le)))
        (by positivity))
  have hl := ht.norm.comp ((tendsto_pow_atTop_atTop_of_one_lt hq).atTop_mul_const hx₀)
  rw [norm_zero] at hl
  apply sub_nonpos.mp
  exact ge_of_tendsto hl (Eventually.of_forall fun n => (horbit n).trans
    (sub_le_self _ (mul_nonneg hD.le (norm_nonneg _))))

def Contracts (q : ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ b < 1 ∧ ∀ᶠ x in atTop,
    a * ‖g x‖ ≤ ‖g (q*x)‖ ∧ ‖g (q*x)‖ ≤ b * ‖g x‖

theorem difference_big_iff (hq : 1 < q) (hg : Contracts q g)
    (ht : Tendsto f atTop (𝓝 0)) :
    difference q f =O[atTop] g ↔ f =O[atTop] g := by
  obtain ⟨a,b,ha,hb,hg⟩ := hg
  constructor
  · intro h
    obtain ⟨C,hC,hc⟩ := h.exists_pos
    exact IsBigO.of_bound _ (inverse_bound hq hb (hg.mono fun _ hx => hx.2) ht hC hc.bound)
  · intro h
    obtain ⟨C,hC,hc⟩ := h.exists_pos
    exact IsBigO.of_bound _ (difference_bound hq ha (hg.mono fun _ hx => hx.1) hC hc.bound)

theorem difference_little_iff (hq : 1 < q) (hg : Contracts q g)
    (ht : Tendsto f atTop (𝓝 0)) :
    difference q f =o[atTop] g ↔ f =o[atTop] g := by
  obtain ⟨a,b,ha,hb,hg⟩ := hg
  constructor
  · intro h
    refine IsLittleO.of_bound fun C hC => ?_
    have hp : 0 < C*(1-b) := mul_pos hC (by linarith)
    have hh := inverse_bound hq hb (hg.mono fun _ hx => hx.2) ht hp (h.bound hp)
    rwa [mul_div_cancel_right₀ _ (by linarith : 1-b ≠ 0)] at hh
  · intro h
    refine IsLittleO.of_bound fun C hC => ?_
    have hp : 0 < C/(1+1/a) := by positivity
    have hh := difference_bound hq ha (hg.mono fun _ hx => hx.1) hp (h.bound hp)
    rwa [div_mul_cancel₀ _ (by positivity : 1+1/a ≠ 0)] at hh

/-- The envelope of the relative error for any real logarithmic power. -/
def scale (k x : ℝ) : ℝ := log x ^ k / √x

theorem scale_ratio (hq : 1 < q) (k : ℝ) :
    Tendsto (fun x => scale k (q*x) / scale k x) atTop (𝓝 (1/√q)) := by
  have hq₀ : 0 < q := by linarith
  have he := ((tendsto_log_atTop.const_div_atTop (log q)).add_const 1)
  rw [zero_add] at he
  have hh := (he.rpow_const (p := k) (Or.inl one_ne_zero)).div_const (√q)
  rw [one_rpow] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx₀ : 0 < x := by linarith
  have hl := log_pos hx
  have hp := log_pos hq
  simp only [scale,log_mul hq₀.ne' hx₀.ne',Real.sqrt_mul hq₀.le]
  rw [show log q / log x + 1 = (log q + log x)/log x by field_simp,
    Real.div_rpow (by positivity) hl.le]
  field_simp

theorem scale_contracts (hq : 1 < q) (k : ℝ) : Contracts q (scale k) := by
  have hq₀ : 0 < q := by linarith
  have hs : 1 < √q := by
    have h := sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hq
    simpa using h
  have hl : 0 < 1/√q := by positivity
  have hr := (div_lt_one (sqrt_pos_of_pos hq₀)).mpr hs
  obtain ⟨a,ha,ha'⟩ := exists_between hl
  obtain ⟨b,hb,hb'⟩ := exists_between hr
  refine ⟨a,b,ha,hb',?_⟩
  have ht := scale_ratio hq k
  filter_upwards [ht.eventually (lt_mem_nhds ha'),ht.eventually (gt_mem_nhds hb),
    eventually_gt_atTop 1] with x h₁ h₂ hx
  have hx₀ : 0 < x := by linarith
  have he (y : ℝ) (hy : 1 < y) : 0 < scale k y :=
    div_pos (rpow_pos_of_pos (log_pos hy) _) (sqrt_pos_of_pos (by linarith))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (he x hx),
    abs_of_pos (he _ (one_lt_mul_of_lt_of_le hq hx.le))]
  exact ⟨((lt_div_iff₀ (he x hx)).mp h₁).le,((div_lt_iff₀ (he x hx)).mp h₂).le⟩

end
end MathPapers.VonKochPrimeError.Single
