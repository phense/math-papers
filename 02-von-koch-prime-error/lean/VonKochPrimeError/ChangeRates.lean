module

public import VonKochPrimeError.MomentTransform

/-!
# Rates for a prime moment on a general zero-free strip

Logarithms survive taking one dilation difference because the
normalized power contracts by the factor q^(β-1). The criterion
uses a single sign and permits an error of order 1/√x.
-/

@[expose] public section
open Real Set Filter Chebyshev Asymptotics
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

/-- An observation need only reproduce the normalized moment
difference up to the cost of the higher prime powers. -/
def Reads (q : ℝ) (F : ℝ → ℝ) : Prop :=
  (fun x => F x - difference q bias x) =O[atTop] (fun x => 1/√x)

def stripScale (β k x : ℝ) : ℝ := log x ^ k * x ^ (β-1)

def errorScale (β k x : ℝ) : ℝ := x ^ β * log x ^ k

theorem strip_half (k : ℝ) : stripScale (1/2) k =ᶠ[atTop] scale k := by
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [stripScale,show (1:ℝ)/2-1 = -(1/2) by ring,rpow_neg hx.le,← sqrt_eq_rpow,
    scale,div_eq_mul_inv]

theorem error_half (k : ℝ) : errorScale (1/2) k = fun x => √x * log x ^ k := by
  ext x
  rw [errorScale,sqrt_eq_rpow]

lemma strip_pos {β k x : ℝ} (hx : 1 < x) : 0 < stripScale β k x :=
  mul_pos (rpow_pos_of_pos (log_pos hx) _) (rpow_pos_of_pos (by linarith) _)

lemma strip_eq {x : ℝ} (hx : 0 < x) (β k : ℝ) :
    stripScale β k x = errorScale β k x / x := by
  rw [stripScale,errorScale,rpow_sub_one hx.ne']
  ring

theorem strip_ratio {q : ℝ} (hq : 1 < q) (β k : ℝ) :
    Tendsto (fun x => stripScale β k (q*x) / stripScale β k x) atTop (𝓝 (q^(β-1))) := by
  have hp : 0 < q := by linarith
  have he := ((tendsto_const_nhds (x := log q)).div_atTop tendsto_log_atTop).add_const 1
  rw [zero_add] at he
  have ht := (he.rpow_const (p := k) (Or.inl one_ne_zero)).mul_const (q^(β-1))
  rw [one_rpow,one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx₀ : 0 < x := by linarith
  have hl := log_pos hx
  have hu := log_pos hq
  rw [stripScale,stripScale,log_mul hp.ne' hx₀.ne',Real.mul_rpow hp.le hx₀.le,
    show log q / log x + 1 = (log q + log x)/log x by field_simp,
    Real.div_rpow (by positivity) hl.le]
  field_simp

theorem strip_contracts {q β : ℝ} (hq : 1 < q) (hr : β < 1) (k : ℝ) :
    Contracts q (stripScale β k) := by
  have hl : 0 < q^(β-1) := rpow_pos_of_pos (by linarith) _
  have hu : q^(β-1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  obtain ⟨a,ha,ha'⟩ := exists_between hl
  obtain ⟨b,hb,hb'⟩ := exists_between hu
  refine ⟨a,b,ha,hb',?_⟩
  have ht := strip_ratio hq β k
  filter_upwards [ht.eventually (lt_mem_nhds ha'),ht.eventually (gt_mem_nhds hb),
    eventually_gt_atTop 1] with x h₁ h₂ hx
  have he := strip_pos (β := β) (k := k) hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos he,
    abs_of_pos (strip_pos (one_lt_mul_of_lt_of_le hq hx.le))]
  exact ⟨((lt_div_iff₀ he).mp h₁).le,((div_lt_iff₀ he).mp h₂).le⟩

lemma strip_unit {β k : ℝ} (hl : 1/2 ≤ β) (hk : 0 ≤ k) :
    (fun x => 1/√x) =O[atTop] stripScale β k := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1] with x hh hx
  have hx₀ : 0 < x := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (strip_pos hx),one_mul,
    abs_of_pos (by positivity),stripScale,one_div,sqrt_eq_rpow,← rpow_neg hx₀.le]
  exact (rpow_le_rpow_of_exponent_le hx.le (by linarith : -(1/2) ≤ β-1)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_rpow hh hk))

lemma strip_simple {β k : ℝ} (hk : 0 ≤ k) :
    (fun x : ℝ => x^(β-1)) =O[atTop] stripScale β k := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1] with x hh hx
  have hx₀ : 0 < x := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (strip_pos hx),one_mul,
    abs_of_pos (by positivity),stripScale]
  exact le_mul_of_one_le_left (by positivity) (one_le_rpow hh hk)

lemma strip_little {β k : ℝ} (hk : 0 < k) :
    (fun x : ℝ => x^(β-1)) =o[atTop] stripScale β k := by
  refine IsLittleO.of_bound fun C hC => ?_
  have ht := (tendsto_rpow_atTop hk).comp tendsto_log_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (1/C)),eventually_gt_atTop 1] with x hh hx
  have hx₀ : 0 < x := by linarith
  have hu : 1 ≤ C * log x ^ k := by rw [mul_comm]; exact (div_le_iff₀ hC).mp hh
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (strip_pos hx),
    abs_of_pos (by positivity),stripScale,← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hu

lemma root_cost {β : ℝ} (hl : 1/2 ≤ β) :
    (fun x => 1/√x) =O[atTop] (fun x : ℝ => x^(β-1)) := by
  have h := strip_unit hl (k := 0) le_rfl
  unfold stripScale at h
  simpa only [rpow_zero,one_mul] using h

variable {q a β k : ℝ} {F : ℝ → ℝ}

theorem Reads.big (hF : Reads q F) (hl : 1/2 ≤ β) (hk : 0 ≤ k) :
    F =O[atTop] stripScale β k ↔ difference q bias =O[atTop] stripScale β k := by
  have he := IsBigO.trans hF (strip_unit hl hk)
  constructor
  · intro h
    simpa using h.sub he
  · intro h
    simpa using he.add h

theorem Reads.little (hF : Reads q F) (hl : 1/2 ≤ β) (hk : 0 < k) :
    F =o[atTop] stripScale β k ↔ difference q bias =o[atTop] stripScale β k := by
  have he := (IsBigO.trans hF (root_cost hl)).trans_isLittleO (strip_little hk)
  constructor
  · intro h
    simpa using h.sub he
  · intro h
    simpa using he.add h

/-- A one-sided test with any fixed nonnegative logarithmic power.
The coefficient a is allowed to be negative. -/
theorem Reads.strip (hF : Reads q F) (hq : 1 < q) (ha : a ≠ 0)
    (hl : 1/2 ≤ β) (hk : 0 ≤ k) {C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ x in atTop, a * F x ≤ C * stripScale β k x) : QuasiRiemannHypothesis β := by
  obtain ⟨B,hB,hb⟩ := (IsBigO.trans hF (strip_unit hl hk)).exists_pos
  refine difference_strip hq ha hl (k := k) (C := C+|a| * B) (by positivity) ?_
  filter_upwards [h,hb.bound,eventually_gt_atTop 1] with x hx h' hx'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (strip_pos hx')] at h'
  have hu := mul_le_mul_of_nonneg_left h' (abs_nonneg a)
  change a * difference q bias x ≤ (C+|a| * B) * stripScale β k x
  linarith [neg_le_abs (a * (F x - difference q bias x)),
    abs_mul a (F x - difference q bias x)]

theorem Reads.quasi (hF : Reads q F) (hq : 1 < q) (hl : 1/2 ≤ β) (hk : 0 ≤ k)
    (h : F =O[atTop] stripScale β k) : QuasiRiemannHypothesis β := by
  obtain ⟨C,hC,hc⟩ := h.exists_pos
  refine hF.strip hq one_ne_zero hl hk hC ?_
  filter_upwards [hc.bound,eventually_gt_atTop 1] with x hx hx'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (strip_pos hx')] at hx
  rw [one_mul]
  exact (le_abs_self _).trans hx

lemma difference_reads (q : ℝ) : Reads q (difference q bias) := by
  unfold Reads
  simp only [sub_self]
  exact isBigO_zero _ _

theorem observed_reads {q : ℕ} (hq : 1 < q) : Reads q (observed q) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [observed_eq hq hx,sub_self,norm_zero,one_mul]
  exact norm_nonneg _

end
end MathPapers.VonKochPrimeError.Single
