module

public import VonKochPrimeError.Density
public import VonKochPrimeError.ErrorTests

/-!
# An endpoint bound without selecting a dilation

Extend the cutoff by one unit on each side in the logarithmic variable.
The enlarged weight tapers to zero, stays below the original window and
agrees with it at every sampled prime. The integrated discrepancy thus
pays for the hard cutoff with no pointwise error at the two endpoints.
-/

@[expose] public section
open Real Set Filter Finset MeasureTheory
open scoped Topology Classical
open MathPapers.LindelofHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace MathPapers.VonKochPrimeError
noncomputable section

/-- The lower endpoint on the ordinary scale is exp (T-u-R).
All choices of period, location, radius and window use one constant. -/
def UniformSamples : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ P T u R : ℝ, 0 < P → 0 ≤ R → 2 ≤ T-u-R →
    ∀ W : ℝ → ℝ, LogWindow P W →
      primeSample W T u R ≤ P + C * exp (-(T-u-R)/2)

private lemma window_le_one {P : ℝ} {W : ℝ → ℝ} (hw : LogWindow P W) (x : ℝ) : W x ≤ 1 := by
  simpa using hw.periodize x {0}

private lemma window_lipschitz {P : ℝ} {W : ℝ → ℝ} (hw : LogWindow P W) :
    LipschitzWith 1 W := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
  have h := hw.lip y x
  rw [abs_sub_comm y x] at h
  constructor <;> linarith [hw.lip x y]

private def taper (W : ℝ → ℝ) (T u R t : ℝ) : ℝ :=
  min (W (t-T+u)) (max 0 (R+1-|t-T+u|))

private lemma taper_lipschitz {P : ℝ} {W : ℝ → ℝ} (hw : LogWindow P W) (T u R : ℝ) :
    LipschitzWith 1 (taper W T u R) := by
  have h₁ : LipschitzWith 1 (fun t => W (t-T+u)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa only [Real.dist_eq,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right] using
      (window_lipschitz hw).dist_le_mul (x-T+u) (y-T+u)
  have h₂ : LipschitzWith 1 (fun t => R+1-|t-T+u|) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,sub_sub_sub_cancel_left]
    simpa only [add_sub_add_right_eq_sub,sub_sub_sub_cancel_right,abs_sub_comm y x] using
      abs_abs_sub_abs_le_abs_sub (y-T+u) (x-T+u)
  unfold taper
  simpa only [max_eq_right (zero_le_one' _),max_self] using
    h₁.min ((LipschitzWith.const 0).max h₂)

private lemma taper_nonneg {P : ℝ} {W : ℝ → ℝ} (hw : LogWindow P W) (T u R t : ℝ) :
    0 ≤ taper W T u R t := le_min (hw.nonneg _) (le_max_left ..)

private lemma taper_zero {P T u R t : ℝ} {W : ℝ → ℝ} (hw : LogWindow P W)
    (ht : R+1 ≤ |t-T+u|) : taper W T u R t = 0 := by
  rw [taper,max_eq_left (sub_nonpos.mpr ht),min_eq_right (hw.nonneg _)]

private lemma taper_sample {P T u R : ℝ} {W : ℝ → ℝ} (hw : LogWindow P W) :
    primeSample W T u R ≤ ∑ p ∈ ⌊exp (T-u+R+1)⌋₊.primesLE,
      log p * (taper W T u R (log p) / p) := by
  let S := {p : Nat.Primes | |log p.val - T + u| ≤ R}
  have hb (p : Nat.Primes) (h : p ∈ S) : p.val ≤ ⌊exp (T-u+R+1)⌋₊ := by
    have hh : |log p.val - T + u| ≤ R := h
    apply Nat.le_floor
    rw [← log_le_iff_le_exp (by exact_mod_cast p.prop.pos)]
    linarith [le_abs_self (log p.val - T + u)]
  have hfin : S.Finite := ((Set.finite_Iic ⌊exp (T-u+R+1)⌋₊).preimage
    Nat.Primes.coe_nat_injective.injOn).subset hb
  let s := hfin.toFinset
  have hs (p) : p ∈ s ↔ |log p.val - T + u| ≤ R := hfin.mem_toFinset
  let g (p : ℕ) := log p * (taper W T u R (log p) / p)
  let idx (p : Nat.Primes) : ℕ := p.val
  have inj : Function.Injective idx := Nat.Primes.coe_nat_injective
  have hi : s.image idx ⊆ ⌊exp (T-u+R+1)⌋₊.primesLE := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
    exact Nat.mem_primesLE.mpr ⟨hb p ((hs p).mp hp),p.prop⟩
  have hg (n : ℕ) : 0 ≤ g n :=
    mul_nonneg (Real.log_natCast_nonneg _) (div_nonneg (taper_nonneg hw ..) (by positivity))
  calc
    _ = ∑ p ∈ s, sampleTerm W T u R p := by
      apply tsum_eq_sum
      intro p hp
      simp only [sampleTerm,ite_eq_right (mt (hs p).mpr hp),mul_zero]
    _ ≤ ∑ p ∈ s.image idx, g p := by
      rw [Finset.sum_image inj.injOn]
      refine sum_le_sum fun p hp => ?_
      have ht := (hs p).mp hp
      have hw' : W (log p.val-T+u) ≤ max 0 (R+1-|log p.val-T+u|) :=
        le_max_of_le_right (by linarith [window_le_one hw (log p.val-T+u)])
      unfold g idx
      rw [sampleTerm,ite_eq_left ht,taper,min_eq_left hw']
      exact (mul_le_mul_of_nonneg_right (primeLogWeight_le p) (hw.nonneg _)).trans_eq (by ring)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hi (fun n _ _ => hg n)


/-- A bound for each location and each window. There is no band,
sampling exponent or restriction on the period beyond positivity. -/
theorem uniform_of_rh (rh : RiemannHypothesis) : UniformSamples := by
  obtain ⟨C,hC,h⟩ := Spectrum.signed_window rh
  refine ⟨C*exp (1/2),by positivity,fun P T u R hp hR hx W hw => ?_⟩
  let a := exp (T-u-R-1)
  let b := exp (T-u+R+1)
  have he : log a = T-u-R-1 := log_exp _
  have he' : log b = T-u+R+1 := log_exp _
  have ha : 2 ≤ a := by
    unfold a
    linarith [add_one_le_exp (T-u-R-1)]
  have hab : a ≤ b := exp_le_exp.mpr (by linarith)
  have hh : ∀ t, |taper W T u R t| ≤ 1 := by
    intro t
    rw [abs_of_nonneg (taper_nonneg hw ..)]
    exact (min_le_left ..).trans (window_le_one hw _)
  have hl : ∀ t ≤ log a, taper W T u R t = 0 := by
    intro t ht
    apply taper_zero hw
    linarith [neg_le_abs (t-T+u)]
  have hr : taper W T u R (log b) = 0 := taper_zero hw
    (by linarith [le_abs_self (log b-T+u)])
  have h₁ := (abs_le.mp (h a b ha hab _ hh (taper_lipschitz hw T u R) hl hr)).2
  have hw' : LogWindow P (fun t => W (t-T+u)) := by
    refine ⟨fun _ => hw.nonneg _,fun x y => ?_,fun x s => ?_⟩
    · simpa only [add_sub_add_right_eq_sub,sub_sub_sub_cancel_right] using
        hw.lip (x-T+u) (y-T+u)
    · simp_rw [show ∀ k : ℤ, x + k*P-T+u = x-T+u + k*P by intro k; ring]
      exact hw.periodize _ s
  have hlog := log_le_log (by linarith : 0 < a) hab
  have h₂ : (∫ t in log a..log b, taper W T u R t) ≤ P := by
    refine le_trans ?_ (window_mass hp hw' hlog)
    exact intervalIntegral.integral_mono_on hlog
      ((taper_lipschitz hw T u R).continuous.intervalIntegrable ..)
      ((window_lipschitz hw').continuous.intervalIntegrable ..) fun _ _ => min_le_left ..
  have hc : C / √a = C * exp (1/2) * exp (-(T-u-R)/2) := by
    unfold a
    rw [← exp_half,div_eq_mul_inv,← exp_neg,mul_assoc,← exp_add]
    congr 2
    ring
  refine (taper_sample hw).trans ?_
  rw [← hc]
  change (∑ p ∈ ⌊b⌋₊.primesLE, log p * (taper W T u R (log p) / p)) ≤ _
  linarith


/-- No upper cutoff. The window is evaluated at the absolute logarithm. -/
def tailTerm (L : ℝ) (W : ℝ → ℝ) (p : Nat.Primes) : ℝ :=
  if L ≤ log p.val then primeLogWeight p * W (log p.val) else 0

def TailEstimate (P C : ℝ) : Prop :=
  ∀ L : ℝ, 2 ≤ L → ∀ W : ℝ → ℝ, LogWindow P W →
    Summable (tailTerm L W) ∧ ∑' p, tailTerm L W p ≤ P + C * exp (-L/2)

private lemma translate_window {P : ℝ} {W : ℝ → ℝ} (hw : LogWindow P W) (v : ℝ) :
    LogWindow P (fun t => W (t+v)) := by
  refine ⟨fun _ => hw.nonneg _,fun x y => ?_,fun x s => ?_⟩
  · simpa only [add_sub_add_right_eq_sub] using hw.lip (x+v) (y+v)
  · simp_rw [show ∀ k : ℤ, x + k*P + v = x+v + k*P by intro k; ring]
    exact hw.periodize _ s

theorem tails_of_uniform (h : UniformSamples) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 0 < P → TailEstimate P C := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun P hp L hL W hw => ?_⟩
  have hn : 0 ≤ tailTerm L W := by
    intro p
    change 0 ≤ tailTerm L W p
    rw [tailTerm]
    split
    · exact mul_nonneg (primeLogWeight_pos p).le (hw.nonneg _)
    · exact le_rfl
  have hb (s : Finset Nat.Primes) : ∑ p ∈ s, tailTerm L W p ≤ P + C * exp (-L/2) := by
    rcases s.eq_empty_or_nonempty with rfl|hs
    · rw [sum_empty]
      positivity
    obtain ⟨q,_,hmax⟩ := s.exists_max_image (fun p => log p.val) hs
    let R := max 0 (log q.val - L)
    let T := L + R
    let V (t : ℝ) := W (t+T)
    have hR : 0 ≤ R := le_max_left ..
    have he : T-0-R = L := by unfold T; ring
    have hu := h P T 0 R hp hR (he.symm ▸ hL) V (translate_window hw T)
    rw [he] at hu
    have hg (p : Nat.Primes) : 0 ≤ sampleTerm V T 0 R p := by
      rw [sampleTerm]
      apply mul_nonneg (primeLogWeight_pos p).le
      split
      · exact hw.nonneg _
      · exact le_rfl
    refine le_trans (sum_le_sum (g := sampleTerm V T 0 R) ?_) (le_trans
      ((sampleTerm_summable V T 0 R).sum_le_tsum s (fun p _ => hg p)) hu)
    intro p hp'
    rw [tailTerm]
    split
    next ht =>
      have hh : |log p.val - T + 0| ≤ R := by
        have hq : log q.val-L ≤ R := le_max_right ..
        unfold T
        exact abs_le.mpr ⟨by linarith,by linarith [hmax p hp']⟩
      rw [sampleTerm,ite_eq_left hh,add_zero]
      unfold V
      rw [sub_add_cancel]
    next => exact hg p
  exact ⟨summable_of_sum_le hn hb,Real.tsum_le_of_sum_le hn hb⟩

theorem sample_of_tail {P C : ℝ} (h : TailEstimate P C) {T u R : ℝ}
    (hx : 2 ≤ T-u-R) {W : ℝ → ℝ} (hw : LogWindow P W) :
    primeSample W T u R ≤ P + C * exp (-(T-u-R)/2) := by
  obtain ⟨hi,he⟩ := h _ hx _ (translate_window hw (u-T))
  refine le_trans ((sampleTerm_summable W T u R).tsum_le_tsum ?_ hi) he
  intro p
  rw [sampleTerm,tailTerm]
  split
  next ht =>
    rw [ite_eq_left (show T-u-R ≤ log p.val by linarith [(abs_le.mp ht).1]),
      show log p.val - T + u = log p.val + (u-T) by ring]
  next =>
    rw [mul_zero]
    split
    · exact mul_nonneg (primeLogWeight_pos p).le (hw.nonneg _)
    · exact le_rfl


/-- The gap forced by one regular band absorbs an arbitrary constant
in the endpoint estimate. -/
theorem eventual_of_tail {q J : ℕ} (hJ : 0 < J)
    {C : ℝ} (hC : 0 < C) (h : TailEstimate (log q) C)
    {ι : Type*} [Fintype ι] (D : DilationMix ι) :
    EventuallyPassesRate D q J (1/2) := by
  intro k hk
  have hbase : Tendsto (fun b : ℕ => log b) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd : 0 < k^2*(J:ℝ)/2 := by positivity
  filter_upwards [eventually_gt_atTop 1,
    (hbase.const_mul_atTop (edge_pos J)).eventually (eventually_ge_atTop 2),
    (hbase.const_mul_atTop hd).eventually (eventually_ge_atTop (log C))] with b hb he hgap
  intro H hH hex
  obtain ⟨s,hs,hlog⟩ := regular_dilation hb hJ hk hH
  obtain ⟨W,hw,hbad⟩ := hex
  change 2 ≤ edge J * log b at he
  change log C ≤ k^2*J/2 * log b at hgap
  have hl : 0 < log b := log_pos (by exact_mod_cast hb)
  let L := log (Xval b (b^J)) - log s - log b / 2
  have hL : edge J * log b + k^2*J*log b ≤ L := by
    unfold L
    rw [log_scale]
    linarith
  have hL' : 2 ≤ L := by linarith [mul_pos hd hl]
  have h₁ := sample_of_tail (T := log (Xval b (b^J))) (u := log s) (R := log b/2)
    h hL' (logWindow_mix D hw)
  have hc : C * exp (-L/2) ≤ exp ((1/2-1)*edge J*log b) := by
    nth_rw 1 [← exp_log hC]
    rw [← exp_add,exp_le_exp]
    linarith
  have hh := (hbad s hs).trans h₁
  change _ ≤ log q + C * exp (-L/2) at hh
  linarith [exp_pos ((1/2-1)*edge J*log b)]

/-- One fixed period suffices. The resulting condition makes no
reference to bands, powers, dilations, or zeros. -/
theorem tail_iff_rh {q : ℕ} (hq : 1 < q) :
    (∃ C : ℝ, 0 < C ∧ TailEstimate (log q) C) ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨C,hC,h⟩
    exact (pair_rate_iff_rh (log 2) hq (by decide : 0 < 1)).mp
      (eventual_of_tail (by decide) hC h _).frequently
  · intro rh
    obtain ⟨C,hC,h⟩ := tails_of_uniform (uniform_of_rh rh)
    exact ⟨C,hC,h _ (log_pos (by exact_mod_cast hq))⟩

theorem uniform_iff_rh : UniformSamples ↔ RiemannHypothesis := by
  refine ⟨fun h => ?_,uniform_of_rh⟩
  obtain ⟨C,hC,h⟩ := tails_of_uniform h
  exact (tail_iff_rh (by decide : 1 < 2)).mp ⟨C,hC,h _ (log_pos (by norm_num))⟩

theorem tail_iff_von_koch {q : ℕ} (hq : 1 < q) :
    (∃ C : ℝ, 0 < C ∧ TailEstimate (log q) C) ↔
      ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x →
        |(⌊x⌋₊.primeCounting:ℝ) - TauCeti.Real.logIntegral x| ≤ B * √x * log x :=
  (tail_iff_rh hq).trans (((pair_rate_iff_rh (log 2) (by decide : 1 < 2)
    (by decide : 0 < 1)).symm).trans binary_test_iff_von_koch)

end
end MathPapers.VonKochPrimeError
