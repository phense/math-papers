module

public import VonKochPrimeError.Rate

/-!
# Detecting an excess near the lower edge of the prime range

Separate the growth rate B from the Gaussian error parameter δ in
Paper 01's DominantAverage argument. This lets the test window move
arbitrarily close to the lower cutoff while the dilation band moves
towards its upper endpoint. All the shifts still use one window.
-/

@[expose] public section
open Real Set Filter Finset
open scoped Topology ComplexConjugate Classical
open MathPapers.LindelofHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Selection

namespace MathPapers.VonKochPrimeError
noncomputable section

variable {ι : Type*} [Fintype ι] (D : DilationMix ι)

private theorem dominance {c B r : ℝ} (hc : 0 < c) (hradius : 0 < r)
    {ρ : ℂ} {S : Finset ℂ} (hρ : ρ ∈ S) (hm : primeMask D ρ ≠ 0)
    (hscore : B < score c ρ 0)
    (hs : ∀ z ∈ S, 1/2 < z.re ∧ z.re < 1)
    (hr : ∀ z ∈ S, zetaPrimeResidue z ≠ 0)
    {A : ℂ → ℂ} (hA : ∀ z ∈ S, A z ≠ 0)
    (ha : ∀ z ∈ S, A (conj z) = conj (A z)) :
    ∃ a b L ℓ : ℝ, 0 < a ∧ a < b ∧ b < r ∧ 0 < L ∧ 0 < ℓ ∧
      ∀ᶠ T : ℝ in atTop, everyBlock a b L ℓ T (fun u =>
        exp (B*T) ≤ poleSignal (retainedPoles D S)
          (fun z => zetaPrimeResidue z * A z * primeMask D z) c T u) := by
  let C (_ : Unit) (z : ℂ) := zetaPrimeResidue z * A z * primeMask D z
  have hw : ρ ∈ retainedPoles D S := mem_filter.mpr ⟨hρ,hm⟩
  have hn : ∀ z ∈ retainedPoles D S, ∃ g, C g z ≠ 0 := by
    intro z hz
    obtain ⟨hz',hv⟩ := mem_filter.mp hz
    exact ⟨(),mul_ne_zero (mul_ne_zero (hr z hz') (hA z hz')) hv⟩
  have hsym : ∀ z ∈ retainedPoles D S, ∀ g, C g (conj z) = conj (C g z) := by
    intro z hz g
    have hu := (mem_filter.mp hz).1
    unfold C
    rw [rational_residue_conj (hs z hu).1,ha z hu,primeMask_conj,map_mul,map_mul]
  have hreal : ∀ z ∈ retainedPoles D S, z.im = 0 → ∑ g, C g z = 0 := by
    intro z hz him
    have hu := (mem_filter.mp hz).1
    have he : (z.re:ℂ) = z := Complex.ext (by simp) (by simp [him])
    have hv := zetaPrimeResidue_real (show 0 < z.re by linarith [(hs z hu).1]) (hs z hu).2
    rw [he] at hv
    exact False.elim (hr z hu hv)
  obtain ⟨_,h⟩ := dominant_windows hc hradius
    hw hscore C hn hsym hreal
  exact h

private theorem detected_blocks {δ B : ℝ} (hδ : 0 < δ) (hsmall : δ < 1/1000)
    {ρ : ℂ} (hρ : 1/2+10*δ < ρ.re) (hρ' : ρ.re < 1) (hB : B < ρ.re - 1)
    (hv : zetaPrimeResidue ρ * primeMask D ρ ≠ 0)
    {period : ℝ} (hp : 0 < period) :
    ∃ a b L ℓ : ℝ, 0 < a ∧ a < b ∧ b < δ/50 ∧ 0 < L ∧ 0 < ℓ ∧
      ∀ᶠ T : ℝ in atTop, ∃ W, LogWindow period W ∧
        everyBlock a b L ℓ T (fun u =>
          period + exp (B*T) - exp ((-1/2+5*δ)*T) ≤
            primeSample (mixWindow D W) T u (δ*T/100)) := by
  have hnear : ∀ᶠ c in 𝓝[>] (0:ℝ), B < score c ρ 0 := by
    have hc : Continuous (fun c => score c ρ 0) := by unfold score; fun_prop
    have hb : B < score 0 ρ 0 := by unfold score; linarith
    exact (hc.continuousAt.eventually (lt_mem_nhds hb)).filter_mono nhdsWithin_le_nhds
  have he := rational_gaussian δ hδ hsmall ρ hρ hρ' ⟨(),left_ne_zero_of_mul hv⟩
  obtain ⟨c,hc,hscore,S,hmem,_,hs,hr,hex⟩ :=
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and (hnear.and he)).exists
  obtain ⟨A,hA,ha,_,hb⟩ := hex period hp
  obtain ⟨a,b,L,ℓ,ha₀,hab,hbδ,hL,hℓ,hblocks⟩ := dominance D hc (div_pos hδ (by norm_num : (0:ℝ) < 50)) hmem
    (right_ne_zero_of_mul hv) hscore hs (fun z hz => (hr z hz).choose_spec) hA ha
  refine ⟨a,b,L,ℓ,ha₀,hab,hbδ,hL,hℓ,?_⟩
  filter_upwards [hb,hblocks,shifts_within_cutoff D hδ,eventually_gt_atTop 0]
    with T hw hd hsft ht
  obtain ⟨W,hw,hl,hper,hbound⟩ := hw
  refine ⟨W,⟨hw,hl,hper⟩,fun t ht₀ ht₁ => ?_⟩
  obtain ⟨x,hx,hx',hsig⟩ := hd t ht₀ ht₁
  refine ⟨x,hx,hx',fun u hu => ?_⟩
  have hu₀ := (mul_pos ha₀ ht).le.trans (ht₀.trans (hx.trans hu.1))
  have hu₁ := (hu.2.trans (hx'.trans ht₁)).trans (mul_le_mul_of_nonneg_right hbδ.le ht.le)
  have he₁ : zetaPrimeResidue 1 = 1 := by rw [zetaPrimeResidue_right (by simp)]; simp
  refine (sub_le_sub (add_le_add le_rfl (hsig u hu)) le_rfl).trans ?_
  apply averaged_gaussian_bound D hw (R := δ*T/200)
    (S := S) (C := fun z => zetaPrimeResidue z * A z) (c := c)
    (fun j => by linarith [hsft j])
  intro j
  have h₀ : |u + D.shift j| ≤ δ*T := by
    have hs' := abs_le.mp (hsft j)
    rw [div_mul_eq_mul_div] at hu₁
    exact abs_le.mpr ⟨by linarith [mul_pos hδ ht],by linarith [mul_pos hδ ht]⟩
  have h := hbound () (u + D.shift j) (δ*T/200) h₀ (by linarith [mul_pos hδ ht])
  rw [he₁,Complex.one_re,mul_one] at h
  exact h

/-- Translate the window while leaving every averaging shift unchanged. -/
private theorem translate_window {P : ℝ} {W : ℝ → ℝ} (hw : LogWindow P W) (d : ℝ) :
    LogWindow P (fun x => W (x+d)) := by
  refine ⟨fun _ => hw.nonneg _, fun x y => ?_, fun x s => ?_⟩
  · simpa only [add_sub_add_right_eq_sub] using hw.lip (x+d) (y+d)
  · simpa only [add_right_comm x d] using hw.periodize (x+d) s

/-- A translated kernel inside a larger cutoff. -/
private theorem move_sample {P : ℝ} {W : ℝ → ℝ} (hw : LogWindow P W)
    {T u R T' u' R' d : ℝ} (ht : T'-u' = T-u+d) (hr : |d| + R ≤ R') :
    primeSample (mixWindow D W) T u R ≤
      primeSample (mixWindow D (fun x => W (x+d))) T' u' R' := by
  have he : primeSample (mixWindow D W) T u R =
      primeSample (mixWindow D W) T' (u'+d) R := by
    unfold primeSample
    apply tsum_congr
    intro p
    unfold sampleTerm
    rw [show log (p.val:ℝ) - T + u = log (p.val:ℝ) - T' + (u'+d) by linarith]
  have hw' : (fun x => mixWindow D W (x+d)) = mixWindow D (fun x => W (x+d)) := by
    ext x
    unfold mixWindow
    simp only [add_right_comm x d]
  rw [he, ← hw']
  exact primeSample_shift (logWindow_mix D hw).nonneg hr


private theorem choose_parameters {J : ℕ} {β : ℝ} {z : ℂ}
    (hβ : 1/2 ≤ β) (hz : β < z.re) :
    ∃ B a δ : ℝ, B < z.re - 1 ∧ 0 < a ∧ a < 1/2 ∧
      (β-1)*edge J < B*(edge J+2*a) ∧
      0 < δ ∧ δ < 1/1000 ∧ 1/2+10*δ < z.re ∧ -1/2+5*δ < B ∧
      δ*(edge J+2*a) < a := by
  obtain ⟨B,hb,hb'⟩ := exists_between (sub_lt_sub_right hz 1)
  have he := edge_pos J
  have ha : ∀ᶠ a : ℝ in 𝓝[>] 0, (β-1)*edge J < B*(edge J+2*a) := by
    have hc : Continuous (fun a : ℝ => B*(edge J+2*a)) := by fun_prop
    have h : (β-1)*edge J < B*(edge J+2*0) := by
      simpa using mul_lt_mul_of_pos_right hb he
    exact (hc.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have small {r : ℝ} (hr : 0 < r) : ∀ᶠ a : ℝ in 𝓝[>] 0, a < r :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)
  obtain ⟨a,ha₀,ha₁,ha'⟩ := ((eventually_mem_set.mpr
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).and
    ((small (by norm_num : (0 : ℝ) < 1/2)).and ha)).exists
  change 0 < a at ha₀
  have hp : 0 < edge J + 2*a := by positivity
  obtain ⟨δ,hδ,hs,hz',hb'',he'⟩ := ((eventually_mem_set.mpr
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).and
    ((small (by norm_num : (0 : ℝ) < 1/1000)).and
    ((small (by linarith : 0 < (z.re-1/2)/10)).and
    ((small (by linarith : 0 < (B+1/2)/5)).and
      (small (div_pos ha₀ hp)))))).exists
  exact ⟨B,a,δ,hb',ha₀,ha₁,ha',hδ,hs,by linarith,by linarith,(lt_div_iff₀ hp).mp he'⟩

private theorem signal_margin {E B K δ : ℝ} (he : 0 < E)
    (hk : K < B * E) (hd : -1/2+5*δ < B) :
    ∀ᶠ b : ℕ in atTop, 2 * exp (K * log b) ≤
      exp (B * (E * log b)) - exp ((-1/2+5*δ)*(E * log b)) := by
  have hlog : Tendsto (fun b : ℕ => log b) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h (r : ℝ) (hr : r < B*E) : ∀ᶠ b : ℕ in atTop,
      3 * exp (r * log b) ≤ exp (B * (E * log b)) := by
    filter_upwards [(hlog.const_mul_atTop (sub_pos.mpr hr)).eventually
      (eventually_ge_atTop (log 3))] with b hb
    change log 3 ≤ (B * E - r) * log b at hb
    calc
      _ = exp (log 3 + r * log b) := by rw [exp_add,exp_log (by norm_num)]
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  filter_upwards [h K hk, h _ (mul_lt_mul_of_pos_right hd he)] with b hb hb'
  rw [mul_assoc (-1/2+5*δ)] at hb'
  linarith


private theorem translate_blocks {lo hi L ℓ T r : ℝ} {P : ℝ → Prop}
    (h : everyBlock lo hi L ℓ T P) :
    everyBlock (lo+r) (hi+r) L ℓ T (fun u => P (u-r*T)) := by
  intro t ht ht'
  obtain ⟨x,hx,hx',hs⟩ := h (t-r*T) (by linarith) (by linarith)
  refine ⟨x+r*T,by linarith,by linarith,fun u hu => hs _ ?_⟩
  exact ⟨by linarith [hu.1],by linarith [hu.2]⟩

/-- A visible zero strictly past the requested exponent forces failure at
every sufficiently large base. The band has one regularity constant and
each base needs only one window for the entire band. -/
theorem excess_at_rate {J q : ℕ} (hJ : 0 < J) (hq : 1 < q)
    {β : ℝ} (hβ : 1/2 ≤ β) {z : ℂ} (hz : β < z.re) (hr : z.re < 1)
    (hv : zetaPrimeResidue z * primeMask D z ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ b : ℕ in atTop, ∃ H, RegularH b (b^J) k H ∧
      ExcessAt D q J b β H := by
  obtain ⟨B,a,δ,hb,ha,ha',hmargin,hδ,hs,hz',hb',he⟩ := choose_parameters (J := J) hβ hz
  let E := edge J + 2*a
  let r := (1-a)/E
  have he₀ : 0 < E := add_pos (edge_pos _) (by positivity)
  have he₁ : (J:ℝ) ≤ E := by unfold E edge; linarith [Nat.cast_nonneg (α := ℝ) J]
  have hr₀ : 0 < r := div_pos (by linarith) he₀
  have hrE : r * E = 1-a := div_mul_cancel₀ _ he₀.ne'
  have hp : 0 < log q := log_pos (by exact_mod_cast hq)
  obtain ⟨lo,hi,L,ℓ,hlo,hw,hhi,hL,hℓ,hd⟩ := detected_blocks D hδ hs hz' hr hb hv hp
  obtain ⟨k,hk,hpack⟩ := pack (add_pos hlo hr₀) (add_lt_add_left hw r) hL hℓ
  refine ⟨k,hk,?_⟩
  have hlog : Tendsto (fun b : ℕ => log ((b ^ J : ℕ) : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop hJ.ne'))
  have hbase : Tendsto (fun b : ℕ => log b) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1,hlog.eventually (eventually_ge_atTop (1/k)),
    (hbase.const_mul_atTop he₀).eventually hd,signal_margin he₀ hmargin hb'] with b h1 hm h hv'
  have hl : 0 < log b := log_pos (by exact_mod_cast h1)
  have hmT : log ((b^J : ℕ) : ℝ) ≤ E * log b := by
    rw [Nat.cast_pow,log_pow]
    exact mul_le_mul_of_nonneg_right he₁ hl.le
  have hhiT : (hi+r)*(E*log b) ≤ log b := by
    have hc : (hi+r)*E ≤ 1 := by
      change δ*E < a at he
      linarith [mul_lt_mul_of_pos_right hhi he₀]
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hl.le hc
  obtain ⟨W,hw',hsig⟩ := h
  obtain ⟨H,hH,hgood⟩ := hpack b (b^J) (E * log b) _ h1.le hm hmT hhiT
    (translate_blocks (r := r) hsig)
  let d := (1/2-a)*log b
  refine ⟨H,hH,_,translate_window hw' d,fun s hs' => ?_⟩
  refine le_trans (by linarith only [hv'] :
    log q + 2 * exp ((β-1)*edge J*log b) ≤ log q + exp (B*(E*log b)) -
      exp ((-1/2+5*δ)*(E*log b))) (((hgood s hs').2).trans ?_)
  apply move_sample D hw'
  · rw [log_scale, ← mul_assoc r,hrE]
    unfold E d
    ring
  · have hd₀ : 0 ≤ d := mul_nonneg (by linarith) hl.le
    rw [abs_of_nonneg hd₀]
    change δ*E < a at he
    unfold d
    linarith [mul_lt_mul_of_pos_right he hl,mul_pos ha hl]

variable {D} {J q : ℕ} {β : ℝ} {z : ℂ}

theorem mask_eq_zero_of_rate (hq : 1 < q) (hJ : 0 < J) (hβ : 1/2 ≤ β)
    (test : PassesRate D q J β) (hl : β < z.re) (hr : z.re < 1)
    (hz : riemannZeta z = 0) : primeMask D z = 0 := by
  by_contra hm
  obtain ⟨k,hk,he⟩ := excess_at_rate D hJ hq hβ hl hr
    (mul_ne_zero (zetaPrimeResidue_nonzero hr hz) hm)
  obtain ⟨b,hb,H,hH,hw⟩ := ((test k hk).and_eventually he).exists
  exact hb H hH hw

/-- One fixed power suffices when the margin is measured at the lower edge. -/
theorem quasi_of_rate (hq : 1 < q) (hJ : 0 < J) (hβ : 1/2 ≤ β)
    (visible : ∀ z : ℂ, β < z.re → z.re < 1 → primeMask D z ≠ 0)
    (test : PassesRate D q J β) : QuasiRiemannHypothesis β := by
  intro z _ hr hz
  exact le_of_not_gt fun hl => visible z hl hr (mask_eq_zero_of_rate hq hJ hβ test hl hr hz)

end
end MathPapers.VonKochPrimeError
