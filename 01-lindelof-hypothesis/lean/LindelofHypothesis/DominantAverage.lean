module

public import LindelofHypothesis.AveragedPoles

/-! # Selection of a dominant surviving frequency -/

@[expose] public section
open Real Set Filter Metric Finset
open scoped Topology ComplexConjugate
namespace MathPapers.LindelofHypothesis
noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Selection
open scoped Classical
variable {ι : Type*} [Fintype ι] (D : DilationMix ι)

def everyBlock (a b L ℓ T : ℝ) (P : ℝ → Prop) : Prop :=
  ∀ t : ℝ, a*T ≤ t → t+L ≤ b*T →
    ∃ x : ℝ, t ≤ x ∧ x+ℓ ≤ t+L ∧ ∀ u ∈ Set.Icc x (x+ℓ), P u

theorem retained_dominance {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    {ρ : ℂ} {S : Finset ℂ} (hρ : ρ ∈ S) (hm : primeMask D ρ ≠ 0)
    (hscore : -1/2+6*δ < score c ρ 0)
    (hs : ∀ z ∈ S, 1/2 < z.re ∧ z.re < 1)
    (hr : ∀ z ∈ S, zetaPrimeResidue z ≠ 0)
    {A : ℂ → ℂ} (hA : ∀ z ∈ S, A z ≠ 0)
    (ha : ∀ z ∈ S, A (conj z) = conj (A z)) :
    ∃ a b L ℓ : ℝ, 0 < a ∧ a < b ∧ b < δ/50 ∧ 0 < L ∧ 0 < ℓ ∧
      ∀ᶠ T : ℝ in atTop, everyBlock a b L ℓ T (fun u =>
        exp ((-1/2+6*δ)*T) ≤ poleSignal (retainedPoles D S)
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
  obtain ⟨_,h⟩ := dominant_windows hc (div_pos hδ (by norm_num : (0:ℝ) < 50))
    hw hscore C hn hsym hreal
  exact h

theorem shifts_within_cutoff {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∀ j, |D.shift j| ≤ δ*T/200 := by
  have ht := ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_mul_atTop hδ).atTop_div_const
    (by norm_num : (0:ℝ) < 200)
  exact eventually_all.mpr fun j => ht.eventually (eventually_ge_atTop _)

/-- The prime sum is sampled on the original (unshifted) cutoff. -/
def boostedSample (W : ℝ → ℝ) (period δ T u : ℝ) : Prop :=
  period + exp ((-1/2+6*δ)*T) - exp ((-1/2+5*δ)*T) ≤
    primeSample (mixWindow D W) T u (δ*T/100)

theorem boosted_blocks {δ : ℝ} (hδ : 0 < δ) (hsmall : δ < 1/1000)
    {ρ : ℂ} (hρ : 1/2+10*δ < ρ.re) (hρ' : ρ.re < 1)
    (hv : zetaPrimeResidue ρ * primeMask D ρ ≠ 0)
    {period : ℝ} (hp : 0 < period) :
    ∃ a b L ℓ : ℝ, 0 < a ∧ a < b ∧ b < δ/50 ∧ 0 < L ∧ 0 < ℓ ∧
      ∀ᶠ T : ℝ in atTop, ∃ W, LogWindow period W ∧
        everyBlock a b L ℓ T (boostedSample D W period δ T) := by
  have hnear : ∀ᶠ c in 𝓝[>] (0:ℝ), -1/2+6*δ < score c ρ 0 := by
    have hc : Continuous (fun c => score c ρ 0) := by unfold score; fun_prop
    have hb : -1/2+6*δ < score 0 ρ 0 := by unfold score; linarith
    exact (hc.continuousAt.eventually (lt_mem_nhds hb)).filter_mono nhdsWithin_le_nhds
  have he := rational_gaussian δ hδ hsmall ρ hρ hρ' ⟨(),left_ne_zero_of_mul hv⟩
  obtain ⟨c,hc,hscore,S,hmem,_,hs,hr,hex⟩ :=
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and (hnear.and he)).exists
  obtain ⟨A,hA,ha,_,hb⟩ := hex period hp
  obtain ⟨a,b,L,ℓ,ha₀,hab,hbδ,hL,hℓ,hblocks⟩ := retained_dominance D hc hδ hmem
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
  unfold boostedSample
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

end
end MathPapers.LindelofHypothesis
