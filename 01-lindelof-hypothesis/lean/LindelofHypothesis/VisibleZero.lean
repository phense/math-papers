module

public import LindelofHypothesis.NearbyLindelof
public import Mathlib.Analysis.Complex.Circle

/-! # A zero surviving a fixed average of prime sums -/

@[expose] public section
open Real Set Filter Metric Finset
open scoped Topology ComplexConjugate
namespace MathPapers.LindelofHypothesis
noncomputable section

section
/-- A fixed probability distribution on real shifts. Different indices may give the same shift. -/
structure DilationMix (ι : Type*) [Fintype ι] where
  shift : ι → ℝ
  weight : ι → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

variable {ι : Type*} [Fintype ι] (D : DilationMix ι)

/-- The multiplier of a pole at z after averaging the translated prime sums. -/
def primeMask (z : ℂ) : ℂ :=
  ∑ j, (D.weight j : ℂ) * Complex.exp (-(z - 1) * D.shift j)

theorem primeMask_one : primeMask D 1 = 1 := by
  simpa [primeMask] using congrArg Complex.ofReal D.total

theorem primeMask_conj (z : ℂ) : primeMask D (conj z) = conj (primeMask D z) := by
  simp [primeMask, map_sum, ← Complex.exp_conj]

def dilationPhase (t : ℝ) (j : ι) : Circle := Circle.exp (-t * D.shift j)

def phaseMask (χ : ι → Circle) (z : ℂ) : ℂ :=
  ∑ j, (D.weight j : ℂ) * (χ j : ℂ) * Complex.exp (-(z - 1) * D.shift j)

theorem phaseMask_one (z : ℂ) : phaseMask D 1 z = primeMask D z := by
  simp [phaseMask, primeMask]

theorem phaseMask_translate (χ : ι → Circle) (z : ℂ) (t : ℝ) :
    phaseMask D χ (z + t * Complex.I) = phaseMask D (χ * dilationPhase D t) z := by
  unfold phaseMask
  refine sum_congr rfl fun j _ => ?_
  rw [Pi.mul_apply, Circle.coe_mul, dilationPhase, Circle.coe_exp, Complex.ofReal_mul,
    Complex.ofReal_neg, show -(z + t * Complex.I - 1) * D.shift j =
      -(t:ℂ) * D.shift j * Complex.I + -(z - 1) * D.shift j by ring, Complex.exp_add]
  ring

theorem phaseMask_continuous : Continuous (fun p : (ι → Circle) × ℂ => phaseMask D p.1 p.2) := by
  unfold phaseMask
  apply continuous_finsetSum
  intro j _
  have hc : Continuous (fun p : (ι → Circle) × ℂ => ((p.1 j : Circle) : ℂ)) :=
    continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)
  exact (continuous_const.mul hc).mul (by fun_prop)

theorem phaseMask_analytic (χ : ι → Circle) : AnalyticOnNhd ℂ (phaseMask D χ) Set.univ := by
  intro z _
  unfold phaseMask
  apply Finset.analyticAt_fun_sum
  intro j _
  exact analyticAt_const.mul (((analyticAt_id.sub analyticAt_const).neg.mul analyticAt_const).cexp')

/-- Every limit of the translates has a nonzero value. Translating back by the
approximating phases recovers the normalization at one in the limit. -/
theorem phaseMask_nontrivial {t : ℕ → ℝ} {χ : ι → Circle}
    (ht : Tendsto (fun n => dilationPhase D (t n)) atTop (𝓝 χ)) :
    ¬Set.EqOn (phaseMask D χ) 0 Set.univ := by
  intro hz
  have hd := (tendsto_const_nhds (x := χ)).div' ht
  rw [div_self'] at hd
  have hm : Tendsto (fun n => phaseMask D (χ / dilationPhase D (t n)) 1) atTop (𝓝 1) := by
    have hc := ((phaseMask_continuous D).tendsto ((1 : ι → Circle), (1 : ℂ))).comp
      (hd.prodMk_nhds tendsto_const_nhds)
    rwa [phaseMask_one, primeMask_one] at hc
  have he (n : ℕ) : phaseMask D (χ / dilationPhase D (t n)) 1 = 0 := by
    have hn : dilationPhase D (-t n) = (dilationPhase D (t n))⁻¹ := by
      ext1 j
      simp [dilationPhase, Circle.exp_neg]
    have h := hz (Set.mem_univ (1 + (-t n : ℝ) * Complex.I))
    rw [phaseMask_translate, hn, ← div_eq_mul_inv] at h
    exact h
  simp_rw [he] at hm
  exact one_ne_zero (tendsto_nhds_unique hm tendsto_const_nhds)

end

section
variable {ι : Type*} [Fintype ι] (D : DilationMix ι)

theorem phaseMask_line {χ : ι → Circle} (hc : ¬Set.EqOn (phaseMask D χ) 0 Set.univ)
    {a : ℝ} (ha : 0 < a) (σ : ℝ) :
    ∃ v ∈ Set.Ioo (-a) a, ∀ x ∈ Set.Icc σ 1, phaseMask D χ (x + v * Complex.I) ≠ 0 := by
  let R : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) ''
    (Set.Icc σ 1 ×ˢ Set.Icc (-a) a)
  have hr : IsCompact R := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hh := ((phaseMask_analytic D χ).eqOn_zero_or_eventually_ne_zero_of_preconnected
    isPreconnected_univ).resolve_left hc
  have hf : (R \ {z | phaseMask D χ z ≠ 0}).Finite :=
    hr.finite_sdiff_of_mem_codiscreteWithin (codiscreteWithin_mono (Set.subset_univ R) hh)
  have hsub : ¬Set.Ioo (-a) a ⊆ Complex.im '' (R \ {z | phaseMask D χ z ≠ 0}) :=
    fun h => (Set.Ioo_infinite (show -a < a by linarith)) ((hf.image _).subset h)
  obtain ⟨v,hv,hn⟩ := Set.not_subset.mp hsub
  refine ⟨v,hv,fun x hx he => hn ⟨x + v * Complex.I, ⟨?_,fun h => h he⟩,by simp⟩⟩
  exact ⟨(x,v),⟨hx,Set.Ioo_subset_Icc_self hv⟩,rfl⟩

/-- Nonvanishing along a compact segment persists for nearby heights and phases. -/
theorem phaseMask_tube {χ : ι → Circle} {σ v : ℝ}
    (hn : ∀ x ∈ Set.Icc σ 1, phaseMask D χ (x + v * Complex.I) ≠ 0) :
    ∃ h : ℝ, 0 < h ∧ ∀ᶠ ψ in 𝓝 χ,
      ∀ x ∈ Set.Icc σ 1, ∀ y : ℝ, |y-v| ≤ h →
        0 < ‖phaseMask D ψ (x + y * Complex.I)‖ := by
  let F (p : ((ι → Circle) × ℝ) × ℝ) :=
    ‖phaseMask D p.1.1 ((p.2 : ℂ) + p.1.2 * Complex.I)‖
  have hc : Continuous F :=
    ((phaseMask_continuous D).comp
      ((continuous_fst.comp continuous_fst).prodMk (by fun_prop))).norm
  obtain ⟨U,V,hU,_,hm,hV,hUV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (χ,v))) (isCompact_Icc (a := σ) (b := 1))
    (isOpen_lt continuous_const hc (f := fun _ => 0)) (by
      rintro ⟨⟨ψ,y⟩,w⟩ ⟨he,hw⟩
      change (ψ,y) = (χ,v) at he
      cases he
      exact norm_pos_iff.mpr (hn w hw))
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp
    (hU.mem_nhds (hm (Set.mem_singleton (χ,v))))
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨r/2,half_pos hr,?_⟩
  filter_upwards [hA] with ψ hψ w hw y hy
  exact hUV (a := ((ψ,y),w)) ⟨hAB ⟨hψ,hrB (Metric.mem_ball.mpr
    (by rw [Real.dist_eq]; exact hy.trans_lt (half_lt_self hr)))⟩,hV hw⟩

/-- A fixed offset and width work along an infinite subsequence. -/
theorem primeMask_windows {σ a : ℝ} (ha : 0 < a) (t : ℕ → ℝ) :
    ∃ v h : ℝ, |v| ≤ a ∧ 0 < h ∧ ∃ᶠ n : ℕ in atTop,
      ∀ z ∈ zeroWindow σ h (t n + v), z.re ≤ 1 → primeMask D z ≠ 0 := by
  obtain ⟨χ,φ,hφ,hχ⟩ := CompactSpace.tendsto_subseq (fun n => dilationPhase D (t n))
  obtain ⟨v,hv,hn⟩ := phaseMask_line D
    (phaseMask_nontrivial D (t := t ∘ φ) hχ) ha σ
  obtain ⟨h,hh,he⟩ := phaseMask_tube D hn
  refine ⟨v,h,abs_le.mpr (Set.Ioo_subset_Icc_self hv),hh,?_⟩
  intro hf
  obtain ⟨n,hn,hf'⟩ := ((hχ.eventually he).and (hφ.tendsto_atTop.eventually hf)).exists
  apply hf'
  intro z hz hz'
  have heq : z = ((z.re:ℂ) + (z.im - t (φ n) : ℝ) * Complex.I)
      + t (φ n) * Complex.I := by
    apply Complex.ext <;> simp
  have hh' := hn z.re ⟨hz.1.le,hz'⟩ (z.im - t (φ n))
    (by rw [sub_sub]; exact hz.2)
  rw [← phaseMask_one,heq,phaseMask_translate,one_mul]
  exact norm_pos_iff.mp hh'

/-- A single surviving zero is enough for the explicit formula. -/
theorem visible_zero (hn : ¬_root_.LindelofHypothesis) :
    ∃ z : ℂ, 1/2 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0 ∧ primeMask D z ≠ 0 := by
  obtain ⟨u,a,ε,hu,hu',ha,hε,t,ht,hbad⟩ := large_segment_sequence hn
  let σ := (u+1/2)/2
  have hσ : 1/2 < σ := by unfold σ; linarith
  have hs : σ < u := by unfold σ; linarith
  obtain ⟨v,h,hv,hh,hvis⟩ := primeMask_windows D (σ := σ) ha t
  have he := (tendsto_atTop_add_const_right atTop v ht).eventually
    (horizontal_of_zero_free hσ hs hu'.le hh hε)
  obtain ⟨n,hm,hfree⟩ := (hvis.and_eventually he).exists
  have hz := mt hfree (hbad n (t n + v) (by simpa))
  push Not at hz
  obtain ⟨z,hw,hz⟩ := hz
  have hr : z.re < 1 := lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hz)
  exact ⟨z,hσ.trans hw.1,hr,hz,hm z hw hr.le⟩

end

end
end MathPapers.LindelofHypothesis
