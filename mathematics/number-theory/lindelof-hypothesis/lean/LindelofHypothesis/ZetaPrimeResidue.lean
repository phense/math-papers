module

public import LindelofHypothesis.VisibleZero
public import Mathlib.Analysis.Calculus.LogDeriv
public import PaperLib.NumberTheory.LSeries.ZetaMellinIdentities
public import Mathlib.Analysis.Analytic.Order

/-! # Residues of the negative logarithmic derivative -/

@[expose] public section
open Real Set Filter Metric Finset
open scoped Topology ComplexConjugate
namespace MathPapers.LindelofHypothesis
noncomputable section

section
/-- At each zero the value is chosen so that subtracting the principal
part leaves a function analytic at the point, including its value there. -/
def regularLogSlope (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  limUnder (𝓝[≠] z) (fun w => logDeriv f w - (analyticOrderNatAt f z : ℂ) / (w-z))

variable {f : ℂ → ℂ} {z : ℂ}

theorem orderNat_zero_of_ne_zero (hn : f z ≠ 0) : analyticOrderNatAt f z = 0 := by
  simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hn)]

theorem regularLogSlope_eq (hf : AnalyticAt ℂ f z) (hn : f z ≠ 0) :
    regularLogSlope f z = logDeriv f z := by
  simp only [regularLogSlope,orderNat_zero_of_ne_zero hn,Nat.cast_zero,zero_div,sub_zero]
  have hc : ContinuousAt (logDeriv f) z := (hf.deriv.div hf hn).continuousAt
  exact (hc.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

theorem logSlope_factor (hf : AnalyticAt ℂ f z) (ho : analyticOrderAt f z ≠ ⊤) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧ ∀ᶠ w in 𝓝[≠] z,
      f w ≠ 0 ∧ logDeriv f w - (analyticOrderNatAt f z : ℂ)/(w-z) = G w := by
  obtain ⟨g,hg,hg₀,he⟩ := hf.analyticOrderAt_ne_top.mp ho
  let n := analyticOrderNatAt f z
  let p := fun w : ℂ => (w-z)^n
  have he' : f =ᶠ[𝓝 z] p * g := he
  refine ⟨logDeriv g,hg.deriv.div hg hg₀,?_⟩
  have hw : ∀ᶠ w in 𝓝 z, g w ≠ 0 := hg.continuousAt.eventually_ne hg₀
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (he'.and ((logDeriv_congr_nhds he').and
      (hw.and hg.eventually_analyticAt)))] with w hwz ht
  obtain ⟨heq,hd,hgw,ha⟩ := ht
  have hp : p w ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr hwz)
  have hc := (hasDerivAt_id' w).sub_const z
  have hdf : DifferentiableAt ℂ p w := hc.differentiableAt.pow n
  refine ⟨heq.symm ▸ mul_ne_zero hp hgw,?_⟩
  rw [hd,logDeriv_mul _ hp hgw hdf ha.differentiableAt]
  have hl : logDeriv p w = (n:ℂ)/(w-z) := by
    unfold p
    rw [logDeriv_fun_pow hc.differentiableAt,logDeriv_apply,hc.deriv]
    ring
  rw [hl,add_sub_cancel_left]

theorem regularLogSlope_analytic (hf : AnalyticAt ℂ f z) (ho : analyticOrderAt f z ≠ ⊤) :
    AnalyticAt ℂ (fun w => regularLogSlope f w - (analyticOrderNatAt f z : ℂ)/(w-z)) z := by
  obtain ⟨G,hG,hg⟩ := logSlope_factor hf ho
  have hv : regularLogSlope f z = G z :=
    ((hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (hg.mono fun _ h => h.2.symm)).limUnder_eq
  apply hG.congr
  rw [eventuallyEq_iff_exists_mem]
  obtain ⟨s,hs,hs'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hg
  refine ⟨s ∩ {w | AnalyticAt ℂ f w},inter_mem hs hf.eventually_analyticAt,?_⟩
  intro w hw
  by_cases hwz : w = z
  · subst w
    simp [hv]
  · have hm := hs' (show w ∈ s ∩ {z}ᶜ from ⟨hw.1,hwz⟩)
    dsimp only
    rw [regularLogSlope_eq hw.2 hm.1]
    exact hm.2.symm

end

section
open scoped Classical

theorem zetaOne_entire : AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
  differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ

theorem zetaOne_finite_order (z : ℂ) : analyticOrderAt riemannZeta₁ z ≠ ⊤ := by
  intro h
  have he := zetaOne_entire.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ z)
    (((analyticOrderAt_eq_top.mp h).filter_mono nhdsWithin_le_nhds).frequently)
  have := he (Set.mem_univ 1)
  simp at this

/-- At one the residue is one. At zeros it is minus the multiplicity. -/
def zetaPrimeResidue (z : ℂ) : ℂ :=
  (if z = 1 then 1 else 0) - (analyticOrderNatAt riemannZeta₁ z : ℂ)

/-- Negative logarithmic derivative with the finite part assigned at each pole. -/
def zetaPrimePrincipal (w : ℂ) : ℂ :=
  1/(w-1) - regularLogSlope riemannZeta₁ w

theorem zetaPrimePrincipal_analytic (z : ℂ) :
    AnalyticAt ℂ (fun w => zetaPrimePrincipal w - zetaPrimeResidue z/(w-z)) z := by
  have h := regularLogSlope_analytic (zetaOne_entire z (Set.mem_univ _))
    (zetaOne_finite_order z)
  by_cases hz : z = 1
  · subst z
    apply h.neg.congr
    filter_upwards with w
    simp only [zetaPrimePrincipal,zetaPrimeResidue,ite_true,Pi.neg_apply]
    ring
  · have hc : AnalyticAt ℂ (fun w => 1/(w-1)) z :=
      analyticAt_const.fun_div (analyticAt_id.fun_sub analyticAt_const) (sub_ne_zero.mpr hz)
    apply (hc.fun_sub h).congr
    filter_upwards with w
    simp only [zetaPrimePrincipal,zetaPrimeResidue,ite_eq_right hz]
    ring

theorem zetaOne_nonzero_right {z : ℂ} (hz : 1 ≤ z.re) : riemannZeta₁ z ≠ 0 := by
  by_cases he : z = 1
  · simp [he]
  have h := riemannZeta_ne_zero_of_one_le_re hz
  rw [riemannZeta_eq_inv_sub_mul he] at h
  exact right_ne_zero_of_mul h

theorem zetaPrimeResidue_right {z : ℂ} (hz : 1 ≤ z.re) :
    zetaPrimeResidue z = if z = 1 then 1 else 0 := by
  simp [zetaPrimeResidue,orderNat_zero_of_ne_zero (zetaOne_nonzero_right hz)]

theorem zetaPrimeResidue_real {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    zetaPrimeResidue (x : ℂ) = 0 := by
  have he : (x:ℂ) ≠ 1 := by exact_mod_cast hx'.ne
  simp [zetaPrimeResidue,he,
    orderNat_zero_of_ne_zero (PaperLib.LSeries.riemannZeta₁_ofReal_ne_zero hx)]

theorem zetaPrimeResidue_nonzero {z : ℂ} (hz : z.re < 1) (h : riemannZeta z = 0) :
    zetaPrimeResidue z ≠ 0 := by
  have he : z ≠ 1 := fun e => by simp [e] at hz
  rw [riemannZeta_eq_inv_sub_mul he] at h
  have h₀ := (mul_eq_zero.mp h).resolve_left (inv_ne_zero (sub_ne_zero.mpr he))
  have ho := (zetaOne_entire z (Set.mem_univ _)).analyticOrderAt_ne_zero.mpr h₀
  have hn : analyticOrderNatAt riemannZeta₁ z ≠ 0 := by
    intro hn
    rw [← Nat.cast_analyticOrderNatAt (zetaOne_finite_order z),hn,Nat.cast_zero] at ho
    exact ho rfl
  simp [zetaPrimeResidue,he,hn]

theorem zetaPrimePrincipal_eq {z : ℂ} (hz : 1 < z.re) :
    zetaPrimePrincipal z = -deriv riemannZeta z / riemannZeta z := by
  have he : z ≠ 1 := fun e => by simp [e] at hz
  let d := fun w : ℂ => w-1
  have heq : riemannZeta =ᶠ[𝓝 z] riemannZeta₁ / d := by
    filter_upwards [eventually_ne_nhds he] with w hw
    rw [riemannZeta_eq_inv_sub_mul hw,Pi.div_apply,div_eq_inv_mul]
  have hd : HasDerivAt d 1 z := (hasDerivAt_id' z).sub_const 1
  have hu := zetaOne_nonzero_right hz.le
  have hm := (logDeriv_congr_nhds heq).eq_of_nhds
  rw [logDeriv_div _ hu (show d z ≠ 0 from sub_ne_zero.mpr he)
    (differentiable_riemannZeta₁ z) hd.differentiableAt,logDeriv_apply d,hd.deriv] at hm
  rw [neg_div,← logDeriv_apply,hm,zetaPrimePrincipal,regularLogSlope_eq
    (zetaOne_entire z (Set.mem_univ _)) hu,neg_sub]

end

end
end MathPapers.LindelofHypothesis
