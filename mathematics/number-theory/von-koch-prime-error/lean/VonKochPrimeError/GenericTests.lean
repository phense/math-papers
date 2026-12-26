module

public import VonKochPrimeError.ScaledTests
import Mathlib.Analysis.Real.Cardinality

/-!
# A single rescaling of a prescribed average

Only countably many rescalings can hit a prescribed countable set
of poles. Two rescalings, one fixed and one chosen outside a
countable set, even separate every complex number.
-/

@[expose] public section
open Real Set Filter Finset
open scoped Topology Classical
open MathPapers.LindelofHypothesis

namespace MathPapers.VonKochPrimeError.Masks
noncomputable section

open RiemannZeta

variable {ι : Type*} [Fintype ι] (D : DilationMix ι)

def blind : Set ℂ := {z | primeMask D z = 0}

theorem blind_countable : (blind D).Countable := by
  have ha : AnalyticOnNhd ℂ (primeMask D) Set.univ := by
    rw [← funext (phaseMask_one D)]
    exact phaseMask_analytic D 1
  have he : (blind D)ᶜ ∈ codiscrete ℂ := by
    rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h|h
    · exact (one_ne_zero ((primeMask_one D).symm.trans (h (mem_univ 1)))).elim
    exact h
  obtain ⟨hc,hd⟩ := compl_mem_codiscrete_iff.mp he
  exact hc.isLindelof.countable_of_isDiscrete hd

theorem mask_scale (z : ℂ) (a : ℝ) :
    primeMask (scale D a) z = primeMask D (1+(z-1)*a) := by
  rw [primeMask,primeMask]
  refine sum_congr rfl fun i _ => ?_
  simp only [scale,Complex.ofReal_mul]
  congr 2
  ring

def lost (Z : Set ℂ) : Set ℝ := {a | ∃ z ∈ Z, primeMask (scale D a) z = 0}

theorem lost_countable {Z : Set ℂ} (hz : Z.Countable) : (lost D Z).Countable := by
  let f (z : ℂ) (a : ℝ) := 1+(z-1)*a
  have hh : (⋃ z ∈ Z \ {1}, (f z) ⁻¹' blind D).Countable := by
    refine (hz.mono Set.sdiff_subset).biUnion fun z h =>
      (blind_countable D).preimage ?_
    intro a b he
    have hn : z-1 ≠ 0 := sub_ne_zero.mpr h.2
    exact Complex.ofReal_injective (mul_left_cancel₀ hn (add_left_cancel he))
  refine hh.mono ?_
  rintro a ⟨z,hz',hm⟩
  have hn : z ≠ 1 := by
    rintro rfl
    exact one_ne_zero ((primeMask_one _).symm.trans hm)
  rw [mask_scale] at hm
  exact Set.mem_biUnion ⟨hz',hn⟩ hm

theorem generic_pair :
    {a : ℝ | ∃ z : ℂ, primeMask D z = 0 ∧ primeMask (scale D a) z = 0}.Countable :=
  lost_countable D (blind_countable D)

def stripZeros : Set ℂ := {z | 0 ≤ z.re ∧ z.re < 1 ∧ riemannZeta z = 0}

lemma strip_countable : stripZeros.Countable := by
  refine (Set.countable_iUnion (fun n : ℕ =>
    (zetaZerosInBox 0 (n:ℝ)).finite_toSet.countable)).mono ?_
  rintro z ⟨hl,hr,hz⟩
  exact Set.mem_iUnion.mpr ⟨⌈|z.im|⌉₊,mem_zetaZerosInBox.mpr ⟨hz,hl,hr.le,Nat.le_ceil _⟩⟩

theorem generic_scales : (lost D stripZeros).Countable :=
  lost_countable D strip_countable

lemma scale_in_interval {u v : ℝ} (h : u < v) : ∃ a ∈ Set.Ioo u v, a ∉ lost D stripZeros := by
  by_contra! hn
  exact h.not_ge (Cardinal.Real.Ioo_countable_iff.mp ((generic_scales D).mono fun _ ha => hn _ ha))

theorem generic_iff_quasi {a : ℝ} (ha : a ∉ lost D stripZeros) {q J : ℕ} (hq : 1 < q)
    (hJ : 0 < J) {β : ℝ} (hl : 1/2 ≤ β) (hr : β < 1) :
    PassesRate (scale D a) q J β ↔ QuasiRiemannHypothesis β := by
  refine ⟨fun h z _ hu hz => le_of_not_gt fun he => ?_,fun h =>
    (eventual_of_quasi _ hq hJ hl hr h).frequently⟩
  exact ha ⟨z,⟨by linarith,hu,hz⟩,mask_eq_zero_of_rate hq hJ hl h he hu hz⟩

theorem generic_iff_count {a : ℝ} (ha : a ∉ lost D stripZeros) {q J : ℕ} (hq : 1 < q)
    (hJ : 0 < J) {β : ℝ} (hl : 1/2 ≤ β) (hr : β < 1) :
    PassesRate (scale D a) q J β ↔ CountBound β := by
  rw [generic_iff_quasi D ha hq hJ hl hr,← rate_iff_quasi hq hJ hl hr (pair_visible_above 0 β)]
  exact rate_iff_count hq hJ hl hr (pair_visible_above 0 β)

end
end MathPapers.VonKochPrimeError.Masks
