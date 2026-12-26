module

public import SignedAbelRemainder.Modes
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # One compact phase group for all the speeds, with analytic multiplicity -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

open VonKochPrimeError.Single
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped ComplexConjugate

abbrev PhaseIndex := ℕ × ZetaZeroIdx

scoped instance phaseCountable : Countable PhaseIndex := by
  let _ := countable_indices
  infer_instance

def freq (p : PhaseIndex) : ℝ := ordinate p.2 * speed p.1

def phases (u : ℝ) (p : PhaseIndex) : Circle := Circle.exp (freq p * u)

lemma phases_add (s t : ℝ) : phases (s+t) = phases s * phases t := by
  ext p
  simp [phases,mul_add,Circle.exp_add]

lemma phases_cont : Continuous phases :=
  continuous_pi fun _ ↦ Circle.exp.continuous.comp (continuous_const.mul continuous_id')

def phaseSubgroup : Subgroup (PhaseIndex → Circle) where
  carrier := range phases
  one_mem' := ⟨0, by ext p; simp [phases]⟩
  mul_mem' := by
    rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩
    exact ⟨s+t,phases_add ..⟩
  inv_mem' := by
    rintro _ ⟨s,rfl⟩
    exact ⟨-s,by ext p; simp [phases,Circle.exp_neg]⟩

def phaseGroup : Subgroup (PhaseIndex → Circle) := phaseSubgroup.topologicalClosure

abbrev K := ↥phaseGroup

instance phaseCompact : CompactSpace K :=
  isCompact_iff_compactSpace.mp (phaseSubgroup.isClosed_topologicalClosure.isCompact)

instance phaseConnected : ConnectedSpace K :=
  isConnected_iff_connectedSpace.mp (isConnected_range phases_cont).closure

def orbit (t : ℝ) : K := ⟨phases t,subset_closure (mem_range_self t)⟩

theorem orbit_cont : Continuous orbit := phases_cont.subtype_mk _

lemma orbit_add (s t : ℝ) : orbit (s+t) = orbit s * orbit t :=
  Subtype.ext (phases_add s t)

theorem orbit_dense : DenseRange orbit := by
  intro x
  rw [closure_subtype,← range_comp]
  exact x.property

instance phaseMeasurable : MeasurableSpace K := borel K

instance phaseBorel : BorelSpace K := ⟨rfl⟩

/-- Haar probability on the actual orbit closure. -/
def haarK : Measure K := Measure.haarMeasure ⊤

instance phaseHaar : Measure.IsHaarMeasure haarK := by unfold haarK; infer_instance

instance phaseProbability : IsProbabilityMeasure haarK where
  measure_univ := Measure.haarMeasure_self (K₀ := ⊤)

def coord (p : PhaseIndex) (z : K) : ℂ := z.val p

lemma coord_norm (p : PhaseIndex) (z : K) : ‖coord p z‖ = 1 := Circle.norm_coe _

lemma coord_cont (p : PhaseIndex) : Continuous (coord p) :=
  continuous_subtype_val.comp ((continuous_apply p).comp continuous_subtype_val)

lemma coord_orbit (p : PhaseIndex) (t : ℝ) :
    coord p (orbit t) = phase (freq p) t := rfl

end
end MathPapers.SignedAbel
