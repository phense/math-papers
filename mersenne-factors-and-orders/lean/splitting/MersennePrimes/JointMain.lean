import MersennePrimes.JointField
import MersennePrimes.JointEstimate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
namespace MersennePrimes
open scoped Classical NumberField
open NumberField IsDedekindDomain ArtinPrimitiveRoots.Splitting ArtinPrimitiveRoots.Ext.SplittingInputs

theorem jointEnvelope_full (f : ℝ → ℝ) (hf : IsSmoothPositiveTestFunction f)
    {F : ℝ} (hb : jointBump f F) :
    ∃ C : ℝ, 0 < C ∧ JointEnvelope f (mellinTransform f 1).re C := by
  obtain ⟨C,hC,hi⟩ := radicalPair_theta.{0} f hf
  have hF := hb.1
  exact ⟨12*F+4*C,by positivity,jointEnvelope_of_ideal hb hC hi⟩

theorem jointDensity_full : JointDensity := by
  obtain ⟨f,hs,hc,hu,hl,hn⟩ := smooth_bump_exists
  obtain ⟨F,hF⟩ := jointBump_of_continuous hs.continuous hu hn
  obtain ⟨C,hC,h⟩ := jointEnvelope_full f
    ⟨hs,hc,hu.trans Set.Ioo_subset_Ioi_self⟩ hF
  exact ⟨f,F,(mellinTransform f 1).re,C,hF,hl,hC,h⟩

end MersennePrimes
