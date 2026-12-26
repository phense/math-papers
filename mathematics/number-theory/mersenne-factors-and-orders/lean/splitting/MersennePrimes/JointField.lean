import MersennePrimes.JointZero
import MersennePrimes.JointTheta
import MersennePrimes.RadicalAbelian
import MersennePrimes.RadicalGalois

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
namespace MersennePrimes
open scoped Classical NumberField
open NumberField IsDedekindDomain ArtinPrimitiveRoots.Splitting ArtinPrimitiveRoots.Ext.SplittingInputs

open ArtinPrimitiveRoots.HeckeBoundary

set_option maxHeartbeats 800000 in
theorem radicalPair_zero {m t j n : ℕ} {K : Type*} [Field K] [NumberField K]
    (h : radicalChoice m t j) (hn : 2 < n) (hd : m ∣ n) (hk : radicalPair n (t*j) K) :
    HasNoZeroInHalfPlane (dedekindZetaSharp K) δ₀ := by
  let N := 12*n
  have hp : 0 < N := by unfold N; positivity
  let _ : NeZero N := ⟨hp.ne'⟩
  let _ : IsTotallyComplex K := radicalPair_complex hn hk
  let L := CyclotomicField N K
  let E := CyclotomicField N ℚ
  let _ : IsCyclotomicExtension {N} K L := CyclotomicField.isCyclotomicExtension N K
  let _ : IsCyclotomicExtension {N} ℚ E := CyclotomicField.isCyclotomicExtension N ℚ
  let _ : IsAbelianGalois K L := IsCyclotomicExtension.isAbelianGalois {N} K L
  have hv : n ∣ N := dvd_mul_left _ _
  have hl := radicalPair_enlarge (L := L) hp hv hk
  obtain ⟨i⟩ := radicalPair_map hl
  let _ : Algebra E L := i.toAlgebra
  let _ : IsAbelianGalois E L := (radicalPair_abelian (E := E) h hp (hd.trans hv) hl).1
  exact jointDescent N (dvd_mul_right 12 n) K L

theorem radicalPair_theta (f : ℝ → ℝ) (hf : IsSmoothPositiveTestFunction f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m t j n : ℕ) (K : Type*) [Field K] [NumberField K],
      radicalChoice m t j → 2 < n → m ∣ n → radicalPair n (t*j) K →
      ∀ x : ℝ, 2 ≤ x →
      |primeIdealTheta K f x - x * (mellinTransform f 1).re| ≤
        C * Real.rpow x (1-δ₀) * (Real.log (absoluteDiscriminant K) + (n.totient:ℝ)*t) := by
  obtain ⟨C,hC,ht⟩ := jointTheta δ₀ (by norm_num [δ₀]) (by norm_num [δ₀]) f hf
  refine ⟨C,hC,?_⟩
  intro m t j n K _ _ h hn hd hk x hx
  have he := ht K (fun s hs _ ↦ radicalPair_zero h hn hd hk s hs) x hx
  rwa [radicalPair_rank h (by omega) hd hk,Nat.cast_mul] at he

end MersennePrimes
