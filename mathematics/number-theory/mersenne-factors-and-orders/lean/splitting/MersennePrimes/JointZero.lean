import ArtinPrimitiveRoots.Splitting.ZeroFree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
namespace MersennePrimes
open scoped Classical NumberField
open NumberField IsDedekindDomain ArtinPrimitiveRoots.Splitting ArtinPrimitiveRoots.Ext.SplittingInputs

/-!
Use the ray class factorization at an arbitrary abelian extension of
a cyclotomic field of conductor divisible by twelve.
-/
open scoped Topology
open Filter ClassFieldTheory ArtinPrimitiveRoots.Hecke ArtinPrimitiveRoots.HeckeBoundary

set_option maxHeartbeats 1300000 in
theorem jointAbelianZero (n : ℕ) [NeZero n] (hn : 12 ∣ n)
    (L : Type*) [Field L] [NumberField L] [Algebra (CyclotomicField n ℚ) L]
    [IsAbelianGalois (CyclotomicField n ℚ) L] :
    HasNoZeroInHalfPlane (dedekindZetaSharp L) δ₀ := by
  let B := CyclotomicField n ℚ
  obtain ⟨m,Art,_,_,ha,hne,he⟩ := upstairs_rhp_euler_identity B L
  let T := (L ≃ₐ[B] L) →* ℂˣ
  let E := s7UpstairsCorrection B L m
  let H := {s : ℂ | 1-δ₀ < s.re}
  have hh (s : ℂ) (hs : s ∈ H) : 0 < s.re :=
    lt_trans (by norm_num [δ₀] : 0 < 1-δ₀) hs
  have heA (s : ℂ) (hs : s ∈ H) : AnalyticAt ℂ E s :=
    ha.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (hh s hs))
  choose U G _hopen hsub hmer hval hord using
    fun χ : T ↦ thm_hecke_zero_free n hn m (χ.comp Art)
  let W : ℂ → ℂ := fun z ↦ ∏ χ : T, G χ z
  have hw : MeromorphicOn W H := by
    apply MeromorphicOn.fun_prod
    exact fun χ _ ↦ (hmer χ).mono_set (hsub χ)
  let Z : ℂ → ℂ := E * W
  let D : ℂ → ℂ := fun z ↦ Z z - dedekindZetaSharp L z
  have hd : MeromorphicOn D H :=
    fun z hz ↦ ((heA z hz).meromorphicAt.mul (hw z hz)).sub (dedekindZetaSharp_meromorphic L z)
  have heq : meromorphicOrderAt D 2 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with s hs
    change E s * (∏ χ : T, G χ s) - dedekindZetaSharp L s = 0
    rw [dedekindZetaSharp_eq L hs,he s hs,sub_eq_zero]
    exact congrArg (E s * ·) (Finset.prod_congr rfl fun χ _ ↦ hval χ s hs)
  intro s hs
  have hc : IsPreconnected H := (convex_halfSpace_re_gt (1-δ₀)).isPreconnected
  have hD : meromorphicOrderAt D s = ⊤ :=
    hd.meromorphicOrderAt_eq_top_of_isPreconnected hc (by norm_num [H,δ₀]) hs heq
  have hloc : Z =ᶠ[𝓝[≠] s] dedekindZetaSharp L := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp hD] with z hz
    exact sub_eq_zero.mp hz
  have hprod : meromorphicOrderAt W s = ∑ χ : T, meromorphicOrderAt (G χ) s :=
    meromorphicOrderAt_fun_prod (fun χ _ ↦ hmer χ s (hsub χ hs))
  have hz : meromorphicOrderAt E s = 0 := by
    rw [(heA s hs).meromorphicOrderAt_eq,
      analyticOrderAt_eq_zero.mpr (Or.inr (hne s (hh s hs)))]
    simp
  rw [← meromorphicOrderAt_congr hloc]
  change meromorphicOrderAt (E * W) s ≤ 0
  rw [meromorphicOrderAt_mul (heA s hs).meromorphicAt (hw s hs),hprod,hz,zero_add]
  exact Finset.sum_nonpos (fun χ _ ↦ hord χ s hs)

theorem jointDescent (n : ℕ) [NeZero n] (hn : 12 ∣ n)
    (K L : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    [Algebra (CyclotomicField n ℚ) L] [IsAbelianGalois (CyclotomicField n ℚ) L] :
    HasNoZeroInHalfPlane (dedekindZetaSharp K) δ₀ := by
  obtain ⟨Q,hQ,hfactor⟩ := quotient_factor_of_euler_identity K L
  exact zero_free_of_holomorphic_factor K L δ₀ (jointAbelianZero n hn L) Q hQ hfactor

end MersennePrimes
