module

public import MersennePrimes.DyadLogLog
import Mathlib.Tactic

/-! A dyadic estimate with a threshold and a constant independent of the family parameter. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem dyad_family_global {ι : Type*} [Nonempty ι] (F : ι → ℝ → ℝ)
    (hf : ∀ i x, 1 < x → F i x ≤ x) {b K : ℝ} (hk : 0 < K)
    (h : ∀ᶠ x : ℝ in atTop, ∀ i, F i (2*x) ≤ F i x + K*(x/(log x)^b)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ i, F i x ≤ C*(x/(log x)^b) := by
  let G (x : ℝ) := ⨆ i, F i x
  have hg (x : ℝ) (hx : 1 < x) : G x ≤ x :=
    ciSup_le (fun i ↦ hf i x hx)
  have he (x : ℝ) (hx : 1 < x) (i : ι) : F i x ≤ G x :=
    le_ciSup (f := fun i ↦ F i x) ⟨x,by rintro _ ⟨j,rfl⟩; exact hf j x hx⟩ i
  have hv : ∀ᶠ x : ℝ in atTop, G (2*x) ≤ G x + K*(x/(log x)^b) := by
    filter_upwards [h,eventually_gt_atTop 1] with x hs hx
    exact ciSup_le (fun i ↦ (hs i).trans (add_le_add_left (he x hx i) _))
  obtain ⟨C,hC,hu⟩ := dyad_real_global hg hk hv
  refine ⟨C,hC,?_⟩
  filter_upwards [hu,eventually_gt_atTop 1] with x hs hx i
  exact (he x hx i).trans hs

theorem dyad_family_filtered {ι : Type*} [Nonempty ι] (P : ι → ℕ → Prop)
    [∀ i, DecidablePred (P i)] (w : ι → ℝ) (hw : ∀ i, 1 ≤ w i) {b K : ℝ} (hk : 0 < K)
    (h : ∀ᶠ x : ℝ in atTop, ∀ i,
      (((orderDyad x).filter (P i)).card:ℝ) ≤ K*(x/(log x)^b)*w i) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ i,
      primeFilteredCount (P i) x ≤ C*(x/(log x)^b)*w i := by
  let F (i : ι) (x : ℝ) := primeFilteredCount (P i) x / w i
  have hp (i : ι) := zero_lt_one.trans_le (hw i)
  have hf (i : ι) (x : ℝ) (hx : 1 < x) : F i x ≤ x :=
    (div_le_iff₀ (hp i)).mpr ((primeFilteredCount_bounds _ hx).2.trans
      (le_mul_of_one_le_right (zero_lt_one.trans hx).le (hw i)))
  have he : ∀ᶠ x : ℝ in atTop, ∀ i, F i (2*x) ≤ F i x + K*(x/(log x)^b) := by
    filter_upwards [h] with x hs i
    unfold F
    refine (div_le_div_of_nonneg_right (primeFilteredCount_step (P i) x) (hp i).le).trans ?_
    rw [add_div]
    exact add_le_add_right ((div_le_iff₀ (hp i)).mpr (hs i)) _
  obtain ⟨C,hC,hu⟩ := dyad_family_global F hf hk he
  refine ⟨C,hC,?_⟩
  filter_upwards [hu] with x hv i
  exact (div_le_iff₀ (hp i)).mp (hv i)

end MersennePrimes
