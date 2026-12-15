module

public import SignedAbelRemainder.Support

/-! # Uniqueness of continuous orbit coefficients across a fixed power gap -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

/-- Arbitrary finite inverse-log expansions with continuous phase coefficients.
For positive r the rising factorials in this recursion can be absorbed in the coefficients. -/
def logPolynomial (a : ℝ) : ℝ → List C(K,ℝ) → ℝ → ℝ
  | _, [], _ => 0
  | r, g :: gs, u => scale a r u * g (orbit u) + r * logPolynomial a (r+1) gs u

lemma logPolynomial_bound (a r : ℝ) (gs : List C(K,ℝ)) :
    logPolynomial a r gs =O[atTop] scale a r := by
  induction gs generalizing r with
  | nil => exact isBigO_zero _ _
  | cons g gs ih =>
    have h : (fun u ↦ scale a r u * g (orbit u)) =O[atTop] scale a r := by
      apply IsBigO.of_bound ‖g‖
      filter_upwards with u
      rw [norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm _) (norm_nonneg _)
    exact h.add (((ih (r+1)).trans (scale_step _ _).isBigO).const_mul_left r)

lemma coefficient_unique {a r : ℝ} {f g : K → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : (fun u ↦ scale a r u * f (orbit u) - scale a r u * g (orbit u))
      =O[atTop] scale a (r+1)) : f = g := by
  have ht : Tendsto ((f-g) ∘ orbit) atTop (𝓝 0) := by
    refine ((normalized_error h).trans_tendsto tendsto_inv_atTop_zero).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    rw [← mul_sub,mul_div_cancel_left₀ _ (scale_pos _ _ hu).ne']
    rfl
  have hc := hf.sub hg
  have hcl := cluster_iff hc (X := (f-g) ∘ orbit)
    (fun _ _ ↦ (hc.comp orbit_cont).continuousOn)
    (by simp)
  funext z
  have hm := (hcl ((f-g) z)).mpr (mem_range_self _)
  obtain ⟨ψ,hψ,hp⟩ := hm.exists_seq_tendsto
  exact sub_eq_zero.mp (tendsto_nhds_unique hψ (ht.comp hp))

/-- The endpoint recurrence, including its constant lower endpoint. -/
def EndpointExpansion (a : ℝ) (F : ℝ → ℕ → ℝ → ℝ) (H : ℕ → K → ℝ) : Prop :=
  (∀ k, Continuous (H k)) ∧
  (∀ r k, (fun u ↦ F r k u - scale a r u * H k (orbit u)) =O[atTop] scale a (r+1)) ∧
  ∀ r k u, b ≤ u → F r k u =
    scale a r u * H k (orbit u) - scale a r b * H k (orbit b) + r * F (r+1) (k+1) u

variable {a d : ℝ} {F G : ℝ → ℕ → ℝ → ℝ} {H J' : ℕ → K → ℝ}

lemma EndpointExpansion.add (hf : EndpointExpansion a F H) (hg : EndpointExpansion a G J') :
    EndpointExpansion a (fun r k u ↦ F r k u + G r k u) (fun k z ↦ H k z + J' k z) := by
  refine ⟨fun k ↦ (hf.1 k).add (hg.1 k),fun r k ↦ ?_,fun r k u hu ↦ ?_⟩
  · refine ((hf.2.1 r k).add (hg.2.1 r k)).congr' ?_ .rfl
    filter_upwards with u
    ring
  · dsimp only
    rw [hf.2.2 r k u hu,hg.2.2 r k u hu]
    ring

/-- A nonterminating hierarchy cannot be fitted by any finite phase polynomial at a
strictly smaller exponential scale. The statement includes the empty polynomial. -/
theorem EndpointExpansion.obstruction (hf : EndpointExpansion a F H)
    (hne : ∀ k, ∃ z, H k z ≠ 0) (hd : 0 < d) (hda : d < a) (s : ℝ)
    {r : ℝ} (hr : 0 < r) (k : ℕ) (gs : List C(K,ℝ)) :
    ¬ (fun u ↦ F r k u - logPolynomial a r gs u) =O[atTop] scale d s := by
  induction gs generalizing r k with
  | nil =>
    intro h
    obtain ⟨z,hz⟩ := hne k
    apply hz
    suffices H k = (fun _ ↦ 0) from congrFun this z
    apply coefficient_unique (a := a) (r := r) (hf.1 k) continuous_const
    refine ((h.trans (scale_gap hda s (r+1)).isBigO).sub (hf.2.1 r k)).congr' ?_ .rfl
    filter_upwards with u
    rw [logPolynomial]
    ring
  | cons g gs ih =>
    intro h
    have hc : H k = g := by
      apply coefficient_unique (a := a) (r := r) (hf.1 k) g.continuous
      have h' := (h.trans (scale_gap hda s (r+1)).isBigO).sub (hf.2.1 r k)
      refine (h'.add ((logPolynomial_bound a (r+1) gs).const_mul_left r)).congr' ?_ .rfl
      filter_upwards with u
      rw [logPolynomial]
      ring
    apply ih (show 0 < r+1 by linarith) (k+1)
    refine ((h.add (const_scale hd s (scale a r b * H k (orbit b)))).const_mul_left
      r⁻¹).congr' ?_ .rfl
    filter_upwards [eventually_ge_atTop b] with u hu
    rw [hf.2.2 r k u hu,logPolynomial,hc]
    field_simp
    ring

end
end MathPapers.SignedAbel
