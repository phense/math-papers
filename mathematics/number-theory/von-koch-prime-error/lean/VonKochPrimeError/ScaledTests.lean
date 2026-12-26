module

public import VonKochPrimeError.PowerMoments
public import VonKochPrimeError.ErrorTests

/-!
# Prime tests for a prescribed finite average

Replace every shift by k times that shift for k = 1,...,m.
At least one multiplier survives at every complex point. The proof
does not require distinct shifts, rational weights or a common
successful base for the different tests.
-/

@[expose] public section
open Real Set Filter Finset
open scoped Topology Classical
open MathPapers.LindelofHypothesis

namespace MathPapers.VonKochPrimeError.Masks
noncomputable section

variable {ι : Type*} [Fintype ι] (D : DilationMix ι)

def scale (a : ℝ) : DilationMix ι := { D with shift := fun i => a*D.shift i }

def node (z : ℂ) (i : ι) : ℂ := Complex.exp (-(z-1)*D.shift i)

lemma mask_moment (z : ℂ) (k : ℕ) :
    primeMask (scale D k) z = moment univ (node D z) (fun i => (D.weight i:ℂ)) k := by
  unfold primeMask scale moment node
  refine sum_congr rfl fun i _ => ?_
  simp only [Complex.ofReal_mul,Complex.ofReal_natCast,← Complex.exp_nat_mul]
  congr 2
  ring

include D in
lemma indices : (univ : Finset ι).Nonempty := by
  by_contra! h
  have he := D.total
  rw [h,sum_empty] at he
  exact zero_ne_one he

lemma mask_lower (z : ℂ) {A : ℝ} (ha : 0 ≤ A) (hn : ∀ i, ‖(node D z i)⁻¹‖ ≤ A) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card ι ∧
      1 ≤ ((1+A)^(Fintype.card ι)-1)*‖primeMask (scale D k) z‖ := by
  obtain ⟨k,hk,hk',h⟩ := some_moment (u := node D z) (indices D) ha
    (fun _ _ => Complex.exp_ne_zero _) (fun i _ => hn i) (fun i => (D.weight i:ℂ))
  have hz : moment univ (node D z) (fun i => (D.weight i:ℂ)) 0 = 1 := by
    simpa [moment] using congrArg Complex.ofReal D.total
  rw [hz,norm_one,card_univ,← mask_moment] at h
  exact ⟨k,hk,by simpa using hk',h⟩

theorem uniform_lower (hs : ∀ i, 0 ≤ D.shift i) {z : ℂ} (hz : z.re ≤ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card ι ∧
      1 ≤ (2^(Fintype.card ι)-1)*‖primeMask (scale D k) z‖ := by
  rw [show (2:ℝ) = 1+1 by norm_num]
  refine mask_lower D z zero_le_one fun i => ?_
  rw [norm_inv,node,Complex.norm_exp,← Real.exp_neg,Real.exp_le_one_iff]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.neg_re,Complex.sub_re,Complex.one_re]
  exact neg_nonpos.mpr (mul_nonneg (by linarith) (hs i))

theorem survives (z : ℂ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card ι ∧ primeMask (scale D k) z ≠ 0 := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image univ (fun i => ‖(node D z i)⁻¹‖) (indices D)
  obtain ⟨k,h₁,h₂,h⟩ := mask_lower D z (norm_nonneg _) (fun i => hj i (mem_univ i))
  refine ⟨k,h₁,h₂,fun h₀ => ?_⟩
  rw [h₀,norm_zero,mul_zero] at h
  exact one_pos.not_ge h

variable {β : ℝ} {q J : ℕ}

theorem powers_iff_quasi (hq : 1 < q) (hJ : 0 < J) (hl : 1/2 ≤ β) (hr : β < 1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → PassesRate (scale D k) q J β) ↔
      QuasiRiemannHypothesis β := by
  refine ⟨fun h z _ hu hz => le_of_not_gt fun he => ?_,fun h _ _ _ =>
    (eventual_of_quasi _ hq hJ hl hr h).frequently⟩
  obtain ⟨k,hk,hk',hm⟩ := survives D z
  exact hm (mask_eq_zero_of_rate hq hJ hl (h k hk hk') he hu hz)

theorem powers_iff_count (hq : 1 < q) (hJ : 0 < J) (hl : 1/2 ≤ β) (hr : β < 1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → PassesRate (scale D k) q J β) ↔
      CountBound β := by
  rw [powers_iff_quasi D hq hJ hl hr,
    ← rate_iff_quasi hq hJ hl hr (pair_visible_above 0 β)]
  exact rate_iff_count hq hJ hl hr (pair_visible_above 0 β)

theorem powers_iff_rh (hq : 1 < q) (hJ : 0 < J) :
    (∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → PassesRate (scale D k) q J (1/2)) ↔
      RiemannHypothesis :=
  (powers_iff_quasi D hq hJ le_rfl (by norm_num)).trans quasiRiemannHypothesis_half_iff

end
end MathPapers.VonKochPrimeError.Masks
