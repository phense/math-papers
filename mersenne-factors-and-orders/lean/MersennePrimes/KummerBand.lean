module

public import MersennePrimes.KummerScale
import Mathlib.Tactic

/-! A logarithmic mass gain and an inverse-square tail on the same prime band. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

@[expose] def testBand (R a X : ℝ) :=
  Nat.primesLE ⌊testLimit (R-a) X⌋₊ \ Nat.primesLE ⌊testLimit a X⌋₊

theorem mem_testBand {R a X : ℝ} {l : ℕ} :
    l ∈ testBand R a X ↔ l.Prime ∧ testLimit a X < l ∧ (l:ℝ) ≤ testLimit (R-a) X := by
  constructor
  · intro h
    obtain ⟨hl,hu⟩ := mem_sdiff.mp h
    obtain ⟨hh,hp⟩ := Nat.mem_primesLE.mp hl
    exact ⟨hp,lt_of_not_ge (fun he ↦ hu (Nat.mem_primesLE.mpr ⟨Nat.le_floor he,hp⟩)),
      (Nat.le_floor_iff (testLimit_pos _ _).le).mp hh⟩
  · rintro ⟨hp,hl,hr⟩
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hr,hp⟩,fun h ↦
      hl.not_ge ((Nat.le_floor_iff (testLimit_pos _ _).le).mp (Nat.mem_primesLE.mp h).1)⟩

theorem testBand_card (R a X : ℝ) : ((testBand R a X).card:ℝ) ≤ testLimit (R-a) X := by
  have hh : testBand R a X ⊆ Icc 1 ⌊testLimit (R-a) X⌋₊ := by
    intro l hl
    obtain ⟨hp,_,h⟩ := mem_testBand.mp hl
    exact mem_Icc.mpr ⟨hp.one_le,Nat.le_floor h⟩
  have hu := card_le_card hh
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hu
  exact (Nat.le_floor_iff (testLimit_pos _ _).le).mp hu

theorem testBand_mass (hh : PrimeHarmonicEstimate) {R a : ℝ} (ha : 0 < a) (hu : a < R/2) :
    ∀ᶠ X : ℝ in atTop, (R-2*a)*log (log X)-2 ≤ ∑ l ∈ testBand R a X, 1/(l:ℝ) := by
  obtain ⟨M,hM⟩ := hh
  filter_upwards [(testLimit_atTop ha).eventually hM,
    (testLimit_atTop (by linarith : 0 < R-a)).eventually hM,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hl hr hx
  have hs : Nat.primesLE ⌊testLimit a X⌋₊ ⊆ Nat.primesLE ⌊testLimit (R-a) X⌋₊ := by
    intro l he
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp he
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.floor_mono (testLimit_mono (by linarith : a ≤ R-a) hx)),hp⟩
  rw [testBand,sum_sdiff_eq_sub hs]
  simp only [testLimit,log_exp,Real.log_rpow (zero_lt_one.trans_le hx)] at hl hr ⊢
  linarith [(abs_le.mp hl).2,(abs_le.mp hr).1]

theorem testBand_product (hh : PrimeHarmonicEstimate) {R a s : ℝ} (ha : 0 < a) (hu : a < R/2)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∀ᶠ X : ℝ in atTop, ∏ l ∈ testBand R a X, (1-(1-s)*(1/(l:ℝ))) ≤
      exp (2*(1-s))*(log X)^(-((1-s)*(R-2*a))) := by
  filter_upwards [testBand_mass hh ha hu,eventually_gt_atTop 1] with X he hx
  have hl := log_pos hx
  calc
    _ ≤ ∏ l ∈ testBand R a X, exp (-((1-s)*(1/(l:ℝ)))) := by
      refine prod_le_prod₀ ?_ fun l _ ↦ by linarith [Real.add_one_le_exp (-((1-s)*(1/(l:ℝ))))]
      intro l h
      have hp : (1:ℝ) < l := by exact_mod_cast (mem_testBand.mp h).1.one_lt
      rw [mul_one_div,sub_nonneg,div_le_iff₀ (by linarith)]
      linarith
    _ = exp (-((1-s)*∑ l ∈ testBand R a X, 1/(l:ℝ))) := by
      rw [mul_sum,← sum_neg_distrib,Real.exp_sum]
    _ ≤ _ := by
      rw [Real.rpow_def_of_pos hl,← exp_add,exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hs')]

end MersennePrimes
