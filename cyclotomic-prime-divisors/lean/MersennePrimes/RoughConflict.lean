module

public import MersennePrimes.RoughPairOrder
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! Remove common prime factors of a rough index and the Mersenne value at that index. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

@[expose] def sharedFactorSet (η X : ℝ) :=
  ((Icc 1 ⌊X⌋₊).filter (fun p : ℕ ↦ X^η < factorOrder p)).biUnion fun p ↦
    (Icc 1 ⌊X⌋₊).filter fun n ↦ p*factorOrder p ∣ n

theorem sharedFactor_cover {η X : ℝ} (hx : 0 ≤ X) {n : ℕ} (hn : n ∈ roughParts η X)
    (h : ¬ n.Coprime (mersenne n)) : n ∈ sharedFactorSet η X := by
  obtain ⟨p,hp,hpn,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  obtain ⟨hn0,hu,_,hf⟩ := (mem_roughParts hx).mp hn
  have hd := factorOrder_gt hn0 hp.one_lt hpm
  have hd' := factorOrder_dvd.mpr hpm
  have hh := hf _ (Nat.minFac_prime hd.ne') ((Nat.minFac_dvd _).trans hd')
  have hP : X^η < factorOrder p := hh.trans_le (Nat.cast_le.mpr (Nat.minFac_le (by omega)))
  have he := factorOrder_dvd_predecessor hp ((mersenne_odd.mpr hn0.ne').of_dvd_nat hpm)
  have hc : p.Coprime (factorOrder p) :=
    Nat.coprime_of_lt_prime (by omega) ((Nat.le_of_dvd (by have := hp.one_lt; omega) he).trans_lt
      (Nat.sub_lt hp.pos Nat.one_pos)) hp
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le,
    (Nat.le_of_dvd hn0 hpn).trans (Nat.le_floor hu)⟩,hP⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hn0,Nat.le_floor hu⟩,hc.mul_dvd_of_dvd_of_dvd hpn hd'⟩⟩

theorem sharedFactor_bound {X : ℝ} (hx : 1 ≤ X) (η : ℝ) :
    ((sharedFactorSet η X).card:ℝ) ≤ (X/X^η)*(log X+1) := by
  have hx0 := zero_lt_one.trans_le hx
  have hn : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hx)
  have hh := (Nat.sum_Icc_inv_le_log_add_one hn).trans
    (add_le_add_left (log_le_log (Nat.cast_pos.mpr hn) (Nat.floor_le hx0.le)) _)
  let A := (Icc 1 ⌊X⌋₊).filter (fun p : ℕ ↦ X^η < factorOrder p)
  unfold sharedFactorSet
  refine (Nat.cast_le (α := ℝ) |>.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  have hs : (∑ p ∈ A, (p:ℝ)⁻¹) ≤ log X+1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)).trans hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ X/X^η))
  rw [mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hp).1
  have hd0 : 0 < (factorOrder p:ℝ) := (Real.rpow_pos_of_pos hx0 η).trans hd
  rw [show Icc 1 ⌊X⌋₊ = Ioc 0 ⌊X⌋₊ from Finset.Icc_succ_left_eq_Ioc _ _,Nat.Ioc_filter_dvd_card_eq_div]
  refine le_trans (b := X/((p:ℝ)*factorOrder p)) ?_
    ((div_le_div_of_nonneg_left hx0.le (by positivity) (mul_le_mul_of_nonneg_left hd.le hp0.le)).trans_eq
      (by ring : X/((p:ℝ)*X^η) = X/X^η*(p:ℝ)⁻¹))
  rw [le_div_iff₀ (by positivity)]
  have he := Nat.div_mul_le_self ⌊X⌋₊ (p*factorOrder p)
  exact (show ((⌊X⌋₊/(p*factorOrder p):ℕ):ℝ)*((p:ℝ)*factorOrder p) ≤ ⌊X⌋₊ by
    exact_mod_cast he).trans (Nat.floor_le hx0.le)

theorem sharedFactor_small {η c : ℝ} (hη : 0 < η) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, ((sharedFactorSet η X).card:ℝ) ≤ c*(X/(log X)^2) := by
  have hh := (isLittleO_log_rpow_rpow_atTop 3 hη).bound (half_pos hc)
  filter_upwards [hh,eventually_gt_atTop 1,tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with X he hx hl
  have hx0 := zero_lt_one.trans hx
  have hp := log_pos hx
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at he
  refine (sharedFactor_bound hx.le η).trans ?_
  rw [div_mul_eq_mul_div,← mul_div_assoc c,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh' : (log X+1)*(log X)^2 ≤ c*X^η := by
    linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (log X))]
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left hh' hx0.le).trans_eq (by ring))

end MersennePrimes
