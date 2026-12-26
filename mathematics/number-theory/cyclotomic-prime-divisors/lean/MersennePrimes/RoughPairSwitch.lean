module

public import MersennePrimes.RoughPairScale
public import MersennePrimes.SevenClean
import Mathlib.Tactic

/-! Cover the primes with a specified divisor of the half predecessor by a sifted set. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem roughPair_mem {k d z : ℕ} {Y : ℝ} (hk : 0 < k) (hY : (k:ℝ) ≤ Y)
    (hf : freeThrough z k) (hq : (2*d*k+1).Prime) (hz : z < 2*d*k+1) :
    k ∈ roughPairForms d z Y := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,Nat.le_floor hY⟩,?_⟩
  rw [Nat.twoStepSiftingProd_def,Nat.coprime_prod_right_iff]
  intro p hp
  obtain ⟨h,hp,_⟩ := mem_filter.mp hp
  have hh := (mem_Icc.mp h).2
  rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,hp.dvd_mul]
  rintro (hd|hd)
  · exact (hf p hp hd).not_ge (by exact_mod_cast hh)
  · exact (hh.trans_lt hz).ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)

theorem seven_clean_free {η X : ℝ} (hx : 8 ≤ X) {q : ℕ} (h : q ∈ sevenClean η X) :
    freeThrough (X^η) (q/2) := by
  have hh := (mem_filter.mp h).1
  have h3 := (seven_half hx hh).2.2.1
  exact fun l hp hd ↦ seven_rough_factor hx hh (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)

@[expose] def sevenMultiples (η X : ℝ) (d : ℕ) :=
  (sevenClean η X).filter fun q ↦ d ∣ q/2

theorem seven_multiples_cover {η X : ℝ} (hx : 8 ≤ X) (hu : η ≤ 1) {z : ℕ}
    (hz : (z:ℝ) ≤ X^η) {d : ℕ} (hd : 0 < d) :
    sevenMultiples η X d ⊆ (roughPairForms d z (X/d)).image (fun k ↦ 2*d*k+1) := by
  intro q hq
  obtain ⟨h,hh⟩ := mem_filter.mp hq
  have h' := (mem_filter.mp h).1
  obtain ⟨_,hr,h3,he,hp,_⟩ := seven_half hx h'
  have hl := ((mem_sevenWindow (by linarith : 0 ≤ X)).mp h').2.1
  obtain ⟨k,hk⟩ := hh
  have he' : 2*d*k+1 = q := by rw [mul_assoc,← hk,← he]
  refine mem_image.mpr ⟨k,roughPair_mem ?_ ?_ ?_ (he'.symm ▸ hp) ?_,he'⟩
  · exact Nat.pos_of_dvd_of_pos (show k ∣ q/2 from ⟨d,by rw [hk,mul_comm]⟩) (by omega)
  · rw [le_div_iff₀ (by positivity),mul_comm]
    rw [hk,Nat.cast_mul] at hr
    exact hr.le
  · exact freeThrough_mono hz (freeThrough_of_dvd (seven_clean_free hx h)
      ⟨d,by rw [hk,mul_comm]⟩)
  · rw [he']
    have hv := Real.rpow_le_self_of_one_le (by linarith : 1 ≤ X) hu
    exact_mod_cast (hz.trans hv).trans_lt hl

theorem seven_multiples_upper {η a : ℝ} (ha : 0 < a) (ha' : a ≤ η) (hu : η ≤ 1) :
    ∀ᶠ X : ℝ in atTop, ∀ d : ℕ, 0 < d → freeThrough (X^η) d → X^a ≤ X/d →
      ((sevenMultiples η X d).card:ℝ) ≤ (257/a^2)*(X/(log X)^2)*(1/(d:ℝ)) := by
  filter_upwards [roughPair_uniform ha,eventually_ge_atTop (8:ℝ)] with X he hx d hd hf hy
  obtain ⟨z,hz,hz',h⟩ := he
  have hle := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) ha'
  refine (Nat.cast_le.mpr ((card_le_card (seven_multiples_cover hx hu
    (hz'.trans hle) hd)).trans card_image_le)).trans ?_
  exact (h d (freeThrough_mono hle hf) _ hy).trans_eq (by ring)

end MersennePrimes
