module

public import MersennePrimes.JointFirstPower
import Mathlib.Tactic

/-! Each sufficiently high order power imposes a congruence to a modulus exceeding the square cutoff. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

theorem jointPowers_piece {x : ℝ} (hx : 1 ≤ x) {l : ℕ} (hp : l.Prime) :
    ((((Ioc 0 ⌊2*x⌋₊).filter fun n ↦ jointFirstPower l ⌊(jointDepth x)^2⌋₊ ∣ n).image
      Nat.succ).card:ℝ) ≤ 2*x/(jointDepth x)^2 := by
  let d := jointFirstPower l ⌊(jointDepth x)^2⌋₊
  have hx₀ := zero_lt_one.trans_le hx
  have hz := zero_lt_one.trans_le (jointDepth_range hx).1
  have hd : (jointDepth x)^2 < (d:ℝ) :=
    (Nat.floor_lt (sq_nonneg _)).mp (jointFirstPower_gt hp _)
  have he := (sq_pos_of_pos hz).trans hd
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  rw [Nat.Ioc_filter_dvd_card_eq_div]
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*x)
    (sq_pos_of_pos hz) hd.le)
  rw [le_div_iff₀ he]
  exact (show ((⌊2*x⌋₊/d:ℕ):ℝ)*d ≤ ⌊2*x⌋₊ by
    exact_mod_cast Nat.div_mul_le_self ⌊2*x⌋₊ d).trans (Nat.floor_le (by positivity))

theorem jointPowers_bound {x : ℝ} (hx : 1 ≤ x) :
    ((jointPowers x).card:ℝ) ≤ 2*x/jointDepth x := by
  have hx₀ := zero_lt_one.trans_le hx
  have hz := zero_lt_one.trans_le (jointDepth_range hx).1
  have hs : Nat.primesLE ⌊jointDepth x⌋₊ ⊆ Icc 1 ⌊jointDepth x⌋₊ := by
    intro l hl
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hl).one_le,Nat.le_of_mem_primesLE hl⟩
  have hc := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have hk := (Nat.le_floor_iff hz.le).mp hc
  unfold jointPowers
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun l h ↦ jointPowers_piece hx (Nat.prime_of_mem_primesLE h))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hk (by positivity :
    0 ≤ 2*x/(jointDepth x)^2)).trans_eq (by field_simp)

end MersennePrimes
