module

public import MersennePrimes.PoolValues
import Mathlib.Tactic

/-! Infinitely many normalized values with at least two distinct prime factors outside four modulo eight. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem zsigmondy_earlier {n q : ℕ} (h : Nat.IsZsigmondyPrime 2 n q) {k : ℕ}
    (hk : 0 < k) (hkn : k < n) : ¬ q ∣ Nat.cyclotomicEval k 2 :=
  fun hd ↦ h.not_dvd_of_lt hk hkn
    (hd.trans (Nat.cyclotomicEval_dvd_pow_sub_one dvd_rfl (by decide : 1 ≤ (2:ℕ))))

theorem primitive_values_infinite :
    Set.Infinite {v : ℕ | (∃ n : ℕ, n % 8 ≠ 4 ∧ v = primitiveValue n) ∧
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ v ∧ r ∣ v} := by
  obtain ⟨η,δ,c,_,_,_,_,hc,h⟩ := many_primitive_values
  rw [Set.infinite_iff_exists_gt]
  intro a
  obtain ⟨X,⟨V,hV,hw⟩,hx⟩ := ((h 0 zero_lt_one).and (eventually_gt_atTop (a:ℝ))).exists
  have hx0 : 0 < X := (Nat.cast_nonneg a).trans_lt hx
  have hh : 0 < (V.card:ℝ) := lt_of_lt_of_le (by positivity) hV
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.cast_pos.mp hh)
  obtain ⟨n,q,he,hv',hv'',_⟩ := hw v hv
  obtain ⟨_,_,_,ho,_,_,_,_,hp,_,hl,_,_,_,hd,_,r,hr,hdr,hne⟩ := he
  have ha : a < q := by exact_mod_cast hx.trans hl
  have ht : 0 < v := hv''.symm ▸ Nat.cyclotomicEval_pos (by decide : 1 < (2:ℕ))
  rw [← hv''] at hd hdr
  have h8 : n%8 ≠ 4 := by obtain ⟨k,hk⟩ := ho; omega
  exact ⟨v,⟨⟨n,h8,hv'⟩,q,r,hp,hr,hne.symm,hd,hdr⟩,ha.trans_le (Nat.le_of_dvd ht hd)⟩

end MersennePrimes
