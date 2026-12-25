module

public import MersennePrimes.Order
import Mathlib.Tactic

/-! The order product retains repeated occurrences of a rank. The rank need not be prime. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

@[expose] def factorOrder (q : ℕ) := orderOf (2 : ZMod q)

theorem factorOrder_dvd {n m : ℕ} : factorOrder m ∣ n ↔ m ∣ mersenne n :=
  orderOf_dvd_iff_pow_eq_one.trans divisor_iff_pow.symm

theorem factorOrder_gt {n m : ℕ} (hn : 0 < n) (hm : 1 < m) (h : m ∣ mersenne n) :
    1 < factorOrder m := by
  have hh := Nat.pos_of_dvd_of_pos (factorOrder_dvd.mpr h) hn
  by_contra! hle
  have hu : factorOrder m ∣ 1 := (show factorOrder m = 1 by omega).dvd
  have hd : m ∣ 1 := factorOrder_dvd.mp hu
  exact hm.ne' (Nat.eq_one_of_dvd_one hd)

theorem factorOrder_mono {m q : ℕ} (h : q ∣ m) : factorOrder q ∣ factorOrder m :=
  factorOrder_dvd.mpr (h.trans (factorOrder_dvd.mp dvd_rfl))

theorem factorOrder_dvd_predecessor {q : ℕ} (hp : q.Prime) (ho : Odd q) :
    factorOrder q ∣ q-1 := by
  apply factorOrder_dvd.mpr
  exact (Nat.modEq_iff_dvd' (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))).mp
    (Nat.ModEq.pow_card_sub_one_eq_one hp ho.coprime_two_left).symm

@[expose] def orderProduct (m : ℕ) := (m.primeFactorsList.map factorOrder).prod

theorem orderProduct_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    orderProduct (a*b) = orderProduct a * orderProduct b := by
  unfold orderProduct
  rw [((Nat.perm_primeFactorsList_mul ha hb).map factorOrder).prod_eq,List.map_append,
    List.prod_append]

theorem orderProduct_pow {q : ℕ} (hq : q.Prime) (e : ℕ) :
    orderProduct (q^e) = factorOrder q ^ e := by
  rw [orderProduct,hq.primeFactorsList_pow,List.map_replicate,List.prod_replicate]

theorem orderProduct_prime {q : ℕ} (hq : q.Prime) : orderProduct q = factorOrder q := by
  simpa only [pow_one] using orderProduct_pow hq 1

theorem orderProduct_pos {n m : ℕ} (hn : 0 < n) (h : m ∣ mersenne n) :
    0 < orderProduct m := by
  apply List.prod_pos
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  exact Nat.pos_of_dvd_of_pos
    (factorOrder_dvd.mpr ((Nat.dvd_of_mem_primeFactorsList hq).trans h)) hn

end MersennePrimes
