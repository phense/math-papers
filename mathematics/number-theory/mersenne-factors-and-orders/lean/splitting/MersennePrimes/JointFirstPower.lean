module

public import MersennePrimes.JointDepth
public import MersennePrimes.LogCutoffPowers
import Mathlib.Tactic

/-! Use the first power above the order threshold separately for each small prime base. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

@[expose] def jointFirstPower (l N : ℕ) := l^(Nat.log l N+1)

theorem jointFirstPower_gt {l : ℕ} (hl : l.Prime) (N : ℕ) :
    N < jointFirstPower l N := Nat.lt_pow_succ_log_self hl.one_lt N

theorem jointFirstPower_dvd {n l N : ℕ} (hn : N < n) (hN : 0 < N) (hp : l.Prime)
    (hd : l ∣ n) (hu : n.primeFactors.card ≤ 1) :
    jointFirstPower l N ∣ n := by
  have hn₀ := hN.trans hn
  have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,hn₀.ne'⟩
  have he : n.primeFactors = {l} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) (by rwa [card_singleton])).symm
  have h := Nat.prod_primeFactors_pow_factorization hn₀.ne'
  rw [he,prod_singleton] at h
  have ht : Nat.log l N < n.factorization l := by
    by_contra! h'
    exact (not_le_of_gt hn) (h.le.trans ((Nat.pow_le_pow_right hp.pos h').trans
      (Nat.pow_log_le_self l hN.ne')))
  exact (pow_dvd_pow l (Nat.succ_le_of_lt ht)).trans h.symm.dvd

@[expose] def jointPowers (x : ℝ) :=
  (Nat.primesLE ⌊jointDepth x⌋₊).biUnion fun l ↦
    (((Ioc 0 ⌊2*x⌋₊).filter fun n ↦ jointFirstPower l ⌊(jointDepth x)^2⌋₊ ∣ n).image Nat.succ)

theorem jointPowers_mem {x : ℝ} (hx : 2 ≤ x) {q l : ℕ} (hq : q ∈ orderDyad x)
    (hp : l.Prime) (hl : (l:ℝ) ≤ jointDepth x) (hd : l ∣ orderOf (2 : ZMod q))
    (hu : (orderOf (2 : ZMod q)).primeFactors.card ≤ 1)
    (hn : ⌊(jointDepth x)^2⌋₊ < orderOf (2 : ZMod q)) :
    q ∈ jointPowers x := by
  obtain ⟨hq',_,hb⟩ := (mem_orderDyad (by linarith : 0 ≤ x)).mp hq
  have hq₁ := hq'.one_lt
  have hz := (jointDepth_range (by linarith : 1 ≤ x)).1
  have hN := Nat.le_floor (by simpa using one_le_pow₀ (n := 2) hz :
    ((1:ℕ):ℝ) ≤ (jointDepth x)^2)
  have he := (jointFirstPower_dvd hn hN hp hd hu).trans (orderCutoff_dvd hx hq).2
  exact mem_biUnion.mpr ⟨l,Nat.mem_primesLE.mpr ⟨Nat.le_floor hl,hp⟩,
    mem_image.mpr ⟨q-1,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,
      (Nat.sub_le _ _).trans (Nat.le_floor hb)⟩,he⟩,by omega⟩⟩

end MersennePrimes
