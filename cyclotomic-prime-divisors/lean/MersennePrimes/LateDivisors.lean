module

public import MersennePrimes.EarlierIndex
public import MersennePrimes.MissProduct
import Mathlib.Tactic

/-! Prime moduli above a threshold that identify prescribed pairs of indices. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

@[expose] def lateFactors (X : ℝ) (n : ℕ) :=
  (mersenne n).primeFactors.filter (fun p : ℕ ↦ X < p)

theorem mem_lateFactors {X : ℝ} {p n : ℕ} (hn : 0 < n) :
    p ∈ lateFactors X n ↔ p.Prime ∧ X < p ∧ p ∣ mersenne n := by
  simp only [lateFactors,mem_filter,Nat.mem_primeFactors]
  have := (mersenne_pos.mpr hn).ne'
  tauto

theorem lateFactors_bound {X : ℝ} (hx : 0 < X) (n : ℕ) :
    ((lateFactors X n).card:ℝ)*log X ≤ (n:ℝ)*log 2 := by
  by_cases hn : n = 0
  · subst n
    simp [lateFactors,mersenne]
  have hm := mersenne_pos.mpr (Nat.pos_of_ne_zero hn)
  have he := divisors_log_sum hm (S := lateFactors X n) fun p hp ↦
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,
      Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1⟩
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum (fun p hp ↦ log_le_log hx (mem_filter.mp hp).2.le)).trans
    (he.trans ?_)
  rw [← log_pow]
  exact log_le_log (Nat.cast_pos.mpr hm) (by exact_mod_cast Nat.sub_le (2^n) 1)

@[expose] def lateDivisors (X : ℝ) (a : ℕ) (Q : Finset ℕ) :=
  Q.biUnion (fun q ↦ lateFactors X (q-a))

theorem mem_lateDivisors {X : ℝ} {p a : ℕ} {Q : Finset ℕ} (hp : p.Prime)
    (hp' : 2 < p) (hx : X < p) (hQ : ∀ q ∈ Q, a < q) :
    p ∈ lateDivisors X a Q ↔ ∃ q ∈ Q, mersenne a ≡ mersenne q [MOD p] := by
  rw [lateDivisors,mem_biUnion]
  apply exists_congr
  intro q
  exact and_congr_right fun hq ↦ by
    rw [mem_lateFactors (Nat.sub_pos_of_lt (hQ _ hq)),mersenne_residue_iff hp hp' (hQ _ hq).le]
    simp only [hp,hx,true_and]

theorem lateDivisors_bound {X : ℝ} (hx : 1 < X) (a : ℕ) (Q : Finset ℕ) :
    ((lateDivisors X a Q).card:ℝ)*log X ≤ ∑ q ∈ Q, ((q-a:ℕ):ℝ)*log 2 := by
  have hc : (lateDivisors X a Q).card ≤ ∑ q ∈ Q, (lateFactors X (q-a)).card :=
    card_biUnion_le
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hc) (log_pos hx).le
  rw [Nat.cast_sum,sum_mul] at he
  exact he.trans (sum_le_sum fun q _ ↦ lateFactors_bound (zero_lt_one.trans hx) (q-a))

theorem lateDivisors_cap {X H : ℝ} (hx : 1 < X) (a : ℕ) {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, (q:ℝ) ≤ H) :
    ((lateDivisors X a Q).card:ℝ)*log X ≤ Q.card*H := by
  refine (lateDivisors_bound hx a Q).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun q hq ↦ (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)] : log 2 ≤ 1)).trans
      ((Nat.cast_le.mpr (Nat.sub_le q a)).trans (hQ q hq))

end MersennePrimes
