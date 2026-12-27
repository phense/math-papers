-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Windows
import Mathlib.Tactic

/-!
# Disjointness and coverage of the oriented half arcs

Open cells leave their centers and their outer boundaries in the complement.
The weak inequality in Away includes the latter, and its equality case includes
the former. No exceptional set is needed in the complementary estimate.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment

theorem Frame.cell_sign {N : ℕ} {S : ℝ} (w : Frame N S) {i : Index} (hi : i ∈ windowsAt S) {x : ℝ} :
    x ∈ cellAt N S i ↔ (if i.2.2 then (num i : ℝ) - i.1 * x else i.1 * x - num i)
      ∈ Set.Ioo (0 : ℝ) (S / N) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast w.hn
  have hq : (0 : ℝ) < i.1 := by exact_mod_cast (w.mem_windows.mp hi).1
  have he : coord N i x =
      (if i.2.2 then (num i : ℝ) - i.1 * x else i.1 * x - num i) * N := by
    unfold coord center
    split <;> field_simp
  rw [w.cell_iff hi, he]
  simp only [Set.mem_Ioo, mul_pos_iff_of_pos_right hn, lt_div_iff₀ hn]

theorem Frame.expand {N : ℕ} {S T : ℝ} (w : Frame N S) (v : Frame N T)
    (ht : T ≤ S) {i : Index} (hi : i ∈ windowsAt T) : i ∈ windowsAt S := by
  obtain ⟨hq,hb,hc⟩ := v.mem_windows.mp hi
  exact w.mem_windows.mpr ⟨hq,hb.trans ht,hc⟩

theorem Frame.rest_upto {N : ℕ} {S T : ℝ} (w : Frame N S) (v : Frame N T) (ht : T ≤ S)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1 \ ⋃ i ∈ windowsAt T, cellAt N S i) :
    ∀ a q : ℕ, 0 < q → a ≤ q → a.Coprime q → (q : ℝ) ≤ T →
      (q : ℝ)*x = a ∨ S/N ≤ |(q : ℝ)*x-a| := by
  intro a q hq haq hc hqs
  refine or_iff_not_imp_left.mpr fun hne ↦ ?_
  by_contra! hnear
  apply hx.2
  rcases lt_or_gt_of_ne hne with hl | hr
  · have ha : 0 < a := by
      have ht : (0 : ℝ) ≤ q * x := mul_nonneg (Nat.cast_nonneg _) hx.1.1
      exact_mod_cast ht.trans_lt hl
    have hi : (⟨q,q-a,true⟩ : Index) ∈ windowsAt T :=
      v.mem_windows.mpr ⟨hq,hqs,by dsimp; omega,(Nat.coprime_self_sub_left haq).mpr hc⟩
    refine Set.mem_iUnion₂.mpr ⟨_,hi,(w.cell_sign (w.expand v ht hi)).mpr ?_⟩
    simp only [num, ite_true, Nat.sub_sub_self haq, Set.mem_Ioo]
    exact ⟨sub_pos.mpr hl, by linarith [(abs_lt.mp hnear).1]⟩
  · have ha : a < q := by
      have ht : (q : ℝ) * x ≤ q := mul_le_of_le_one_right (Nat.cast_nonneg _) hx.1.2
      exact_mod_cast hr.trans_le ht
    have hi : (⟨q,a,false⟩ : Index) ∈ windowsAt T := v.mem_windows.mpr ⟨hq,hqs,ha,hc⟩
    refine Set.mem_iUnion₂.mpr ⟨_,hi,(w.cell_sign (w.expand v ht hi)).mpr ?_⟩
    exact ⟨sub_pos.mpr hr,(abs_lt.mp hnear).2⟩

theorem Frame.rest_away {N : ℕ} {S : ℝ} (w : Frame N S) {x : ℝ} (hx : x ∈ restAt N S) :
    Away N S x := by
  exact w.rest_upto w le_rfl hx

private theorem Frame.close_cross {N : ℕ} {S : ℝ} (w : Frame N S) {T : ℝ}
    (v : Frame N T) (ht : T ≤ S) (hw : 2*S*T < N)
    {i j : Index} (hi : i ∈ windowsAt T) (hj : j ∈ windowsAt T) {x : ℝ} (hx : x ∈ cellAt N S i) :
    |((i.1 : ℝ) * x - num i) * j.1| < 1 / 2 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast w.hn
  have hp := w.hp
  have ha : |(i.1 : ℝ) * x - num i| < S / N := by
    have he := (w.cell_sign (w.expand v ht hi)).mp hx
    split at he
    · rw [abs_sub_comm, abs_of_pos he.1]
      exact he.2
    · rw [abs_of_pos he.1]
      exact he.2
  rw [abs_mul, Nat.abs_cast]
  calc
    _ ≤ S / N * T :=
      mul_le_mul ha.le (v.mem_windows.mp hj).2.1 (Nat.cast_nonneg _) (by positivity)
    _ < 1 / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hn (by norm_num)]
      linarith [hw]

private theorem Frame.coincident {N : ℕ} {S : ℝ} (w : Frame N S) {T : ℝ}
    (v : Frame N T) (ht : T ≤ S) (hw : 2*S*T < N)
    {i j : Index} (hi : i ∈ windowsAt T) (hj : j ∈ windowsAt T) {x : ℝ}
    (xi : x ∈ cellAt N S i) (xj : x ∈ cellAt N S j) :
    i.1 = j.1 ∧ num i = num j := by
  have hi' := abs_lt.mp (w.close_cross v ht hw hi hj xi)
  have hj' := abs_lt.mp (w.close_cross v ht hw hj hi xj)
  have hu : num i * j.1 < num j * i.1 + 1 := by
    have : (num i : ℝ) * j.1 < num j * (i.1 : ℝ) + 1 := by linarith
    exact_mod_cast this
  have hl : num j * i.1 < num i * j.1 + 1 := by
    have : (num j : ℝ) * i.1 < num i * (j.1 : ℝ) + 1 := by linarith
    exact_mod_cast this
  have he : num i * j.1 = num j * i.1 := by omega
  have hd : i.1 = j.1 := Nat.dvd_antisymm
    ((v.num_coprime hi).symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left i.1 (num j) :
      i.1 ∣ num i * j.1))
    ((v.num_coprime hj).symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left j.1 (num i) :
      j.1 ∣ num j * i.1))
  refine ⟨hd, Nat.eq_of_mul_eq_mul_right (v.mem_windows.mp hi).1 ?_⟩
  rwa [← hd] at he

theorem Frame.disjoint_upto {N : ℕ} {S : ℝ} (w : Frame N S) {T : ℝ}
    (v : Frame N T) (ht : T ≤ S) (hw : 2*S*T < N) :
    (↑(windowsAt T) : Set Index).PairwiseDisjoint (cellAt N S) := by
  rintro ⟨q,a,s⟩ hi ⟨r,b,u⟩ hj hne
  apply Set.disjoint_left.mpr
  intro x xi xj
  obtain ⟨hd,he⟩ := w.coincident v ht hw hi hj xi xj
  change q = r at hd
  subst r
  have ha : a < q := (v.mem_windows.mp hi).2.2.1
  have hb : b < q := (v.mem_windows.mp hj).2.2.1
  have hxi := ((w.cell_sign (w.expand v ht hi)).mp xi).1
  have hxj := ((w.cell_sign (w.expand v ht hj)).mp xj).1
  rw [he] at hxi
  apply hne
  cases s <;> cases u <;> simp [num] at he hxi hxj ⊢
  all_goals first | omega | linarith

theorem Frame.cells_disjoint {N : ℕ} {S : ℝ} (w : Frame N S) (hw : 2*S^2 < N) :
    (↑(windowsAt S) : Set Index).PairwiseDisjoint (cellAt N S) := by
  exact w.disjoint_upto w le_rfl (by nlinarith)

theorem cell_sign {N : ℕ} (hN : 1 ≤ N) {i : Index} (hi : i ∈ windows N) {x : ℝ} :
    x ∈ cell N i ↔ (if i.2.2 then (num i : ℝ) - i.1 * x else i.1 * x - num i)
      ∈ Set.Ioo (0 : ℝ) (H N / N) :=
  (standardFrame hN).cell_sign hi

theorem rest_away {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ rest N) :
    Away N (H N) x :=
  (standardFrame hN).rest_away hx

theorem cells_disjoint {N : ℕ} (hN : 1 ≤ N) (hw : 2 ≤ H N) :
    (↑(windows N) : Set Index).PairwiseDisjoint (cell N) :=
  (standardFrame hN).cells_disjoint (H_gap hw)

end FareyFourthMoment
