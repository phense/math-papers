-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Scale
import Mathlib.Tactic

/-!
# Indexing the oriented half arcs

An index consists of q, a reduced residue a in [0,q), and a flag for reflection.
The reflected index has center (q-a)/q. At denominator one the two flags
therefore select opposite endpoints.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment

abbrev Index := Σ _ : ℕ, ℕ × Bool

def residues (q : ℕ) := (Finset.range q).filter (fun a ↦ Nat.Coprime a q)
def sides (q : ℕ) : Finset (ℕ × Bool) := residues q ×ˢ Finset.univ
def windowsAt (S : ℝ) : Finset Index := (Finset.Icc 1 ⌊S⌋₊).sigma sides
def windows (N : ℕ) := windowsAt (H N)

def num (i : Index) := if i.2.2 then i.1 - i.2.1 else i.2.1
def center (i : Index) : ℝ := (num i : ℝ) / i.1

def point (N : ℕ) (i : Index) (t : ℝ) :=
  if i.2.2 then center i - t / (i.1 * (N : ℝ)) else center i + t / (i.1 * (N : ℝ))

def coord (N : ℕ) (i : Index) (x : ℝ) :=
  (if i.2.2 then center i - x else x - center i) * (i.1 * (N : ℝ))

def cellAt (N : ℕ) (S : ℝ) (i : Index) : Set ℝ :=
  if i.2.2 then Set.Ioo (center i - S / (i.1 * (N : ℝ))) (center i)
  else Set.Ioo (center i) (center i + S / (i.1 * (N : ℝ)))

def arcsAt (N : ℕ) (S : ℝ) := ⋃ i ∈ windowsAt S, cellAt N S i
def restAt (N : ℕ) (S : ℝ) := Set.Icc (0 : ℝ) 1 \ arcsAt N S

def cell (N : ℕ) (i : Index) := cellAt N (H N) i
def arcs (N : ℕ) := ⋃ i ∈ windows N, cell N i
def rest (N : ℕ) := Set.Icc (0 : ℝ) 1 \ arcs N

/-- Separate the order from the upper limit on the coordinates and denominators. -/
structure Frame (N : ℕ) (S : ℝ) : Prop where
  hn : 1 ≤ N
  hp : 0 < S
  le : S ≤ N

theorem standardFrame {N : ℕ} (hN : 1 ≤ N) : Frame N (H N) := ⟨hN,H_pos hN,H_le hN⟩

theorem Frame.mem_windows {N : ℕ} {S : ℝ} (w : Frame N S) {i : Index} :
    i ∈ windowsAt S ↔ 0 < i.1 ∧ (i.1 : ℝ) ≤ S ∧ i.2.1 < i.1 ∧ i.2.1.Coprime i.1 := by
  simp only [windowsAt, Finset.mem_sigma, Finset.mem_Icc, Nat.le_floor_iff w.hp.le,
    sides, Finset.mem_product, residues, Finset.mem_filter, Finset.mem_range, Finset.mem_univ,
    and_true]
  tauto

theorem Frame.num_coprime {N : ℕ} {S : ℝ} (w : Frame N S) {i : Index} (hi : i ∈ windowsAt S) :
    (num i).Coprime i.1 := by
  obtain ⟨_,_,ha,hc⟩ := w.mem_windows.mp hi
  unfold num
  split
  · exact (Nat.coprime_self_sub_left ha.le).mpr hc
  · exact hc

theorem measurable_cellAt (N : ℕ) (S : ℝ) (i : Index) : MeasurableSet (cellAt N S i) := by
  unfold cellAt
  split <;> exact measurableSet_Ioo

theorem measurable_arcsAt (N : ℕ) (S : ℝ) : MeasurableSet (arcsAt N S) :=
  (windowsAt S).finite_toSet.measurableSet_biUnion (fun i _ ↦ measurable_cellAt N S i)

theorem measurable_restAt (N : ℕ) (S : ℝ) : MeasurableSet (restAt N S) := measurableSet_Icc.diff (measurable_arcsAt N S)

theorem Frame.point_eq {N : ℕ} {S : ℝ} (w : Frame N S) {i : Index} (hi : i ∈ windowsAt S) (t : ℝ) :
    point N i t = if i.2.2 then 1 - ((i.2.1 : ℝ) + t/N) / i.1
      else ((i.2.1 : ℝ) + t/N) / i.1 := by
  obtain ⟨hq,_,ha,_⟩ := w.mem_windows.mp hi
  have hp : (0 : ℝ) < i.1 := by exact_mod_cast hq
  have hn : (0 : ℝ) < N := by exact_mod_cast w.hn
  simp only [point, center, num]
  split
  · rw [Nat.cast_sub ha.le]
    field_simp
    ring
  · field_simp

theorem Frame.coord_point {N : ℕ} {S : ℝ} (w : Frame N S) {i : Index} (hi : i ∈ windowsAt S) (t : ℝ) :
    coord N i (point N i t) = t := by
  have hN := w.hn
  have hq := (w.mem_windows.mp hi).1
  have hp : (i.1 : ℝ) * N ≠ 0 := by positivity
  simp only [coord, point]
  split <;> simp [div_mul_cancel₀ _ hp]

theorem Frame.point_coord {N : ℕ} {S : ℝ} (w : Frame N S) {i : Index} (hi : i ∈ windowsAt S) (x : ℝ) :
    point N i (coord N i x) = x := by
  have hN := w.hn
  have hq := (w.mem_windows.mp hi).1
  have hp : (i.1 : ℝ) * N ≠ 0 := by positivity
  simp only [coord, point]
  split <;> simp [mul_div_cancel_right₀ _ hp]

theorem Frame.cell_iff {N : ℕ} {S : ℝ} (w : Frame N S) {i : Index} (hi : i ∈ windowsAt S) {x : ℝ} :
    x ∈ cellAt N S i ↔ coord N i x ∈ Set.Ioo (0 : ℝ) S := by
  have hN := w.hn
  have hq := (w.mem_windows.mp hi).1
  have hp : 0 < (i.1 : ℝ) * N := by positivity
  simp only [cellAt, coord]
  split <;> simp only [Set.mem_Ioo, mul_pos_iff_of_pos_right hp, ← lt_div_iff₀ hp] <;>
    constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

theorem Frame.point_mem {N : ℕ} {S : ℝ} (w : Frame N S) {i : Index} (hi : i ∈ windowsAt S)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) S) : point N i t ∈ cellAt N S i := by
  rw [w.cell_iff hi, w.coord_point hi]
  exact ht

theorem point_zero (N : ℕ) (i : Index) : point N i 0 = center i := by
  simp [point]

theorem Frame.base_mem {N : ℕ} {S : ℝ} (w : Frame N S) {a q : ℕ} (ha : a < q)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) S) :
    ((a : ℝ) + t/N) / q ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast w.hn
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_le a).trans_lt ha
  have hu : t/N ≤ 1 := div_le_one_of_le₀ (ht.2.trans w.le) hn.le
  have ha' : (a : ℝ) + 1 ≤ q := by exact_mod_cast ha
  have ht0 := ht.1
  exact ⟨by positivity, div_le_one_of_le₀ (by linarith) hq.le⟩

theorem Frame.point_unit {N : ℕ} {S : ℝ} (w : Frame N S) {i : Index} (hi : i ∈ windowsAt S)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) S) : point N i t ∈ Set.Icc (0 : ℝ) 1 := by
  have hm := w.base_mem (w.mem_windows.mp hi).2.2.1 ht
  rw [w.point_eq hi]
  split
  · exact ⟨sub_nonneg.mpr hm.2, sub_le_self _ hm.1⟩
  · exact hm

theorem Frame.center_unit {N : ℕ} {S : ℝ} (w : Frame N S) {i : Index} (hi : i ∈ windowsAt S) :
    center i ∈ Set.Icc (0 : ℝ) 1 :=
  point_zero N i ▸ w.point_unit hi ⟨le_rfl, w.hp.le⟩

theorem Frame.cell_unit {N : ℕ} {S : ℝ} (w : Frame N S) {i : Index} (hi : i ∈ windowsAt S) :
    cellAt N S i ⊆ Set.Icc 0 1 := by
  intro x hx
  simpa only [w.point_coord hi] using
    w.point_unit hi (Set.Ioo_subset_Icc_self ((w.cell_iff hi).mp hx))

theorem Frame.arcs_unit {N : ℕ} {S : ℝ} (w : Frame N S) : arcsAt N S ⊆ Set.Icc 0 1 := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
  exact w.cell_unit hi hx

theorem Frame.point_dist {N : ℕ} {S : ℝ} (w : Frame N S) {i : Index} (hi : i ∈ windowsAt S)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) S) : dist (point N i t) (center i) ≤ S / N := by
  have hq : (1 : ℝ) ≤ i.1 := by exact_mod_cast (w.mem_windows.mp hi).1
  have hp : (0 : ℝ) < N := by exact_mod_cast w.hn
  have hq' : (0 : ℝ) < i.1 := by linarith
  have ht0 := ht.1
  have he : t / (i.1 * (N : ℝ)) ≤ S / N := by
    gcongr
    · exact w.hp.le
    · exact ht.2
    · nlinarith
  rw [Real.dist_eq, point]
  split <;> rw [abs_le] <;> constructor <;>
    linarith [show 0 ≤ t / (i.1 * (N : ℝ)) by positivity]

theorem mem_windows {N : ℕ} (hN : 1 ≤ N) {i : Index} :
    i ∈ windows N ↔ 0 < i.1 ∧ (i.1 : ℝ) ≤ H N ∧ i.2.1 < i.1 ∧ i.2.1.Coprime i.1 :=
  (standardFrame hN).mem_windows

theorem num_coprime {N : ℕ} (hN : 1 ≤ N) {i : Index} (hi : i ∈ windows N) :
    (num i).Coprime i.1 :=
  (standardFrame hN).num_coprime hi

theorem measurable_cell (N : ℕ) (i : Index) : MeasurableSet (cell N i) :=
  measurable_cellAt N (H N) i

theorem measurable_arcs (N : ℕ) : MeasurableSet (arcs N) :=
  measurable_arcsAt N (H N)

theorem measurable_rest (N : ℕ) : MeasurableSet (rest N) :=
  measurable_restAt N (H N)

theorem point_eq {N : ℕ} (hN : 1 ≤ N) {i : Index} (hi : i ∈ windows N) (t : ℝ) :
    point N i t = if i.2.2 then 1 - ((i.2.1 : ℝ) + t/N) / i.1
      else ((i.2.1 : ℝ) + t/N) / i.1 :=
  (standardFrame hN).point_eq hi t

theorem coord_point {N : ℕ} (hN : 1 ≤ N) {i : Index} (hi : i ∈ windows N) (t : ℝ) :
    coord N i (point N i t) = t :=
  (standardFrame hN).coord_point hi t

theorem point_coord {N : ℕ} (hN : 1 ≤ N) {i : Index} (hi : i ∈ windows N) (x : ℝ) :
    point N i (coord N i x) = x :=
  (standardFrame hN).point_coord hi x

theorem cell_iff {N : ℕ} (hN : 1 ≤ N) {i : Index} (hi : i ∈ windows N) {x : ℝ} :
    x ∈ cell N i ↔ coord N i x ∈ Set.Ioo (0 : ℝ) (H N) :=
  (standardFrame hN).cell_iff hi

theorem point_mem {N : ℕ} (hN : 1 ≤ N) {i : Index} (hi : i ∈ windows N)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (H N)) : point N i t ∈ cell N i :=
  (standardFrame hN).point_mem hi ht

theorem base_mem {N : ℕ} (hN : 1 ≤ N) {a q : ℕ} (ha : a < q)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (H N)) :
    ((a : ℝ) + t/N) / q ∈ Set.Icc (0 : ℝ) 1 :=
  (standardFrame hN).base_mem ha ht

theorem point_unit {N : ℕ} (hN : 1 ≤ N) {i : Index} (hi : i ∈ windows N)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (H N)) : point N i t ∈ Set.Icc (0 : ℝ) 1 :=
  (standardFrame hN).point_unit hi ht

theorem center_unit {N : ℕ} (hN : 1 ≤ N) {i : Index} (hi : i ∈ windows N) :
    center i ∈ Set.Icc (0 : ℝ) 1 :=
  (standardFrame hN).center_unit hi

theorem cell_unit {N : ℕ} (hN : 1 ≤ N) {i : Index} (hi : i ∈ windows N) :
    cell N i ⊆ Set.Icc 0 1 :=
  (standardFrame hN).cell_unit hi

theorem arcs_unit {N : ℕ} (hN : 1 ≤ N) : arcs N ⊆ Set.Icc 0 1 :=
  (standardFrame hN).arcs_unit

theorem point_dist {N : ℕ} (hN : 1 ≤ N) {i : Index} (hi : i ∈ windows N)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (H N)) : dist (point N i t) (center i) ≤ H N / N :=
  (standardFrame hN).point_dist hi ht

end FareyFourthMoment
