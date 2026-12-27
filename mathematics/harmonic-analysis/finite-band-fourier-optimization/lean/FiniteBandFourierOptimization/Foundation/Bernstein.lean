-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.Bernstein. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Angular

/-!
# A polynomial inequality for the one-sided phase multiplier

All coefficients in the proof are integers. The two charts correspond to
`0 ≤ |1-z| ≤ 1` and `1 ≤ |1-z| ≤ 2`. Each identity uses a tensor product of
Bernstein bases without binomial factors. No numerical evaluation is used.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cubic

def x (t c : ℝ) := 1 - t*c
def n (t c : ℝ) := 1 - 2*t*c + t^2
def a (t c : ℝ) := 2*(x t c)^2 - n t c
def b (t c : ℝ) := x t c * (4*(x t c)^2 - 3*n t c)

/-- The right side after multiplying by 140. -/
def major (t c : ℝ) : ℝ :=
  140*(1+t)*(1-c) + 65*a t c + 40*b t c - n t c

def realPart (t c : ℝ) : ℝ :=
  140*(1-c) + 30*a t c + 20*b t c

def imagFactor (t c : ℝ) : ℝ :=
  140*(t-1) + 60*t*x t c + 20*t*(4*(x t c)^2 - n t c)

def gap (t c : ℝ) : ℝ :=
  (major t c)^2 - (realPart t c)^2 - (1-c^2)*(imagFactor t c)^2

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem majorLow {u z : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (hz : 0 ≤ z) (hw : z ≤ 1) :
    0 ≤ major u (1-(1-u/2)*z) := by
  have du := sub_nonneg.mpr hv
  have dz := sub_nonneg.mpr hw
  have he : 16 * major u (1-(1-u/2)*z) =
      (1664 * (1-u)^6 +
          6016 * u * (1-u)^5 +
          8064 * u^2 * (1-u)^4 +
          4736 * u^3 * (1-u)^3 +
          1024 * u^4 * (1-u)^2) * (1-z)^3 +
      (7232 * (1-u)^6 +
          36576 * u * (1-u)^5 +
          68288 * u^2 * (1-u)^4 +
          61792 * u^3 * (1-u)^3 +
          30048 * u^4 * (1-u)^2 +
          8384 * u^5 * (1-u) +
          1184 * u^6) * z * (1-z)^2 +
      (9472 * (1-u)^6 +
          55104 * u * (1-u)^5 +
          118304 * u^2 * (1-u)^4 +
          119456 * u^3 * (1-u)^3 +
          60904 * u^4 * (1-u)^2 +
          16048 * u^5 * (1-u) +
          1928 * u^6) * z^2 * (1-z) +
      (3904 * (1-u)^6 +
          24544 * u * (1-u)^5 +
          58080 * u^2 * (1-u)^4 +
          64960 * u^3 * (1-u)^3 +
          35720 * u^4 * (1-u)^2 +
          9584 * u^5 * (1-u) +
          1064 * u^6) * z^3 := by
    unfold major a b n x
    ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 16)
  rw [he]
  positivity

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem majorHigh {u z : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (hz : 0 ≤ z) (hw : z ≤ 1) :
    0 ≤ major (u+1) (1-(1-(u+1)/2)*z) := by
  have du := sub_nonneg.mpr hv
  have dz := sub_nonneg.mpr hw
  have he : 16 * major (u+1) (1-(1-(u+1)/2)*z) =
      (1024 * u^2 * (1-u)^4 +
          3456 * u^3 * (1-u)^3 +
          4224 * u^4 * (1-u)^2 +
          2176 * u^5 * (1-u) +
          384 * u^6) * (1-z)^3 +
      (1184 * (1-u)^6 +
          5824 * u * (1-u)^5 +
          17248 * u^2 * (1-u)^4 +
          32672 * u^3 * (1-u)^3 +
          32128 * u^4 * (1-u)^2 +
          13216 * u^5 * (1-u) +
          1152 * u^6) * z * (1-z)^2 +
      (1928 * (1-u)^6 +
          7088 * u * (1-u)^5 +
          16104 * u^2 * (1-u)^4 +
          34336 * u^3 * (1-u)^3 +
          42144 * u^4 * (1-u)^2 +
          19904 * u^5 * (1-u) +
          1152 * u^6) * z^2 * (1-z) +
      (1064 * (1-u)^6 +
          3184 * u * (1-u)^5 +
          3720 * u^2 * (1-u)^4 +
          7680 * u^3 * (1-u)^3 +
          14240 * u^4 * (1-u)^2 +
          8864 * u^5 * (1-u) +
          384 * u^6) * z^3 := by
    unfold major a b n x
    ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 16)
  rw [he]
  positivity

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem gapLow {u z : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (hz : 0 ≤ z) (hw : z ≤ 1) :
    0 ≤ gap u (1-(1-u/2)*z) := by
  have du := sub_nonneg.mpr hv
  have dz := sub_nonneg.mpr hw
  have he : 16 * gap u (1-(1-u/2)*z) =
      (133056 * (1-u)^12 +
          963328 * u * (1-u)^11 +
          3036928 * u^2 * (1-u)^10 +
          5442816 * u^3 * (1-u)^9 +
          6062720 * u^4 * (1-u)^8 +
          4295936 * u^5 * (1-u)^7 +
          1890048 * u^6 * (1-u)^6 +
          471808 * u^7 * (1-u)^5 +
          51136 * u^8 * (1-u)^4) * (1-z)^6 +
      (413056 * (1-u)^12 +
          4204672 * u * (1-u)^11 +
          17034112 * u^2 * (1-u)^10 +
          37374464 * u^3 * (1-u)^9 +
          49727360 * u^4 * (1-u)^8 +
          41942528 * u^5 * (1-u)^7 +
          22567552 * u^6 * (1-u)^6 +
          7570432 * u^7 * (1-u)^5 +
          1510144 * u^8 * (1-u)^4 +
          170880 * u^9 * (1-u)^3 +
          10752 * u^10 * (1-u)^2) * z * (1-z)^5 +
      (383040 * (1-u)^12 +
          10058880 * u * (1-u)^11 +
          62221504 * u^2 * (1-u)^10 +
          187007616 * u^3 * (1-u)^9 +
          334991360 * u^4 * (1-u)^8 +
          393649024 * u^5 * (1-u)^7 +
          321348032 * u^6 * (1-u)^6 +
          189507200 * u^7 * (1-u)^5 +
          82577536 * u^8 * (1-u)^4 +
          26493440 * u^9 * (1-u)^3 +
          6002304 * u^10 * (1-u)^2 +
          869632 * u^11 * (1-u) +
          62016 * u^12) * z^2 * (1-z)^4 +
      (62720 * (1-u)^12 +
          17455360 * u * (1-u)^11 +
          139328256 * u^2 * (1-u)^10 +
          489686144 * u^3 * (1-u)^9 +
          994190400 * u^4 * (1-u)^8 +
          1300159456 * u^5 * (1-u)^7 +
          1160028928 * u^6 * (1-u)^6 +
          729986880 * u^7 * (1-u)^5 +
          328812064 * u^8 * (1-u)^4 +
          105174880 * u^9 * (1-u)^3 +
          22939456 * u^10 * (1-u)^2 +
          3099648 * u^11 * (1-u) +
          200544 * u^12) * z^3 * (1-z)^3 +
      (24640 * (1-u)^12 +
          19609600 * u * (1-u)^11 +
          169442944 * u^2 * (1-u)^10 +
          639115136 * u^3 * (1-u)^9 +
          1383491200 * u^4 * (1-u)^8 +
          1911310624 * u^5 * (1-u)^7 +
          1777791072 * u^6 * (1-u)^6 +
          1146252640 * u^7 * (1-u)^5 +
          518574436 * u^8 * (1-u)^4 +
          163340400 * u^9 * (1-u)^3 +
          34464184 * u^10 * (1-u)^2 +
          4426672 * u^11 * (1-u) +
          266596 * u^12) * z^4 * (1-z)^2 +
      (126336 * (1-u)^12 +
          11845248 * u * (1-u)^11 +
          102838144 * u^2 * (1-u)^10 +
          402986880 * u^3 * (1-u)^9 +
          912116160 * u^4 * (1-u)^8 +
          1314696352 * u^5 * (1-u)^7 +
          1265457216 * u^6 * (1-u)^6 +
          833052928 * u^7 * (1-u)^5 +
          378066920 * u^8 * (1-u)^4 +
          117123520 * u^9 * (1-u)^3 +
          23836656 * u^10 * (1-u)^2 +
          2898528 * u^11 * (1-u) +
          162024 * u^12) * z^5 * (1-z) +
      (61376 * (1-u)^12 +
          2873472 * u * (1-u)^11 +
          24499136 * u^2 * (1-u)^10 +
          98481920 * u^3 * (1-u)^9 +
          231488640 * u^4 * (1-u)^8 +
          347542752 * u^5 * (1-u)^7 +
          347434144 * u^6 * (1-u)^6 +
          235607392 * u^7 * (1-u)^5 +
          108722020 * u^8 * (1-u)^4 +
          33659440 * u^9 * (1-u)^3 +
          6704376 * u^10 * (1-u)^2 +
          778672 * u^11 * (1-u) +
          40356 * u^12) * z^6 := by
    unfold gap major realPart imagFactor a b n x
    ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 16)
  rw [he]
  positivity

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem gapHigh {u z : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (hz : 0 ≤ z) (hw : z ≤ 1) :
    0 ≤ gap (u+1) (1-(1-(u+1)/2)*z) := by
  have du := sub_nonneg.mpr hv
  have dz := sub_nonneg.mpr hw
  have he : 16 * gap (u+1) (1-(1-(u+1)/2)*z) =
      (51136 * u^4 * (1-u)^8 +
          346368 * u^5 * (1-u)^7 +
          1011968 * u^6 * (1-u)^6 +
          1661696 * u^7 * (1-u)^5 +
          1672320 * u^8 * (1-u)^4 +
          1052416 * u^9 * (1-u)^3 +
          402688 * u^10 * (1-u)^2 +
          85248 * u^11 * (1-u) +
          7616 * u^12) * (1-z)^6 +
      (10752 * u^2 * (1-u)^10 +
          44160 * u^3 * (1-u)^9 +
          369664 * u^4 * (1-u)^8 +
          2307072 * u^5 * (1-u)^7 +
          7012992 * u^6 * (1-u)^6 +
          11706368 * u^7 * (1-u)^5 +
          11514240 * u^8 * (1-u)^4 +
          6787584 * u^9 * (1-u)^3 +
          2349952 * u^10 * (1-u)^2 +
          458112 * u^11 * (1-u) +
          45696 * u^12) * z * (1-z)^5 +
      (62016 * (1-u)^12 +
          618752 * u * (1-u)^11 +
          3242624 * u^2 * (1-u)^10 +
          11381760 * u^3 * (1-u)^9 +
          29362816 * u^4 * (1-u)^8 +
          58966400 * u^5 * (1-u)^7 +
          91819712 * u^6 * (1-u)^6 +
          104118144 * u^7 * (1-u)^5 +
          79034880 * u^8 * (1-u)^4 +
          36442496 * u^9 * (1-u)^3 +
          8903104 * u^10 * (1-u)^2 +
          1011840 * u^11 * (1-u) +
          114240 * u^12) * z^2 * (1-z)^4 +
      (200544 * (1-u)^12 +
          1713408 * u * (1-u)^11 +
          7690816 * u^2 * (1-u)^10 +
          24649120 * u^3 * (1-u)^9 +
          61539424 * u^4 * (1-u)^8 +
          124146880 * u^5 * (1-u)^7 +
          200390528 * u^6 * (1-u)^6 +
          240266016 * u^7 * (1-u)^5 +
          192493440 * u^8 * (1-u)^4 +
          90687104 * u^9 * (1-u)^3 +
          20166656 * u^10 * (1-u)^2 +
          1171200 * u^11 * (1-u) +
          152320 * u^12) * z^3 * (1-z)^3 +
      (266596 * (1-u)^12 +
          1971632 * u * (1-u)^11 +
          7458744 * u^2 * (1-u)^10 +
          21284400 * u^3 * (1-u)^9 +
          50233636 * u^4 * (1-u)^8 +
          99318240 * u^5 * (1-u)^7 +
          167002592 * u^6 * (1-u)^6 +
          221839584 * u^7 * (1-u)^5 +
          201038400 * u^8 * (1-u)^4 +
          105495936 * u^9 * (1-u)^3 +
          24540544 * u^10 * (1-u)^2 +
          744960 * u^11 * (1-u) +
          114240 * u^12) * z^4 * (1-z)^2 +
      (162024 * (1-u)^12 +
          990048 * u * (1-u)^11 +
          2843376 * u^2 * (1-u)^10 +
          7095680 * u^3 * (1-u)^9 +
          17614760 * u^4 * (1-u)^8 +
          35529088 * u^5 * (1-u)^7 +
          59983296 * u^6 * (1-u)^6 +
          87771232 * u^7 * (1-u)^5 +
          93198720 * u^8 * (1-u)^4 +
          57077120 * u^9 * (1-u)^3 +
          14859904 * u^10 * (1-u)^2 +
          244608 * u^11 * (1-u) +
          45696 * u^12) * z^5 * (1-z) +
      (40356 * (1-u)^12 +
          189872 * u * (1-u)^11 +
          227576 * u^2 * (1-u)^10 +
          146800 * u^3 * (1-u)^9 +
          1412260 * u^4 * (1-u)^8 +
          4580832 * u^5 * (1-u)^7 +
          7962144 * u^6 * (1-u)^6 +
          12124192 * u^7 * (1-u)^5 +
          15460800 * u^8 * (1-u)^4 +
          11560960 * u^9 * (1-u)^3 +
          3530176 * u^10 * (1-u)^2 +
          31872 * u^11 * (1-u) +
          7616 * u^12) * z^6 := by
    unfold gap major realPart imagFactor a b n x
    ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 16)
  rw [he]
  positivity

theorem signs {t c : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2)
    (hc : t/2 ≤ c) (hc' : c ≤ 1) : 0 ≤ major t c ∧ 0 ≤ gap t c := by
  obtain ⟨z, hz, hw, he⟩ : ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ c = 1-(1-t/2)*z := by
    rcases ht'.eq_or_lt with h | h
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · have hp : 0 < 1-t/2 := by linarith
      refine ⟨(1-c)/(1-t/2), div_nonneg (by linarith) hp.le,
        (div_le_iff₀ hp).mpr (by linarith), ?_⟩
      rw [mul_div_cancel₀ _ hp.ne']; ring
  rw [he]
  rcases le_total t 1 with h | h
  · exact ⟨majorLow ht h hz hw, gapLow ht h hz hw⟩
  · have hu : 0 ≤ t-1 := by linarith
    have hv : t-1 ≤ 1 := by linarith
    simpa only [sub_add_cancel] using And.intro (majorHigh hu hv hz hw) (gapHigh hu hv hz hw)

end Cubic

end MathPapers.FiniteBandFourierOptimization
