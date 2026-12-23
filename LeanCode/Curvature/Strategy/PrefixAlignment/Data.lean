import Curvature.Strategy.PrefixAlignment.CapMetric
import Curvature.Strategy.PrefixAlignment.CapRows
import Curvature.Strategy.PrefixAlignment.Enlarge
import Curvature.Strategy.PrefixAlignment.FrameRows
import Curvature.Strategy.PrefixAlignment.Ordinary
import Curvature.Strategy.Provisional.GraphLabels

/-!
# The alignment data of face records

For Lemma `st:fd152-4:alignment`. Face records with a planar setting at `K_f`, the sharp bounds at
`C_s` and the angular hypotheses at `C_A` form the data of `st:fd115-3:data` at one constant K. The
constant depends only on the constants of the records, on the cap metric constant and on
`K_f, C_s, C_A`. The background has the original frame and phases, the labels are those of the
record and the seed is the prepared seed.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.Alignment (Background FaceSetting SlabData)
open Optical.NormalData (Event Sign)

variable {S d : ℝ} {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes}

/-- The constant of the alignment data. The summands bound the comparison of the angular labels, the
slope of the graph, the cap metric, the cap record, the planar setting, the ordinary row and the
angular row. -/
def alignmentCost (p : Parameters A) (k : RecordConstants) (Kf Cs CA : ℝ) : ℝ :=
  1 + k.chart + √(k.normal*k.chart) + 100*p.W.C + 2*k.initial + Kf +
    (12 * sharpCost k.normal k.chart 1 k.initial k.ordinary k.lapse + Cs) + CA

variable {k : RecordConstants} {Kf Cs CA : ℝ}

/-- The conditions on the constant of the alignment data. -/
structure AlignmentConstant (p : Parameters A) (k : RecordConstants) (Kf Cs CA K : ℝ) : Prop where
  one : 1 ≤ K
  chart : k.chart ≤ K
  slope : √(k.normal*k.chart) ≤ K
  metric : 100*p.W.C ≤ K
  initial : k.initial ≤ K
  setting : Kf ≤ K
  sharp : Cs ≤ K
  ordinary : 12 * sharpCost k.normal k.chart 1 k.initial k.ordinary k.lapse + Cs ≤ K
  normal : CA ≤ K
  nonneg : 0 ≤ CA
  angular : CA + k.initial ≤ K

theorem alignmentCost_bounds (hk : 1 ≤ k.normal) (hf : 1 ≤ Kf) (hs : 1 ≤ Cs) (hA : 1 ≤ CA) :
    AlignmentConstant p k Kf Cs CA (alignmentCost p k Kf Cs CA) := by
  have h₁ := k.one_chart
  have h₂ := Real.sqrt_nonneg (k.normal*k.chart)
  have h₃ := p.W.ge_one
  have h₄ := k.one_initial
  have h₅ := (sharpCost_bounds hk h₁ le_rfl h₄ k.one_ordinary k.one_lapse).1
  constructor <;> first | rw [alignmentCost]; linarith | linarith

namespace FaceRecords

variable {I : Inputs P D hs S d z} (F : FaceRecords k I)
    (Q : F.labels.toPrefixLabels.PlanarSettings Kf) {K : ℝ}
    (hK : AlignmentConstant p k Kf Cs CA K) (hr : k.broad * z.η ≤ 1)
    (hs : SharpBounds Q k.profiles Cs z.η)
    (ht : I.TurnBounds F.normal.comparison F.labels.toLabelCharts CA)

/-- **The alignment data of the records.** The graph setting is the given one with the larger
constant. -/
def alignmentData : SlabData k.profiles K k.normal S z.η where
  toBackground := I.alignmentBackground F.normal.comparison
  one := hK.one
  range := ⟨z.η_mem.1.le,z.unit⟩
  spatial t ht := (I.toProvisionalData.frame_rows ht).1.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by linarith [hK.one]) z.η_mem.1.le))
  temporal t ht := (I.toProvisionalData.frame_rows ht).2.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by linarith [hK.one]) z.η_mem.1.le))
  labels := F.labels.toLabelCharts
  optical σ θ := FaceChart.Comparison.mono (F.comparison.angular σ θ)
    (zero_lt_one.trans_le k.one_chart) (hK.chart.trans (le_self_pow₀ hK.one two_ne_zero))
  seed := P.U D ‹_›
  smooth_seed := (P.toPreparation.U_graph D ‹_›).2.2.2
  seed_minus := I.initial.incoming
  seed_plus := I.initial.outgoing
  slope σ θ c y := (F.labels.toLabelCharts.graph_slope (F.comparison.graph σ θ) c y).trans hK.slope
  cap_metric := (Provisional.cap_row D I.initial.metric).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul hK.metric I.input ENNReal.toReal_nonneg (zero_le_one.trans hK.one)))
  cap_limit := cap_infinity D I.initial.metric
  cap_normal σ θ x := (F.caps.normal_row σ θ x).trans
    (mul_le_mul hK.initial I.input ENNReal.toReal_nonneg (zero_le_one.trans hK.one))
  cap_hessian σ θ x := (F.caps.hessian_row σ θ x).trans hK.initial
  planar σ θ c := (FaceSetting.ofPlanar (Q σ θ c)).enlarge hK.setting
  ordinary σ θ c := by
    refine (FaceSetting.enlarge_row (FaceSetting.ofPlanar (Q σ θ c)) hK.setting).trans_le ?_
    have J := I.sharpInputs F.comparison F.caps F.ordinary F.lapse
      ⟨mul_nonneg (zero_le_one.trans k.one_broad) z.η_mem.1.le,hr⟩ F.rays F.labels.paths
    exact (J.ordinary_row le_rfl Heat.Bands.Cutoff.standard z.η_mem.1 σ θ c (Q σ θ c)
      (zero_le_one.trans hs.one) (hs.rays σ θ c)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hK.ordinary z.η_mem.1.le))
  splitting σ θ c := by
    obtain ⟨U,G,H⟩ := hs.chi σ θ c
    exact ⟨U,G,(FaceSetting.Splitting.ofPlanar H).enlarge hK.setting
      (mul_le_mul_of_nonneg_right hK.sharp z.η_mem.1.le)⟩
  bounded σ θ v hv q hq := le_of_pointSup (zero_le_one.trans hK.one) (fun c =>
    (ht.normal σ θ c v hv).trans (ENNReal.ofReal_le_ofReal hK.normal)) hq
  angular σ θ c v hv := by
    have h₁ := (add_le_add_right ((F.labels.graphChart σ θ).faceSup_le c
      ((I.alignmentBackground F.normal.comparison).lapseRate σ θ v)) _).trans (ht.turn σ θ c v hv)
    have h₂ := (FaceSetting.enlarge_faceHalf (FaceSetting.ofPlanar (Q σ θ c)) hK.setting
      (chiTurnField I.transported σ θ v)).trans_le (F.caps.shear_half F.comparison (Q σ θ c) hv)
    have h₃ : k.initial * D.d.η.toReal ≤ k.initial * z.η :=
      mul_le_mul_of_nonneg_left I.input (zero_le_one.trans k.one_initial)
    refine (add_right_comm _ _ _).trans_le ((add_le_add h₁ (h₂.trans
      (ENNReal.ofReal_le_ofReal h₃))).trans ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg hK.nonneg z.η_mem.1.le)
      (mul_nonneg (zero_le_one.trans k.one_initial) z.η_mem.1.le),← add_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK.angular z.η_mem.1.le)

end FaceRecords
end Curvature.Strategy.Provisional
