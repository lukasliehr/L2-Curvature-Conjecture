import Curvature.Strategy.FaceRecords.Broad.Slab
import Curvature.Strategy.Provisional.Ordinary.FaceData

/-!
# The charts of the ray theorem and the labels of a prefix

For `st:fd152-2:angular`. In a round basis the charts of the broad inputs invert the angular labels
on the closed slices. They are therefore a transported chart of the record with comparison two, and
the fixed face charts of the broad inputs are the ones constructed from this transported chart.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold Topology Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional.FaceRecords

open Angular (Space Sphere planeAt)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.NormalData (Event Sign Ψ)
open Optical.NormalizedPhase (AngularBasis label)

variable {S d : ℝ} {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes} {k : RecordConstants} {I : Inputs P D hs S d z} (F : FaceRecords k I) {Λ a : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hm : (1 + 2 * √2) * z.m ≤ a) (hc : Compared I.toFramed Λ) {K h : ℝ}
    (hK : 9 * 2^6 ≤ K) (ht : a ≤ Lapse.provisionalThreshold Λ) (hh : h ≤ 1/1000)
    (hb : k.broad * z.η ≤ h) (hC : k.cap * z.η ≤ h) (σ : Sign) {θ : Sphere} (b : AngularBasis θ)

local notation "𝓠" => F.slabInputs ha hm hc hK ht hh hb hC

/-- On the closed slices the charts of the ray theorem are the charts of the angular labels. -/
theorem slab_chart {t : ℝ} (hS : t ∈ Icc 0 S) (q : FaceLabels) :
    ((𝓠).chart σ b).Φ t q = (F.angular.chart σ b).X (t,q) := by
  obtain ⟨-,f,g,hF,-⟩ := (𝓠).flow σ θ
  have h₁ := ((𝓠).chart_transport σ b hF hS).1 q
  have h₂ : (F.angular.chart σ b).inverse (t,((𝓠).chart σ b).Φ t q) = q := by
    rw [F.angular.chart_inverse σ b hS]
    exact (congrArg (label b).symm h₁).trans ((label b).symm_apply_apply q)
  have h₃ := (F.angular.chart σ b).slices.left t hS (((𝓠).chart σ b).Φ t q)
  rw [h₂] at h₃
  exact h₃.symm

/-- The charts of the ray theorem as a transported chart. -/
def rayChart : FaceChart I.transported σ θ where
  X q := ((𝓠).chart σ b).Φ q.1 q.2
  inverse := (F.angular.chart σ b).inverse
  slices := ⟨(F.angular.chart σ b).slices.smooth,(𝓠).chart_smooth σ b,
    fun t hS x => (F.slab_chart ha hm hc hK ht hh hb hC σ b hS _).trans
      ((F.angular.chart σ b).slices.left t hS x),
    fun t hS q => (congrArg (fun x => (F.angular.chart σ b).inverse (t,x))
      (F.slab_chart ha hm hc hK ht hh hb hC σ b hS q)).trans
        ((F.angular.chart σ b).slices.right t hS q)⟩
  level t hS q := (congrArg (fun x => I.transported.v σ (t,x) θ)
    (F.slab_chart ha hm hc hK ht hh hb hC σ b hS q)).trans ((F.angular.chart σ b).level t hS q)
  velocity q t hS := by
    have hv := (F.angular.chart σ b).velocity q t hS
    rw [← F.slab_chart ha hm hc hK ht hh hb hC σ b hS q] at hv
    exact hv.congr (fun r hr => F.slab_chart ha hm hc hK ht hh hb hC σ b hr q)
      (F.slab_chart ha hm hc hK ht hh hb hC σ b hS q)

theorem rayChart_comparison : (F.rayChart ha hm hc hK ht hh hb hC σ b).Comparison 2 :=
  FaceChart.comparison_congr (C := F.angular.chart σ b) (fun _ _ _ => rfl)
    (F.angular.chart_comparison σ b)

/-- The fixed face charts of the broad inputs are the ones of the transported chart. -/
theorem slab_fixed : (𝓠).chart σ b = I.fixedCharts hc ha hm ht
    (F.rayChart ha hm hc hK ht hh hb hC σ b) ((𝓠).chart σ b).Φ (fun _ => rfl)
      (F.rayChart_comparison ha hm hc hK ht hh hb hC σ b) one_le_two (𝓠).two_le := rfl

/-- The link of the broad charts with the transported chart on every level. -/
theorem slab_link (v : ℝ) :
    I.FaceLink hc ha hm (F.rayChart ha hm hc hK ht hh hb hC σ b) ((𝓠).chart σ b) v :=
  I.fixedCharts_link hc ha hm ht (F.rayChart ha hm hc hK ht hh hb hC σ b) _ (fun _ => rfl)
    (F.rayChart_comparison ha hm hc hK ht hh hb hC σ b) one_le_two (𝓠).two_le v

end Curvature.Strategy.Provisional.FaceRecords
