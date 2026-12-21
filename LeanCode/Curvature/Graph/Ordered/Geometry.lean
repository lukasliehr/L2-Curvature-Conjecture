import Curvature.Graph.Ordered.Geometry.First
import Curvature.Graph.Ordered.Geometry.Chart
import Curvature.Graph.FirstJets

/-!
# Geometry of the ordered graph rectangle

For `st:a15-graph:ordered`, evaluate the graph and its covector
in the fixed labels. The lapse estimate uses the dual of the
induced metric. Positivity on the working cover gives intrinsic
spacelikeness throughout the product.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Ordered

open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Weighted.Elliptic (JacobiData)
open FirstJets (Ch Ch_pos slope)
open Labels (read working extended)
open SmoothMap (rep)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}

open scoped Curvature.NormalFoliation
open FirstJets (graphForm baseMetric ν)
local notation "A" => 𝓘(ℝ,ℝ × X)
variable [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y] [NoncompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {ι : Type*} {b : ℕ → ℝ} {P : Input L ι Λ M b} {Z : Plan L Λ M}
    (O : Output Z P) (α : ι) (D : JacobiData Y)
    (he : D.endChart = Z.E.Φ) (hr : D.core.R₀ = Z.params.R)
    {δ : ℝ} (hd : δ ∈ Ico (-1/2:ℝ) 0)
    (d : D.Member (P.metric α) (P.k α)) (hc : Z.E.Controlled (P.g α) Z.c.C)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

variable {s ρs : ℝ} {u : D.core.XSpace δ} {q : Y → Z.params.interval}
    (hz : Rectangle.pair s u ∈ Rectangle.openSet _ (T Z/4) (radius Z D hd ρs))

include hz in
theorem label_geometry (i : Strip.Index Z) {x : X} (hx : x ∈ extended Z.selection i) :
    let f := fun y => s + read Z.selection i (rep D hd d u) y
    let z := (f x,x)
    let p := fderiv ℝ f x
    let n := ν O α i z
    let γ := graphForm (baseMetric O α i z) n p
    (∀ v, v ≠ 0 → 0 < γ v v) ∧ γ.IsInvertible ∧ n * √(p (γ.inverse p)) ≤ 1/2 := by
  intro f z p n γ
  have hh := first_jet Z D hd d (Z.atlas P α).1 hz i hx
  have hb := FirstJets.product_bounds O α i hh.1 hx
  have h := hh.2.2.1.le
  exact ⟨fun _ hv => induced_pos hb h hv,induced_invertible hb h,dual_estimate hb h⟩

theorem graph_smooth {q : Y → Z.params.interval}
    (hf : ∀ y, (q y).val = s + rep D hd d u y) :
    ContMDiff I 𝓘(ℝ,ℝ) 1 (fun y => (q y).val) := by
  rw [funext hf]
  exact contMDiff_const.add (SmoothMap.rep_smooth D hd d u)

include hz in
theorem graph_spacelike (hf : ∀ y, (q y).val = s + rep D hd d u y)
    (y : Y) (v : TangentSpace I y) (hv : v ≠ 0) :
    0 < inducedField I A (fun x => (q x,x)) (O.charts α).d.metric y v v := by
  obtain ⟨i,hi,hx⟩ := mem_iUnion.mp ((Labels.cover Z.selection).symm.subset (mem_univ y))
  let c := Labels.label Z.selection i
  have hy : y ∈ c.source := hi
  have hh : c y ∈ extended Z.selection i := Labels.working_sub _ i hx
  have hc := Labels.label_atlas Z.selection i
  let f := fun x => s + read Z.selection i (rep D hd d u) x
  have he : f = (fun x => (q x).val) ∘ c.symm := funext fun _ => (hf _).symm
  have ht : (q y).val = f (c y) := by rw [he,Function.comp_apply,c.left_inv hy]
  have hw := (label_geometry O α D hd d hz i hh).1 (Atlas.differential hc hi v)
    ((Atlas.differential hc hi).map_ne_zero_iff.mpr hv)
  rw [graph_metric_chart (O.charts α).d (graph_smooth α D hd d hf) hc hi,ht,← he]
  exact hw

end Curvature.Graph.Ordered
