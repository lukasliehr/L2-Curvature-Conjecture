import Curvature.Restart.Selected.Parameters
import Curvature.Restart.GraphProduct.Metric

/-!
# The spatial derivative on selected slices

For `st:fd205-2:selected` the real height on the selected
parameter interval is the same function of the labels. Compare
its differential and the spatial metric on the same chart.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Real Curvature.NormalFoliation
open scoped Curvature.Weighted.Elliptic Curvature.Graph.Ordered.Banach
noncomputable section

namespace Curvature.Restart.Selected
open Graph
open Graph.Ordered (Parameters Solution)
open Graph.SmoothMap (rep)
open Graph.Clock (graphMap)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "R₁" => 𝓘(ℝ,ℝ)
universe u v
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {ι : Type u} {B : ℕ → ℝ} {P : Input L ι Λ M B} {Z : Plan L Λ M}
    {p : Parameters Z} {O : Output Z P} {α : ι} (s : Solution p O α)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

open FirstJets (ν baseMetric)
variable (t : interval.{u,v} p B) (i : Strip.Index Z)

def read (x : X) := (f s (t,(Labels.label Z.selection i).symm x)).val

theorem read_eq : read s t i = fun x =>
    t.val + Labels.read Z.selection i (rep p.D p.range s.d (s.data.branch t)) x := rfl

theorem slope_apply {y : Y} (hy : y ∈ (Labels.label Z.selection i).source) (v : TangentSpace S y) :
    let c := Labels.label Z.selection i
    let L := Atlas.differential (Labels.label_atlas Z.selection i) hy
    fderiv ℝ (read s t i) (c y) (L v) = Clock.slope X (f s) (t,y) v := by
  let G := fun x => (f s (t,x)).val
  have hh : ContMDiff S R₁ 1 G :=
    ((ordered s).height_smooth.comp (NormalFoliation.leaf_smooth t)).of_le (by simp)
  have he := mfderiv_comp_apply y ((ordered s).height_smooth.mdifferentiable (by simp) (t,y))
    ((NormalFoliation.leaf_smooth (E := X) t).mdifferentiable (by simp) y) v
  rw [NormalFoliation.leaf_deriv] at he
  exact (Ordered.slope_apply hh (Labels.label_atlas Z.selection i) hy v).trans he

theorem spatial_apply {y : Y} (hy : y ∈ (Labels.label Z.selection i).source) (v : TangentSpace S y) :
    let c := Labels.label Z.selection i
    let L := Atlas.differential (Labels.label_atlas Z.selection i) hy
    baseMetric O α i ((f s (t,y)).val,c y) (L v) (L v) =
      (O.charts α).d.h (f s (t,y)) y v v := by
  intro c L
  exact (Atlas.coefficients_apply (Labels.label_atlas Z.selection i) hy _ (L v) (L v)).trans
    (by rw [show (Atlas.differential _ _).symm (L v) = v from L.symm_apply_apply _])

theorem small (q : interval.{u,v} p B × Y) (v : TangentSpace S q.2) :
    let d := (O.charts α).d
    d.lapseValue (graphMap (f s) q)^2 * Clock.slope X (f s) q v ^ 2 ≤
      GraphProduct.γ d (f s) q.1 q.2 v v / 4 := by
  obtain ⟨t,y⟩ := q
  intro d
  obtain ⟨j,hj,hx⟩ := mem_iUnion.mp ((Labels.cover Z.selection).symm.subset (mem_univ y))
  let c := Labels.label Z.selection j
  let z := ((f s (t,y)).val,c y)
  let L := Atlas.differential (Labels.label_atlas Z.selection j) hj
  have h : c y ∈ Labels.extended Z.selection j := Labels.working_sub _ j hx
  have hb := FirstJets.product_bounds O α j (in_strip s t y) h
  have hp : ‖fderiv ℝ (read s t j) (c y)‖ ≤ (3 * FirstJets.Ch Z.c.C Z.c.a)⁻¹ :=
    (Ordered.first_jet Z p.D p.range s.d (Z.atlas P α).1
      (s.data.branch_inside_aG (time t)) j h).2.2.1.le
  have hν : ν O α j z = d.lapseValue (graphMap (f s) (t,y)) :=
    congrArg (fun w => d.n ((f s (t,y)).val,w)) (c.left_inv hj)
  have h₀ : ν O α j z ^ 2 * (fderiv ℝ (read s t j) (c y) (L v)) ^ 2 ≤
      baseMetric O α j z (L v) (L v) / 9 := Ordered.loss_ninth hb hp (L v)
  have hh := spatial_apply s t j hj v
  have hv := slope_apply s t j hj v
  rw [hν,hv,hh] at h₀
  have he := (ordered s).slice_metric d (t,y) v
  change _ ≤ inducedField S A₄ (fun x => (f s (t,x),x)) d.metric y v v / 4
  rw [he]
  linarith [mul_nonneg (sq_nonneg (d.lapseValue (graphMap (f s) (t,y))))
    (sq_nonneg (Clock.slope X (f s) (t,y) v))]

end Curvature.Restart.Selected
