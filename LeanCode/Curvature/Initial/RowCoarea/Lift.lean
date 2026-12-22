import Curvature.Initial.RowFields.Basic
import Curvature.Initial.LeafAmplitude.Area

/-!
# Lifting a Cartesian patch to the embedded regular level

The cap area uses all C¹ local parametrizations with a linear
inverse projection. Their Cartesian regularity lifts to the
induced smooth manifold using any adapted slice at the image point.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Real ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowCoarea
open Angular (Sphere Space)
open Parabolic.Graph (Plane)
open StructuredSymbol (Pair)
open DiagonalCaps (Patch Geometry levelArea_unique)
open RowFields (regular)
local notation "I" => 𝓘(ℝ,Space)
local notation "J" => 𝓘(ℝ,Plane)
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

set_option maxHeartbeats 650000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

theorem lift {S : Set Space} (h : IsEmbeddedSlice (V := Space) ℝ Plane S)
    {f : Plane → S} {x : Plane} (hf : ContDiffAt ℝ 1 ((Subtype.val : S → Space) ∘ f) x) :
    letI := h.charted
    ContMDiffAt J J 1 f x := by
  letI := h.charted
  letI := h.manifold
  let A := (h.2 (f x) (f x).property).choose
  have hp : f x ∈ A.source := (h.2 (f x) (f x).property).choose_spec
  let χ := A.coordinates (f x)
  have hc : χ ∈ maximalAtlas J ∞ S :=
    subset_maximalAtlas (show χ ∈ atlas Plane S from ⟨A,f x,rfl⟩)
  have hg : ContMDiffAt J I 1 (A.chart ∘ (Subtype.val : S → Space) ∘ f) x :=
    ((contMDiffAt_of_mem_maximalAtlas A.smooth hp).of_le (by simp)).comp x hf.contMDiffAt
  have ht : ContMDiffAt J J 1 (χ ∘ f) x :=
    (A.project_smooth.contMDiff.contMDiffAt.of_le (by simp)).comp x hg
  have hi := (contMDiffAt_symm_of_mem_maximalAtlas hc (χ.map_source hp)).of_le
    (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω))
  refine (hi.comp x ht).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.eventually (A.chart.open_source.eventually_mem hp)] with y hy
  exact (χ.left_inv hy).symm

variable (P : Pair) (w : Sphere) (s : ℝ)
local notation "D" => Bounds.Regular.levels (regular P) w
local notation "L" => LocalLevels.level univ (fun x => P.G.u (x,w)) s
local notation "B" => LocalLevels.Data.embedded D s

def coordinates (A : Patch (P.G.phase w) s) :
    letI := (B).charted
    MetricCoordinates J L := by
  letI := (B).charted
  letI := (B).manifold
  refine {
    source := A.domain
    target := A.image
    toFun := A.chart
    invFun := fun x => A.coord x.val
    map_source' := fun _ hy => A.maps hy
    map_target' := A.maps_back
    left_inv' := fun _ hy => A.left _ hy
    right_inv' := fun _ hx => A.right _ hx
    source_borel := ?_
    source_unique := A.domain_open.uniqueDiffOn
    target_open := A.image_open
    parametrization := ?_
    coordinates := ?_ }
  · rw [← BorelSpace.measurable_eq (α := Plane)]
    exact A.domain_open.measurableSet
  · intro y hy
    exact (lift (B) (f := A.chart) (A.smooth.contDiffAt
      (A.domain_open.mem_nhds hy))).contMDiffWithinAt
  · exact (A.coord.contDiff.contMDiff.comp ((B).inclusion_smooth.of_le
      (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω)))).contMDiffOn

end Curvature.Initial.RowCoarea
