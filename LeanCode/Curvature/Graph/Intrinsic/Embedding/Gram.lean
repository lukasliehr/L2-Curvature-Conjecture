import Curvature.Graph.Intrinsic.Embedding.Labels
import Curvature.Graph.FirstJets.Pointwise
import Curvature.Harmonic.Laplacian

/-!
# Gram matrices in the original labels

The matrix used to compute area density is in the label
coordinates even when the ambient components are in a wave chart.
-/

open Set Filter IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Curvature.NormalFoliation
noncomputable section

namespace Curvature.Graph.Intrinsic
open Harmonic (X)
open NormalFoliation (Data)
open NormalFoliation.Data (timeField)

local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)
local notation "b₀" => Initial.basis
local notation "R₁" => 𝓘(ℝ,ℝ)

section Chart
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y]
    {J I : Opens ℝ} {f : J × Y → I} (h : Clock.Ordered X f)
    (d : Data (E := X) I Y) (hs : Clock.Spacelike d f) (s : J)
    {c : OpenPartialHomeomorph Y X} {y : Y} (hc : c ∈ maximalAtlas S ∞ Y)
    (hy : y ∈ c.source)

open Atlas
open NormalFoliation (box box_source box_atlas)
open Sobolev (axis)
open Jacobi (lift row)


include h hc hy in
theorem gram_pull {G : MetricField} {Z : WaveMap} {V : Set Param} {O : Set Einstein.X}
    (a : I) (P : Chart.MetricPullbackOn Z (coefficients (box a c) d.metric) G V V O)
    (hz : ((f (s,y)).val,c y) ∈ V) :
    Harmonic.metricMatrix c (inducedField S A₄ (graph f s) d.metric) (c y) =
      induced G Z ((f (s,y)).val,c y) (fderiv ℝ (read f s c) (c y)) := by
  rw [← Harmonic.gram_metricMatrix,Jacobi.induced_eq P hz]
  ext i j
  rw [Chart.gram_apply,Chart.gram_apply,coefficients_apply hc hy,inducedField_apply,
    product_metric d s hc hy a]
  simp only [tangent_push h s hc hy,ContinuousLinearEquiv.apply_symm_apply]
  rfl

end Chart

section Strip

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y]
    [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {n : ℕ} {L : WaveAtlas.Layout Y r R n}
    {A : Type*} {B : ℕ → ℝ} {P : WaveAtlas.Input L A Λ M B}
    {Z : WaveAtlas.Construction.Plan L Λ M}
    (O : WaveAtlas.Construction.Output Z P) (α : A) (i : Strip.Index Z)
    {J : Opens ℝ} {f : J × Y → Z.params.interval} (h : Clock.Ordered X f)
    (s : J) {y : Y}


open Labels (label extended)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000


include h in
theorem gram_eq (hy : y ∈ (label Z.selection i).source)
    (ht : (f (s,y)).val ∈ Strip.times Z) (hx : label Z.selection i y ∈ extended Z.selection i) :
    let c := label Z.selection i
    Harmonic.metricMatrix c (inducedField S A₄ (graph f s) (O.collar α).d.metric) (c y) =
      induced (Strip.metric O α i) (Strip.path O α i) ((f (s,y)).val,c y)
        (fderiv ℝ (read f s c) (c y)) :=
  gram_pull h (O.collar α).d s (Labels.label_atlas Z.selection i) hy Z.params.origin
    (FirstJets.pullback O α i) (FirstJets.mem_domain i ht hx)

end Strip
end Curvature.Graph.Intrinsic
