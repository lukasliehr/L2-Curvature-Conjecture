import Curvature.Graph.Intrinsic.Embedding.Labels
import Curvature.Graph.Intrinsic.Embedding.Calculus
import Curvature.Graph.Intrinsic.Embedding.Normal
import Curvature.Graph.Intrinsic.Embedding.Jets

/-!
# The wave frame along the graph

Transport the complete Lorentzian frame by the differential
of the product chart, followed by the differential of the flow.
The graph clock and the projected unit normal in the wave
coordinates agree pointwise.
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


def normalVector (h : Clock.Ordered X f) (d : Data (E := X) I Y) :=
  Curvature.normal A₄ d.metric h.theta

include hc hy in
theorem normal_orthogonal (a : I) (v : X) :
    let b := box a c
    let z := ((f (s,y)).val,c y)
    coefficients b d.metric z (vectorCoords b (normalVector h d) z)
      (lift (fderiv ℝ (read f s c) (c y)) v) = 0 := by
  intro b z
  obtain ⟨u,rfl⟩ := (differential hc hy).surjective v
  have he := orthogonal h d s y u
  rw [product_metric d s hc hy a,tangent_push h s hc hy] at he
  change coefficients b d.metric z (vectorCoords b (normalVector h d) (b (graph f s y))) _ = 0
  rw [vectorCoords_apply (box_atlas a hc) (source s hy a)]
  exact he

variable {G : MetricField} {Z : WaveMap} {V : Set Param} {O : Set Einstein.X}

include hc hy hs in
theorem wave_normal
    (a : I) (P : Chart.MetricPullbackOn Z (coefficients (box a c) d.metric) G V V O)
    (hz : ((f (s,y)).val,c y) ∈ V)
    (ht : G (Z ((f (s,y)).val,c y)) (timeVector Z ((f (s,y)).val,c y))
      (timeVector Z ((f (s,y)).val,c y)) < 0)
    (hp : (induced G Z ((f (s,y)).val,c y) (fderiv ℝ (read f s c) (c y))).PosDef) :
    let z := ((f (s,y)).val,c y)
    let e := differential (box_atlas a hc) (source (f := f) s hy a)
    fderiv ℝ Z z (e (N h d s y)) = Graph.normal G Z z (fderiv ℝ (read f s c) (c y)) := by
  intro z e
  apply normal_push P hz ht hp
  · have hh := unit h d hs s y
    rw [product_metric d s hc hy a] at hh
    exact hh
  · have hh : d.metric (graph f s y) (N h d s y) (timeField X _) < 0 := (future h d hs s y).2
    rw [product_metric d s hc hy a,time_push s hc hy] at hh
    exact hh
  · intro v
    have hh := normal_orthogonal h d s hc hy a v
    dsimp only at hh
    rw [show ((f (s,y)).val,c y) = box a c (graph f s y) by rfl,
      vectorCoords_apply (box_atlas a hc) (source s hy a)] at hh
    exact hh

include hc hy in
theorem wave_jet (a : I) (P : Chart.MetricPullbackOn Z (coefficients (box a c) d.metric) G V V O)
    (hz : ((f (s,y)).val,c y) ∈ V)
    (j : ℕ) (u : Fin (4+j) → TangentSpace A₄ (graph f s y)) :
    let z := ((f (s,y)).val,c y)
    let e := differential (box_atlas a hc) (source (f := f) s hy a)
    d.smooth.jet j (graph f s y) u =
      Chart.curvatureJet G j (Z z) (fun i => fderiv ℝ Z z (e (u i))) := by
  intro z e
  exact (jet_chart d.smooth (box_atlas a hc) (source s hy a) j u).trans
    (P.curvatureJet_map j hz (fun i => e (u i)))

end Curvature.Graph.Intrinsic
