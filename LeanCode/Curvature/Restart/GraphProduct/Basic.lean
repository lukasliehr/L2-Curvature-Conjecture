import Curvature.Graph.Clock
import Curvature.Harmonic.CompactBalls
import Curvature.Geometry.Intrinsic

/-!
# Graph products with bounds

Definition `st:fd205-2:graph-product`. Use the original zero-shift
product with an independent parameter interval for the graphs.
The height takes values in the open time interval. The bound on
the spatial covector is expressed by its action on all vectors,
using the induced quadratic form.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Real Curvature.NormalFoliation
noncomputable section

namespace Curvature.Restart
open Harmonic (X)
open NormalFoliation (Data)
open Graph
open Graph.Clock (speed slope graphMap Ordered Spacelike spatialGradient)
local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,ℝ × X)
local notation "R" => 𝓘(ℝ,ℝ)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    {J I : Opens ℝ}

/-- The induced form in the original labels. -/
def GraphProduct.γ (d : Data (E := X) I Y) (f : J × Y → I) (s : J) :=
  inducedField S A (fun x => (f (s,x),x)) d.metric

structure GraphProduct [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    (g₀ : BilinearField S Y) (d : Data (E := X) I Y)
    (f : J × Y → I) (a C l U : ℝ) : Prop where
  metric : IsRiemannian S g₀
  complete : metric.LengthComplete
  positive : 0 < a
  one : 1 ≤ C
  time : (I : Set ℝ) = Ioo (-a) a
  zero : (0:ℝ) ∈ J
  vacuum : d.smooth.Vacuum
  initial : d.h 0 = g₀
  lapse : ∀ q, d.lapseValue q ∈ Icc C⁻¹ C
  comparison : ∀ t : I, ∀ x, ∀ v : TangentSpace S x,
    Real.exp (-(C*a)) * g₀ x v v ≤ d.h t x v v ∧
    d.h t x v v ≤ Real.exp (C*a) * g₀ x v v
  ordered : Ordered X f
  origin : ∀ s : J, s.val = 0 → ∀ y, (f (s,y)).val = 0
  lower : 0 < l
  speed : ∀ q, Clock.speed X f q ∈ Icc l U
  temporal : ∀ q, clockSquare A d.metric ordered.theta (graphMap f q) < 0
  small : ∀ q : J × Y, ∀ v : TangentSpace S q.2,
    d.lapseValue (graphMap f q)^2 * Clock.slope X f q v ^ 2 ≤
      GraphProduct.γ d f q.1 q.2 v v / 4

namespace GraphProduct

variable {g₀ : BilinearField S Y} {d : Data (E := X) I Y} {f : J × Y → I}
    {a C l U : ℝ} (h : GraphProduct g₀ d f a C l U)

include h

theorem limits : l ≤ U := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  have hh := h.speed (⟨0,h.zero⟩,y)
  exact hh.1.trans hh.2

theorem slice_metric (q : J × Y) (v : TangentSpace S q.2) :
    γ d f q.1 q.2 v v = d.h (f q) q.2 v v -
      d.lapseValue (graphMap f q)^2 * Clock.slope X f q v ^ 2 :=
  h.ordered.slice_metric d q v

theorem spacelike : Spacelike d f := by
  intro s y v hv
  have he := h.slice_metric (s,y) v
  have hh := h.small (s,y) v
  have hp := (d.riemannian (f (s,y)) (f (s,y)).property).positive y v hv
  change 0 < γ d f s y v v
  linarith

theorem past (p : I × Y) (hp : p ∈ range (graphMap f)) :
    clockSquare A d.metric h.ordered.theta p < 0 ∧
      d.orientation.future p (-Curvature.gradient A d.metric h.ordered.theta p) :=
  ⟨(h.ordered.past d h.spacelike p hp).1,(h.ordered.past d h.spacelike p hp).2.2⟩

end GraphProduct
end Curvature.Restart
