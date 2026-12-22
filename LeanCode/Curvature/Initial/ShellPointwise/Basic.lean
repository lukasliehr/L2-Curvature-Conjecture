import Curvature.Initial.ShellOuter.Basic
import Curvature.Initial.SelectedCartesian.Arrays
import Curvature.Initial.Bounds.Area

/-!
# Exterior pointwise and leaf quantities

For Lemma 66.7 (`st:fd089-2:selected-graphs`), use the same
definitions in either metric. The angular Hessians use the
round square sums of the actual Cartesian components.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ShellPointwise
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open Inversion (Seed)
open CapArea (frame)
open SelectedCartesian (da dN core core_open mem_outer)
open Bounds (GraphData Regular)
open RicciCoordinates (Mat form)
open Sobolev (axis classicalGradient)
open ShellOuter (Control)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


variable {C η : ℝ} {g k : Field} {u : Seed} {r : Regular g u}
    {w : Sphere} {x : Ambient}

def gradLength (r : Regular g u) (f : Ambient → ℝ) (x : Ambient) :=
  r.cartesian.length x (r.cartesian.grad f x)

def dPa (r : Regular g u) (w : Sphere) :=
  Bounds.tangentialLength r w (fun i y => da r w y i)

def ddN (r : Regular g u) (w : Sphere) (x : Ambient) :=
  Bounds.length (frame w) (Bounds.jets (fun z => r.N z x - z.val) 2 w)

def hessian (r : Regular g u) (w : Sphere) (x : Ambient) :=
  Bounds.length (frame w) (Bounds.jets (fun z => r.N z x) 2 w)

def errors (r : Regular g u) (w : Sphere) (x : Ambient) :=
  |r.a w x - 1| + ‖da r w x‖ + ‖r.N w x - w.val‖ + ‖dN r w x‖ + ddN r w x

def area (d : GraphData g u) (w : Sphere) (s : ℝ) :=
  EntireGraph.area (d.coords w).Q g ((d.coords w).slice s)

def trace (d : GraphData g u) (w : Sphere) (f : Ambient → ℝ) (Ω : Set Ambient) :=
  ⨆ s : ℝ, eLpNorm f 2 ((area d w s).restrict Ω)

theorem mem_region (hx : x ∈ coreᶜ) : x ∈ Cap.Outer.region := by
  have he := mem_outer.mp hx
  change 11/16 ≤ ‖x‖
  linarith

end Curvature.Initial.ShellPointwise
