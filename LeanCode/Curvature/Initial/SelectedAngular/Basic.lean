import Curvature.Initial.CutoffData.Phase
import Curvature.Initial.ForcedStrip
import Curvature.Initial.AngularChain
import Curvature.Initial.Bounds.Geometry

/-!
# Angular and spatial norms of the phase at fixed position
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SelectedAngular
open Angular (Sphere planeAt)
open ForcedStrip (Phase Types Direction Datum)
open Parabolic.Graph (Field Ambient Label Plane)
open CutoffData (R U Spatial)
open Continuity (times box)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

abbrev Seed := Ambient × Sphere → ℝ

/-- Only the angular argument moves. In particular the spatial
derivatives of this field never differentiate the graph labels. -/
def jet (V : Seed) (w : Sphere) (d : Direction w) (i : ℕ) (x : Ambient) :=
  iteratedDeriv i (fun t => V (x,d.arc t)) 0

def mixed (V : Seed) (w : Sphere) (x : Ambient) : Ambient →L[ℝ] (planeAt w →L[ℝ] ℝ) :=
  fderiv ℝ (Optical.angular V w) x

def hessian (V : Seed) (w : Sphere) (x : Ambient) :=
  AngularChain.H (fun z => V (x,z)) w

/-- Operator norm on the two round slots. -/
def secondSize (V : Seed) (w : Sphere) (x : Ambient) :=
  ⨆ v : planeAt w, ⨆ _ : ‖v‖ = 1, ⨆ e : planeAt w, ⨆ _ : ‖e‖ = 1, ‖hessian V w x v e‖ₑ

/-- Spatial and angular slots use unit vectors in their respective metrics. -/
def mixedSize (V : Seed) (w : Sphere) (x : Ambient) :=
  ⨆ v : Ambient, ⨆ _ : ‖v‖ = 1, ⨆ e : planeAt w, ⨆ _ : ‖e‖ = 1, ‖mixed V w x v e‖ₑ

structure ArcBounds (V : Seed) (w : Sphere) (x : Ambient) (M : ℝ) : Prop where
  value : |V (x,w)| ≤ M
  first : ∀ d : Direction w, |jet V w d 1 x| ≤ M
  second : ∀ d : Direction w, |jet V w d 2 x| ≤ M
  spatial : ‖Optical.Dx V w x‖ ≤ M
  mixed : ∀ d : Direction w, ‖fderiv ℝ (jet V w d 1) x‖ ≤ M

structure Pointwise (V : Seed) (w : Sphere) (x : Ambient) (M : ℝ) : Prop where
  value : |V (x,w)| ≤ M
  angular : ‖Optical.angular V w x‖ ≤ M
  second : ∀ v e : planeAt w, ‖v‖ = 1 → ‖e‖ = 1 → |hessian V w x v e| ≤ M
  spatial : ‖Optical.Dx V w x‖ ≤ M
  mixed : ∀ v : Ambient, ∀ e : planeAt w, ‖v‖ = 1 → ‖e‖ = 1 → |SelectedAngular.mixed V w x v e| ≤ M

def roundSize (V : Seed) (x : Ambient) :=
  (⨆ w, ‖V (x,w)‖ₑ) + (⨆ w, ‖Optical.angular V w x‖ₑ) + ⨆ w, secondSize V w x

def globalSize (V : Seed) :=
  (⨆ x, roundSize V x) + ⨆ x, ⨆ w, ‖Optical.Dx V w x‖ₑ + mixedSize V w x

end Curvature.Initial.SelectedAngular
