import Curvature.Parabolic.GraphSetting.Metric
import Curvature.Optical.Background.Partials
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Graph fields on an arbitrary family of horizontal planes

The first slot of the Hessian differentiates the second slot.
Both are actual derivatives on the entire spatial slice, even
for an included endpoint of a time interval.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Graph

open RicciCoordinates (Mat form grad)
open Sobolev (axis)

abbrev Label := ℝ × Plane

def strip (J : Set ℝ) : Set Label := J ×ˢ univ

def spatial {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : Fin 2) (f : Label → V) (w : Label) : V :=
  lineDeriv ℝ (fun y => f (w.1,y)) w.2 (axis i)

def slope (f : Label → ℝ) (w : Label) : Plane :=
  WithLp.toLp 2 fun i => spatial i f w

def hessian (f : Label → ℝ) (w : Label) : Mat 2 :=
  Matrix.of fun i j => spatial i (spatial j f) w

def Φ (f : Label → ℝ) (w : Label) := point w.2 (f w)

def metric (g : Field) (f : Label → ℝ) (w : Label) :=
  gamma (g (Φ f w)) (slope f w)

def weight (g : Field) (f : Label → ℝ) (w : Label) :=
  W (g (Φ f w)) (slope f w)

def normal (g : Field) (f : Label → ℝ) (w : Label) :=
  N (g (Φ f w)) (slope f w)

def nabla (g : Field) (f : Label → ℝ) (i : Fin 2) (V : Label → Ambient) (w : Label) :=
  spatial i V w + connection (g (Φ f w)) (grad g (Φ f w)) (X (slope f w) i) (V w)

def theta (g : Field) (f : Label → ℝ) (w : Label) : Mat 2 :=
  Matrix.of fun i j => form (g (Φ f w)) (nabla g f i (normal g f) w) (X (slope f w) j)

def mean (g : Field) (f : Label → ℝ) (w : Label) :=
  trace (metric g f w) (theta g f w)

def source (g k : Field) (f : Label → ℝ) (w : Label) :=
  B (g (Φ f w)) (grad g (Φ f w)) (k (Φ f w)) (slope f w)

def rhs (g k : Field) (f : Label → ℝ) (w : Label) :=
  trace (metric g f w) (hessian f w) + source g k f w

structure SpatialRegular (J : Set ℝ) (f : Label → ℝ) : Prop where
  continuous : ContinuousOn f (strip J)
  first : ∀ i (w : Label), w ∈ strip J →
    HasLineDerivAt ℝ (fun y => f (w.1,y)) (spatial i f w) w.2 (axis i)
  first_continuous : ∀ i, ContinuousOn (spatial i f) (strip J)
  second : ∀ i j (w : Label), w ∈ strip J →
    HasLineDerivAt ℝ (fun y => spatial j f (w.1,y)) (hessian f w i j) w.2 (axis i)
  second_continuous : ∀ i j, ContinuousOn (fun w => hessian f w i j) (strip J)

variable {J : Set ℝ} {f : Label → ℝ} {t : ℝ}

theorem slice_continuous {V : Type*} [TopologicalSpace V] {v : Label → V}
    (hv : ContinuousOn v (strip J)) (ht : t ∈ J) : Continuous (fun y => v (t,y)) :=
  continuousOn_univ.mp
    (hv.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht,hx⟩)

namespace SpatialRegular

variable (h : SpatialRegular J f)

include h

theorem contDiff_slice (ht : t ∈ J) : ContDiff ℝ 1 (fun y => f (t,y)) :=
  contDiffOn_univ.mp (Optical.coordinate_partials
    (f := fun y => f (t,y)) (A := fun i y => spatial i f (t,y)) isOpen_univ
    (fun i => (slice_continuous (h.first_continuous i) ht).continuousOn)
    (fun i y hy => h.first i (t,y) ⟨ht,hy⟩)).1

theorem contDiff_partial (ht : t ∈ J) (j : Fin 2) :
    ContDiff ℝ 1 (fun y => spatial j f (t,y)) :=
  contDiffOn_univ.mp (Optical.coordinate_partials
    (f := fun y => spatial j f (t,y)) (A := fun i y => hessian f (t,y) i j) isOpen_univ
    (fun i => (slice_continuous (h.second_continuous i j) ht).continuousOn)
    (fun i y hy => h.second i j (t,y) ⟨ht,hy⟩)).1

theorem contDiff_slope (ht : t ∈ J) : ContDiff ℝ 1 (fun y => slope f (t,y)) :=
  (contDiff_piLp 2).mpr fun j => h.contDiff_partial ht j

theorem slope_apply (ht : t ∈ J) (y : Plane) (i : Fin 2) :
    slope f (t,y) i = fderiv ℝ (fun x => f (t,x)) y (axis i) :=
  ((h.contDiff_slice ht).differentiable one_ne_zero y).lineDeriv_eq_fderiv

theorem graph_derivative (ht : t ∈ J) (y : Plane) (i : Fin 2) :
    HasLineDerivAt ℝ (fun x => Φ f (t,x)) (X (slope f (t,y)) i) y (axis i) := by
  have hh := (pointMap.hasFDerivAt.comp y ((hasFDerivAt_id _).prodMk
    ((h.contDiff_slice ht).differentiable one_ne_zero y).hasFDerivAt)).hasLineDerivAt (axis i)
  rw [X,h.slope_apply ht]
  exact hh

theorem spatial_Φ (ht : t ∈ J) (y : Plane) (i : Fin 2) :
    spatial i (Φ f) (t,y) = X (slope f (t,y)) i :=
  (h.graph_derivative ht y i).lineDeriv

end SpatialRegular
end Curvature.Parabolic.Graph
