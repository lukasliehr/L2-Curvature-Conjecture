import Curvature.Graph.ExactH
import Curvature.WaveAtlas.Collar
import Curvature.Geometry.LapseEquation

/-!
# Graph jets in zero-shift product labels

For `st:graph-a:jacobi` keep the label slope and Hessian while pushing
the first and second jets through the actual ambient chart. The
Christoffel transformation law absorbs both derivatives of Z.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.Graph.Jacobi

open Sobolev (axis)
open NormalFoliation (time space k sliceGamma)
open RicciCoordinates (Mat)
local notation "b₀" => Initial.basis
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,Param)


abbrev Variables := ℝ × Slope × Hess

def evaluation (G : MetricField) (Z : WaveMap) (x : X) (j : Variables) :=
  jetMean G Z (j.1,x) j.2.1 j.2.2

def linear (g : X → Mat 3) (x : X) (V d : ℝ) (p : Slope) (Q : Hess) :=
  V*d - ∑ i, ∑ j, (g x)⁻¹ i j *
    (Q (axis i) (axis j) - ∑ l, RicciCoordinates.Γ g l i j x * p (axis l))

def lift (p : Slope) : X →L[ℝ] Param := p.prod (ContinuousLinearMap.id ℝ X)
def row (p : Slope) : Param →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ X - p.comp (ContinuousLinearMap.snd ℝ ℝ X)

theorem lift_apply (p : Slope) (v : X) : lift p v = (p v,v) := rfl
theorem lift_split (p : Slope) (v : X) : lift p v = space v + p v • time X := by
  simp [lift_apply,space,time,Prod.mk_add_mk,Prod.smul_mk]

theorem row_apply (p : Slope) (v : Param) : row p v = v.1 - p v.2 := rfl

theorem row_time (p : Slope) : row p (time X) = 1 := by simp [row_apply,time]

theorem push_tangent (Z : WaveMap) (z : Param) (p : Slope) (i : Fin 3) :
    fderiv ℝ Z z (lift p (axis i)) = tangent Z z p i := by
  rw [lift_split,map_add,map_smul]
  rfl

def inducedForm (F : Param → Chart.Form Param) (z : Param) (p : Slope) : Chart.Form X :=
  ((lift p).precomp ℝ).comp ((F z).comp (lift p))

def secondIn (F : Param → Chart.Form Param) (z : Param) (p : Slope) (Q : Hess) : Hess :=
  let γ := Chart.christoffel F z
  Q + ((ContinuousLinearMap.compL ℝ X Param ℝ (row p)).comp
    (((lift p).precomp Param).comp (γ.comp (lift p))))

theorem secondIn_apply (F : Param → Chart.Form Param) (z : Param) (p : Slope) (Q : Hess)
    (u v : X) : secondIn F z p Q u v =
      Q u v + row p (Chart.christoffel F z (lift p u) (lift p v)) := rfl

def multiplier (G : MetricField) (Z : WaveMap) (z : Param) (p : Slope) :=
  G (Z z) (normal G Z z p) (timeVector Z z)

def spatialTerm (h : Param → Chart.Form X) (z : Param) (p : Slope) (Q : Hess) :=
  ∑ i, ∑ j, (Chart.gram (h z) b₀)⁻¹ i j *
    (Q (axis i) (axis j) - p (sliceGamma h z (axis i) (axis j)))

def contraction (F : Param → Chart.Form Param) (z : Param) (p : Slope) (Q : Hess) :=
  ∑ i, ∑ j, (Chart.gram (inducedForm F z p) b₀)⁻¹ i j *
    secondIn F z p Q (axis i) (axis j)

variable {G : MetricField} {Z : WaveMap} {F : Param → Chart.Form Param}
    {O : Set Einstein.X} {V W : Set Param} {n : Param → ℝ} {h : Param → Chart.Form X}
    {z : Param} {x : X} {p : Slope} {H : Hess}
    (P : Chart.MetricPullbackOn Z F G V V O) (B : NormalFoliation.Block W n h F)

include P

omit P in
theorem basis_axis (i : Fin 3) : b₀ i = axis i := by simp [Initial.basis,axis]

theorem induced_eq (hz : z ∈ V) (p : Slope) :
    induced G Z z p = Chart.gram (inducedForm F z p) b₀ := by
  ext i j
  rw [Chart.gram_apply,basis_axis,basis_axis]
  change G (Z z) (tangent Z z p i) (tangent Z z p j) =
    F z (lift p (axis i)) (lift p (axis j))
  rw [P.metric z hz,push_tangent,push_tangent]

theorem push_second (hz : z ∈ V) (p : Slope) (Q : Hess) (i j : Fin 3) :
    fderiv ℝ Z z (Q (axis i) (axis j) • time X +
        Chart.christoffel F z (lift p (axis i)) (lift p (axis j))) =
      secondJet G Z z p Q i j := by
  rw [map_add,map_smul,P.christoffel_map hz,push_tangent,push_tangent,secondJet]
  have he := P.hessian_symm hz (space (axis i)) (time X)
  simp only [lift_split,map_add,add_apply,map_smul,smul_apply,he]
  simp only [timeVector,time,space]
  module

end Curvature.Graph.Jacobi
