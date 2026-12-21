import Curvature.Initial.Continuity.Flat.Agreement
import Curvature.Initial.Continuity.Rotation.Prepared

/-!
# The affine graph in every orthogonal chart

For the zero-size case of `st:PI-regx:forced-strip:theorem`, the
normalized fields are Euclidean everywhere. The equation for the
affine height then holds at every label with no cutoff on time.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Strip.Flat
open Parabolic
open Parabolic.Graph (Field Ambient Label Plane Φ metric slope weight rhs hessian)
open RicciCoordinates (Mat grad)
open Sobolev (axis)
open Local (rotate)

def I : Field := fun _ => 1
def O : Field := fun _ => 0

theorem prepared : Local.Prepared 1 I O := by
  refine ⟨⟨one_pos,contDiff_const,contDiff_const,fun _ => Matrix.PosDef.one,
    fun _ => Matrix.isSymm_zero,fun _ _ => ⟨rfl,rfl⟩⟩,ciSup_le fun x => ?_⟩
  refine (opNorm_le_frobenius _).trans ?_
  rw [I,sub_self,norm_zero]
  exact Continuation.ε₀_pos.le

variable {Q : Mat 3}

theorem rotate_I (hQ : Qᵀ * Q = 1) : rotate Q I = I := by
  funext x
  simp only [rotate,I,Matrix.mul_one,hQ]

theorem rotate_O (Q : Mat 3) : rotate Q O = O := by
  funext x
  simp only [rotate,O,Matrix.mul_zero,Matrix.zero_mul]

theorem rotated (hQ : Qᵀ * Q = 1) : Local.Prepared 1 (rotate Q I) (rotate Q O) :=
  Continuity.Rotation.prepared hQ prepared

theorem grad_zero (x : Ambient) : grad I x = 0 := by
  funext i
  change fderiv ℝ (fun _ : Ambient => (1 : Mat 3)) x (RicciCoordinates.axis i) = 0
  rw [fderiv_const_apply,_root_.zero_apply]

theorem slope_zero (w : Label) : Graph.slope Prod.fst w = 0 :=
  Continuity.Flat.slope_zero (s := w.1) (f := Prod.fst) (fun _ => rfl) w.2

theorem hessian_zero (w : Label) : hessian Prod.fst w = 0 :=
  Continuity.Flat.hessian_zero (s := w.1) (f := Prod.fst) (fun _ => rfl) w.2

theorem metric_one (w : Label) : metric I Prod.fst w = 1 := by
  rw [metric,I,slope_zero,Graph.Coefficient.gamma_one]
  ext i j
  simp [Graph.Coefficient.square]

theorem normal_axis (w : Label) : Graph.normal I Prod.fst w = axis (Fin.last 2) := by
  rw [Graph.normal,I,slope_zero,Graph.N,Graph.Coefficient.W_one]
  simp [Graph.q,euclideanOperator_one,Graph.Coefficient.point_last]

theorem weight_one (w : Label) : weight I Prod.fst w = 1 := by
  rw [weight,I,slope_zero,Graph.Coefficient.W_one]
  simp

theorem lapse_one (w : Label) : Continuity.a I Prod.fst (fun _ => 1) w = 1 := by
  rw [Continuity.a,weight_one,div_one]

theorem christ_zero (w : Label) (u v : Ambient) :
    Continuity.christ I Prod.fst w u v = 0 := by
  rw [Continuity.christ,grad_zero]
  ext i
  simp [Graph.connection,RicciCoordinates.G,RicciCoordinates.L]

theorem C_zero (w : Label) :
    Graph.C (I (Φ Prod.fst w)) (grad I (Φ Prod.fst w)) (Graph.slope Prod.fst w) = 0 := by
  ext i j
  change inner ℝ _ (Continuity.christ I Prod.fst w _ _) = (0 : ℝ)
  rw [christ_zero,inner_zero_right]

theorem rhs_one (w : Label) : rhs I O Prod.fst w = 1 := by
  rw [rhs,hessian_zero,Graph.source,grad_zero,I,O,slope_zero,Graph.Coefficient.B_one]
  simp [Graph.trace]

end Curvature.Initial.Strip.Flat
