import Curvature.Parabolic.GraphCoefficients.Bilinear

/-!
# Pairing the graph normal with an ambient vector

Lemma 20.16(a), `st:parabolic:graph-identities`. Positivity of the
matrix suffices for the covector and unit-normal identities.
-/

open Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Graph
open RicciCoordinates (Mat form form_symm)
open Sobolev (axis)

theorem q_X (p : Plane) (i : Fin 2) : ⟪q p,X p i⟫ = 0 := by
  simp [q,X,point_inner,axis,EuclideanSpace.inner_single_right]

theorem q_vertical (p : Plane) : ⟪q p,axis (Fin.last 2)⟫ = 1 := by
  simp [q,axis,EuclideanSpace.inner_single_right]

variable {G : Mat 3} (hG : G.PosDef)
include hG

theorem form_N (p : Plane) (v : Ambient) :
    form G (N G p) v = (W G p)⁻¹ * ⟪q p,v⟫ := by
  rw [form_symm (Matrix.isHermitian_iff_isSymm.mp hG.isHermitian),form_inner,N,map_smul,
    ← euclideanOperator_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'),
    euclideanOperator_one,real_inner_smul_right,real_inner_comm]

theorem form_N_self (p : Plane) : form G (N G p) (N G p) = 1 := by
  rw [form_N hG,N,real_inner_smul_right,← form_inner,← W_sq hG]
  have hw := (W_pos hG p).ne'
  field_simp

theorem form_N_X (p : Plane) (i : Fin 2) : form G (N G p) (X p i) = 0 := by
  rw [form_N hG,q_X,mul_zero]

theorem form_N_vertical (p : Plane) : form G (N G p) (axis (Fin.last 2)) = (W G p)⁻¹ := by
  rw [form_N hG,q_vertical,mul_one]

end Curvature.Parabolic.Graph
