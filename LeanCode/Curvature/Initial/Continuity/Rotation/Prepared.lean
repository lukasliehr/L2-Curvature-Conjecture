import Curvature.Initial.Local.Rotation.Basic
import Curvature.Initial.Local.Data

/-!
# Orthogonal invariance of the preparation bound

Definition 45.1(A2) (`st:initial-cont:setting`). The component
maximum is taken in the original axes. The invariant quantity
used after changing axes is the Euclidean operator norm.
-/

open Matrix Set
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Continuity.Rotation

open Parabolic
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Mat field)
open Local (rotate iso iso_apply form_rotate rotate_positive rotate_smooth conjugate)

variable {Q : Mat 3} (hQ : Qᵀ * Q = 1) {g k : Field} {R : ℝ}

include hQ

theorem orthogonal_transpose : (Qᵀ)ᵀ * Qᵀ = 1 := by
  rw [transpose_transpose]
  exact mul_eq_one_comm.mp hQ

theorem data (h : Graph.Data R g k) : Graph.Data R (rotate Q g) (rotate Q k) where
  pos := h.pos
  metric := rotate_smooth Q h.metric
  tensor := rotate_smooth Q h.tensor
  positive := rotate_positive hQ h.positive
  symm := Local.rotate_symm h.symm Q
  exterior x hx := by
    obtain ⟨hg,hk⟩ := h.exterior (euclideanOperator Q x) (by rwa [Local.norm_map hQ])
    simp only [rotate,hg,hk,Matrix.mul_one,hQ,Matrix.mul_zero,Matrix.zero_mul,and_self]

theorem conjugate_norm (A : Mat 3) : ‖conjugate Q A‖ = ‖A‖ := by
  change ‖Qᵀ * A * Q‖ = _
  rw [frobenius_right _ hQ,frobenius_left _ (orthogonal_transpose hQ)]

theorem conjugate_diff (g : Field) (x : Ambient) :
    rotate Q g x - 1 = conjugate Q (g (euclideanOperator Q x) - 1) := by
  rw [map_sub]
  change _ = rotate Q g x - Qᵀ * 1 * Q
  rw [Matrix.mul_one,hQ]

theorem op_norm (A : Mat 3) : ‖euclideanOperator (conjugate Q A)‖ = ‖euclideanOperator A‖ := by
  have he (v : Ambient) :
      ‖euclideanOperator (conjugate Q A) v‖ = ‖euclideanOperator A (iso hQ v)‖ := by
    change ‖euclideanOperator (Qᵀ * A * Q) v‖ = _
    rw [euclideanOperator_mul,euclideanOperator_mul,Local.norm_map (orthogonal_transpose hQ)]
    rfl
  apply le_antisymm <;> apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) <;> intro v
  · rw [he]
    simpa only [LinearIsometryEquiv.norm_map] using (euclideanOperator A).le_opNorm (iso hQ v)
  obtain ⟨u,rfl⟩ := (iso hQ).surjective v
  rw [← he,LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.le_opNorm _ _

theorem deviation (g : Field) : Graph.deviation (rotate Q g) = Graph.deviation g := by
  simp only [Graph.deviation,conjugate_diff hQ,op_norm hQ]
  exact (iso hQ).surjective.iSup_comp (fun y => ‖euclideanOperator (g y - 1)‖)

theorem prepared (h : Local.Prepared R g k) :
    Local.Prepared R (rotate Q g) (rotate Q k) :=
  ⟨data hQ h.toData,(deviation hQ g).trans_le h.small⟩

end Curvature.Initial.Continuity.Rotation
