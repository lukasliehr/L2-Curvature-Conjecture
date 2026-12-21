import Curvature.Initial.ForcedStrip.Geometry.Basic

/-!
# Projection and raising an index of the second form

Definition 49.5(S3), `st:initial-angular:setting`. The shape operator
raises the second slot using the ambient metric. The derivative in
the normal direction of a scalar is its within differential applied
to the normal.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Phase
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form form_symm)

variable (F : Phase) {g : Field} (hg : ∀ x, (g x).PosDef) (w : Sphere)
    (x u v : Ambient)
include hg

theorem projection_adjoint :
    form (g x) (F.projection g w x u) v = form (g x) u (F.projection g w x v) := by
  have hs := Matrix.isHermitian_iff_isSymm.mp (hg x).isHermitian
  rw [projection,projection,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,
    map_sub,map_smul,smul_eq_mul,form_symm hs (F.N g w x) v,mul_comm]

theorem shape_pair :
    form (g x) (F.shape g w x u) v = F.theta g w x u v :=
  F.projection_adjoint hg w x _ v

theorem scalar_musical (φ : Ambient → ℝ) :
    form (g x) (F.gradScalar g w φ x) v = fderivWithin ℝ φ (F.S w) x v := by
  rw [gradScalar,(RicciCoordinates.form_invertible (hg x).det_pos.ne').self_apply_inverse]

theorem nScalar_eq (φ : Ambient → ℝ) :
    F.nScalar g w φ x = fderivWithin ℝ φ (F.S w) x (F.N g w x) := by
  rw [nScalar,form_symm (Matrix.isHermitian_iff_isSymm.mp (hg x).isHermitian),F.scalar_musical hg]

theorem projected_unit (hu : form (g x) (F.N g w x) (F.N g w x) = 1) :
    form (g x) (F.projection g w x u) (F.N g w x) = 0 := by
  rw [F.projection_adjoint hg,projection,hu,one_smul,sub_self,map_zero]

omit hg in
theorem projection_idem (hu : form (g x) (F.N g w x) (F.N g w x) = 1) :
    F.projection g w x (F.projection g w x u) = F.projection g w x u := by
  have he : form (g x) (F.projection g w x u) (F.N g w x) = 0 := by
    rw [projection,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,hu,mul_one,sub_self]
  rw [projection,he,zero_smul,sub_zero]

end Curvature.Initial.ForcedStrip.Phase
