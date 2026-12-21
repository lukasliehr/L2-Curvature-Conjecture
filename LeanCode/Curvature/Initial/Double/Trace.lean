import Curvature.Initial.Double.Phase
import Curvature.LinearAlgebra.Diagonal
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The trace on the two-dimensional tangent space

For `st:initial-dd:setting` (1) the ambient endomorphism obtained
by raising the second slot takes values in the tangent plane.
Interchanging inclusion and restriction in its trace leaves the
endomorphism of the induced metric. Any orthonormal basis of the
plane computes this trace by the two diagonal entries.
-/

open Filter Module Set
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Double.Phase
open Parabolic.Graph (Ambient)

variable {M : Metric} (p : Phase M) {x : Ambient}

def induced (x : Ambient) : LinearMap.BilinForm ℝ (p.plane x) :=
  (M.dot x).toBilinForm.comp (p.plane x).subtype (p.plane x).subtype

theorem induced_apply (x : Ambient) (v w : p.plane x) :
    p.induced x v w = M.dot x v.val w.val := rfl

variable (hx : x ∈ M.Ω)
include hx

theorem plane_dimension : finrank ℝ (p.plane x) = 2 := by
  have hn : (fderiv ℝ p.u x).toLinearMap ≠ 0 := by
    intro he
    exact p.du_ne hx (ContinuousLinearMap.ext fun v => DFunLike.congr_fun he v)
  have he := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  change finrank ℝ (p.plane x) + 1 = finrank ℝ Ambient at he
  rw [show finrank ℝ Ambient = 3 from finrank_euclideanSpace_fin] at he
  omega

theorem plane_basis : ∃ b : Basis (Fin 2) ℝ (p.plane x), Observer.OrthoFrame (p.induced x) b :=
  exists_ortho_frame (B := p.induced x) (fun u v => M.symmetric hx u.val v.val)
    (fun u hu => M.pos hx (show u.val ≠ 0 from fun he => hu (Subtype.ext he)))
    (p.plane_dimension hx)

theorem shape_tangent (v : Ambient) : M.raise x (p.theta x) v ∈ p.plane x := by
  rw [p.mem_plane hx,M.musical hx]
  exact (p.theta_normal hx v).2

def toPlane (hx : x ∈ M.Ω) : Ambient →ₗ[ℝ] (p.plane x) :=
  (M.raise x (p.theta x)).toLinearMap.codRestrict _ (p.shape_tangent hx)

def shape (hx : x ∈ M.Ω) : Module.End ℝ (p.plane x) :=
  (p.toPlane hx).comp (p.plane x).subtype

theorem shape_pair (v w : p.plane x) :
    p.induced x (p.shape hx v) w = M.dot x (M.nabla p.N x v.val) w.val := by
  rw [p.induced_apply,show (p.shape hx v).val = M.raise x (p.theta x) v.val from rfl]
  rw [M.musical hx,p.theta_tangent hx v.property w.property]

theorem trace_eq : M.trace x (p.theta x) = LinearMap.trace ℝ _ (p.shape hx) :=
  LinearMap.trace_comp_comm' (p.toPlane hx) (p.plane x).subtype

theorem trace_orthonormal (b : Basis (Fin 2) ℝ (p.plane x)) (hb : Observer.OrthoFrame (p.induced x) b) :
    M.trace x (p.theta x) = ∑ i, M.dot x (M.nabla p.N x (b i).val) (b i).val := by
  rw [p.trace_eq hx,LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply]
  exact Finset.sum_congr rfl fun i _ => (hb.coord _ i).symm.trans (p.shape_pair hx _ _)

end Curvature.Initial.Double.Phase
