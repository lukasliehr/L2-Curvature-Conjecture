import Curvature.Weighted.TensorChange.Image
import Curvature.Calculus.MatrixBounds

/-!
# Ellipticity of a pushed metric

The small derivative is that of the displacement. Test the two
Jacobian bounds on the inverse images of arbitrary vectors before
applying the original quadratic bounds (Lemma 133.7).

See `st:fd204-1:tensor-weights`.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.TensorChange

open Harmonic.MetricChange
open Extension.Ball.Density (D₁ D₂)
open RicciCoordinates (Mat)

variable {U V : Set X} {v : X → X} {x : X} {h F : X → Mat 3}

def Comparable (G : Mat 3) (a b : ℝ) :=
  ∀ u : X, a * ‖u‖^2 ≤ u.ofLp ⬝ᵥ G *ᵥ u.ofLp ∧ u.ofLp ⬝ᵥ G *ᵥ u.ofLp ≤ b * ‖u‖^2

theorem metric_bound {G : Mat 3} (hs : G.IsSymm) (hc : Comparable G (1/2) (3/2)) :
    ‖G‖ ≤ 9/2 := by
  have he := (MatrixBounds.elliptic hs (by norm_num : (0:ℝ)<1/2) (by norm_num : (1:ℝ)/2 ≤ 3/2) hc).1
  refine he.trans ?_
  push_cast
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem jac_bounds (hv : DifferentiableAt ℝ v x) (hb : ‖jac v x‖ ≤ 1/4) (u : X) :
    3/4 * ‖u‖ ≤ ‖euclideanOperator (jac (id+v) x) u‖ ∧
    ‖euclideanOperator (jac (id+v) x) u‖ ≤ 5/4 * ‖u‖ := by
  have he := (opNorm_le_frobenius _).trans hb
  rw [operator_jac] at he
  rw [operator_jac,fderiv_add differentiableAt_id hv,_root_.add_apply,fderiv_id,
    ContinuousLinearMap.id_apply]
  have hi := (fderiv ℝ v x).le_of_opNorm_le he u
  constructor
  · have hs := norm_sub_le (u + fderiv ℝ v x u) (fderiv ℝ v x u)
    rw [add_sub_cancel_right] at hs
    linarith
  · linarith [norm_add_le u (fderiv ℝ v x u)]

theorem transformed (hv : DifferentiableAt ℝ v x) (hb : ‖jac v x‖ ≤ 1/4)
    {G : Mat 3} (hc : Comparable G (1/2) (3/2)) :
    let P := (jac (id+v) x)⁻¹
    Comparable (Pᵀ * G * P) (8/25) (8/3) := by
  intro P u
  let z := euclideanOperator P u
  have he : euclideanOperator (jac (id+v) x) z = u := by
    unfold z P
    rw [← euclideanOperator_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (invert hv hb).1),
      euclideanOperator_one]
  have hh := jac_bounds hv hb z
  rw [he] at hh
  have h₁ : 4/5 * ‖u‖ ≤ ‖z‖ := by linarith [hh.2]
  have h₂ : ‖z‖ ≤ 4/3 * ‖u‖ := by linarith [hh.1]
  have heq : u.ofLp ⬝ᵥ (Pᵀ * G * P) *ᵥ u.ofLp = z.ofLp ⬝ᵥ G *ᵥ z.ofLp := by
    rw [Matrix.mul_assoc,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose,Matrix.transpose_transpose]
    rfl
  rw [heq]
  exact ⟨le_trans (by linarith [pow_le_pow_left₀ (by positivity) h₁ 2]) (hc z).1,
    (hc z).2.trans (by linarith [pow_le_pow_left₀ (norm_nonneg _) h₂ 2])⟩

end Curvature.Weighted.TensorChange
