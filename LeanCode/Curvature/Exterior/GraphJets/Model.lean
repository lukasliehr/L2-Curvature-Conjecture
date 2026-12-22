import Curvature.Exterior.Comparison
import Curvature.Exterior.GraphJets.Model.Cartesian
import Curvature.Graph.CoefficientFormula.Maps
import Curvature.Optical.JetDifference
import Curvature.Parabolic.GraphCoefficients.Bilinear

/-!
# Spacetime model jets at a comparison graph

For `st:fd094-1:graph-jets`, use the model partials of the open
representative, including at the two time faces. The matrix defect
has the Frobenius norm. Passing to a bilinear form costs at most one,
and the derivative of the constant Minkowski form vanishes.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Exterior.GraphJets.Model

open Einstein (X Mat Sym SpatialVector point spacePart eta entryEquiv)
open Optical.JetProducts (jet)
open Sobolev (directional coordinateDirections)

variable {p : Parameters} {η τ M : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} (d : Comparison p η f j c τ M C) {z : X}

open scoped Matrix.Norms.L2Operator in
/-- The embedded entry norm is the norm used by the Cartesian sum.
Apply any fixed linear map contractive for that entry norm. -/
theorem project {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hz : z ∈ target τ) (m : ℕ) (A : Sym 4 →L[ℝ] E)
    (ha : ∀ B, ‖A B‖ ≤ ‖entryEquiv 4 B‖) :
    jet m (A ∘ fun w => d.G w - eta) z ≤ 4^m * C m * f.amplitude j := by
  have hb := mul_nonneg (d.costs m).le (d.input.amplitude_nonneg j)
  have hg := (d.smooth.contDiffAt (d.opened.mem_nhds (d.contains hz))).sub
    (contDiffAt_const (c := eta))
  rw [mul_assoc]
  refine (of_partials (by decide : 1 ≤ 4) (A.contDiff.contDiffAt.comp z hg) hb ?_).trans_eq
    (by norm_num)
  intro α hα
  have h := model_partial_le hb (d.small m) hα (t := z 0) hz.1 (x := spacePart z) hz.2
  rw [Einstein.point_spacePart] at h
  rw [post A hg]
  exact (ha _).trans h

open scoped Matrix.Norms.Frobenius

theorem matrix_length (B : Sym 4) : ‖B.val‖ = ‖entryEquiv 4 B‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobenius_norm_sq, Einstein.norm_entryEquiv, Einstein.entryNorm_sq]

theorem matrix (hz : z ∈ target τ) (m : ℕ) :
    jet m (fun w => (d.G w).val - eta.val) z ≤ 4^m * C m * f.amplitude j :=
  project d hz m (selfAdjoint.submodule ℝ (Mat 4)).subtypeL fun B => (matrix_length B).le

theorem form_length (B : Sym 4) :
    ‖Graph.CoefficientFormula.form B‖ ≤ ‖entryEquiv 4 B‖ := by
  rw [← matrix_length]
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _) fun u v => ?_
  rw [Graph.CoefficientFormula.form_apply, mul_assoc]
  exact (Parabolic.Graph.form_bound B.val u v).trans
    (mul_le_mul_of_nonneg_right (opNorm_le_frobenius _) (by positivity))

theorem derivative (hz : z ∈ target τ) (m : ℕ) :
    jet m (fderiv ℝ (Einstein.metric d.G)) z ≤ 4^(m+1) * C (m+1) * f.amplitude j := by
  have h := project d hz (m+1) Graph.CoefficientFormula.form form_length
  have he : Graph.CoefficientFormula.form ∘ (fun w => d.G w - eta) =
      fun w => Einstein.metric d.G w - RicciCoordinates.form eta.val := by
    funext w
    rw [Function.comp_apply,map_sub]
    rfl
  rw [he] at h
  have hh := Optical.JetProducts.derivative.trans h
  simp_rw [show fderiv ℝ (fun w => Einstein.metric d.G w - RicciCoordinates.form eta.val) =
    fderiv ℝ (Einstein.metric d.G) from funext fun _ => fderiv_sub_const _] at hh
  exact hh

end Curvature.Exterior.GraphJets.Model
