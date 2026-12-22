import Curvature.Optical.Massive.Hessian.Distribution
import Curvature.Optical.Massive.Graph.Testing

/-!
# Covariant gradient and block expression on chart distributions

Bundle the two covector components before contracting the block
slots. On all locally integrable inputs these operations are the
weak gradient and expression used in the graph theorem.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Optical.Massive.Hessian

open Sharp (X)
open Sobolev Sobolev.VectorDistribution
open Graph.Perturbation (test weighted_test)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (P : Plane) (D : Block W)

def component (i : Fin 2) : Dist W →L[ℂ] Dist W :=
  (∑ j, scalar (frame_entry P i j) ∘L derivative j) +
    matrix D.S ∘L scalar (spin_smooth P i)

theorem component_apply (i : Fin 2) (u : Dist W) :
    component P D i u =
      (∑ j, scalar (frame_entry P i j) (derivative j u)) +
        matrix D.S (scalar (spin_smooth P i) u) := by
  simp only [component,add_apply,sum_apply,ContinuousLinearMap.comp_apply]

variable [r : NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]

theorem component_ordinary [CompleteSpace W] (i : Fin 2) (F : L1Loc 2 ℂ W) :
    component P D i (L1Loc.injection F) = D.weakGrad P i F := by
  have hr : NormedSpace.restrictScalars ℝ ℂ W = r := NormedSpace.restrictScalars_eq ℝ ℂ
  subst r
  refine Subtype.ext (funext fun φ => ?_)
  simp only [component_apply,Block.weakGrad,Fin.sum_univ_two,LinearMap.add_apply,
    LinearMap.comp_apply,ContinuousLinearMap.coe_coe,Submodule.coe_add,Pi.add_apply,
    matrix_apply,scalar_apply,derivative_apply,weighted_test,Graph.test_matrix (spin_smooth P i)]
  rfl

variable [FiniteDimensional ℂ W]

def grad : Dist W →L[ℂ] Dist (Block.Extra W) :=
  ∑ i, matrix (Block.insert (axis i)) ∘L component P D i

theorem grad_apply (u : Dist W) (φ : Test 2 ℂ) (i : Fin 2) :
    (grad P D u).val φ i = (component P D i u).val φ := by
  simp only [grad,Fin.sum_univ_two,add_apply,ContinuousLinearMap.comp_apply,
    Submodule.coe_add,Pi.add_apply,matrix_apply,PiLp.add_apply,Block.insert_axis]
  fin_cases i <;> simp

def expr : Dist W →L[ℂ] Dist W := matrix D.A ∘L grad P D

theorem expr_apply (u : Dist W) : expr P D u = matrix D.A (grad P D u) := rfl

theorem expr_rows (u : Dist W) :
    expr P D u = ∑ i, post (D.row i) (component P D i u) := by
  refine Subtype.ext (funext fun φ => ?_)
  rw [expr_apply,matrix_apply,D.expand]
  simp only [Fin.sum_univ_two,Submodule.coe_add,Pi.add_apply,post_apply,grad_apply]

variable [CompleteSpace W]

theorem expr_ordinary (F : L1Loc 2 ℂ W) :
    expr P D (L1Loc.injection F) = D.weakExpr P F := by
  simp only [expr_rows,component_ordinary,D.weakExpr_eq]

theorem smooth_grad {F : X → W} (hF : ContDiff ℝ ∞ F) :
    grad P D (L1Loc.injection (L1Loc.ofFunction ℂ hF.continuous.locallyIntegrable)) =
      L1Loc.injection (L1Loc.ofFunction ℂ (D.grad_smooth P hF).continuous.locallyIntegrable) := by
  refine Subtype.ext (funext fun φ => PiLp.ext fun i => ?_)
  rw [grad_apply,component_ordinary,D.weakGrad_smooth P _ hF,L1Loc.injection_ofFunction,
    L1Loc.injection_ofFunction]
  let L : Block.Extra W →L[ℂ] W := PiLp.proj 2 (fun _ : Fin 2 => W) i
  have hi := (D.grad_smooth P hF).continuous.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    (μ := volume) φ.continuous φ.hasCompactSupport
  refine Eq.trans ?_ (L.integral_comp_comm hi)
  exact integral_congr_ae (Eventually.of_forall fun x => (map_smul L (φ x) (D.grad P F x)).symm)

theorem smooth_expr {F : X → W} (hF : ContDiff ℝ ∞ F) :
    expr P D (L1Loc.injection (L1Loc.ofFunction ℂ hF.continuous.locallyIntegrable)) =
      L1Loc.injection (L1Loc.ofFunction ℂ (D.expr_smooth P hF).continuous.locallyIntegrable) := by
  rw [expr_ordinary,D.weakExpr_smooth P hF]

end Curvature.Optical.Massive.Hessian
