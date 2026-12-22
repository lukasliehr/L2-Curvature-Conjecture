import Curvature.Optical.Massive.Rows.Distribution

/-!
# Coordinate formula in smooth and distributional form

Lemma `st:fd110-1:rows`. In an orthonormal frame each coordinate
derivative has the correction Γᵢ S. Before summation each entry of the
frame multiplies that coordinate expression. The derivative term uses
the distribution product rule of `weightedAxis`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sobolev Sobolev.VectorDistribution

namespace Plane

variable (P : Plane)

theorem gamma_regular (i : Fin 2) : ContDiff ℝ ∞ (fun x => P.Γ x i) := by
  have hc : Chart.IsMetricOn P.g univ :=
    ⟨isOpen_univ,P.smooth.contDiffOn,fun x _ => P.metric.symm x,fun x _ =>
      Chart.Form.invertible_of_injective (P.metric.nondegenerate x)⟩
  have ht := contDiffOn_univ.mp hc.smooth_christoffel
  exact (P.smooth.clm_apply ((((P.regular 0).fderiv_right (by simp)).clm_apply
    (contDiff_const (c := axis i))).add ((ht.clm_apply contDiff_const).clm_apply
      (P.regular 0)))).clm_apply (P.regular 1)

theorem gamma_frame (a i : Fin 2) :
    ContDiff ℝ ∞ (fun x => P.e x a i * P.Γ x i) :=
  (frame_entry P a i).mul (P.gamma_regular i)

theorem spin_expand (x : X) (a : Fin 2) : spin P x a = ∑ i, P.e x a i * P.Γ x i := by
  rw [P.spin_eq,← P.rotation_apply]
  conv_lhs => rw [← sum_coord_axis (P.e x a)]
  simp only [map_sum,map_smul,smul_eq_mul]
  rfl

end Plane

namespace Block

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] (D : Block W) (P : Plane)

omit [IsScalarTower ℝ ℂ W] in
theorem grad_rows (u : X → W) (x : X) (a : Fin 2) :
    D.grad P u x a = ∑ i, P.e x a i •
      (fderiv ℝ u x (axis i) + P.Γ x i • D.S (u x)) := by
  have he := congrArg (fderiv ℝ u x) (sum_coord_axis (P.e x a))
  rw [map_sum] at he
  simp only [map_smul] at he
  rw [grad_apply,P.spin_expand]
  simp only [smul_add,Finset.sum_add_distrib,Finset.sum_smul,mul_smul,he]
  rfl

theorem expr_rows [FiniteDimensional ℂ W] (u : X → W) (x : X) :
    D.expr P u x = ∑ a, ∑ i, P.e x a i •
      D.row a (fderiv ℝ u x (axis i) + P.Γ x i • D.S (u x)) := by
  rw [expr,D.expand]
  exact Finset.sum_congr rfl fun a _ => by
    rw [grad_rows,map_sum]
    exact Finset.sum_congr rfl fun i _ => (D.row a).map_smul_of_tower _ _

theorem spin_multiply (u : L1Loc 2 ℂ W) (a : Fin 2) :
    multiply (spin_smooth P a).continuous D.S u =
      ∑ i, multiply (P.gamma_frame a i).continuous D.S u := by
  rw [Fin.sum_univ_two]
  apply L1Loc.ext
  refine (multiply_ae _ _ _).trans (EventuallyEq.trans ?_ (L1Loc.repr_add _ _).symm)
  refine EventuallyEq.trans ?_ ((multiply_ae _ _ _).add (multiply_ae _ _ _)).symm
  exact Eventually.of_forall fun x => by
    simp only [P.spin_expand,Fin.sum_univ_two,add_smul,Pi.add_apply]

theorem weakGrad_rows (u : L1Loc 2 ℂ W) (a : Fin 2) :
    D.weakGrad P a u = ∑ i, (weightedAxis i (frame_entry P a i) u +
      L1Loc.injection (multiply (P.gamma_frame a i).continuous D.S u)) := by
  simp only [weakGrad,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe,D.spin_multiply,map_sum,Finset.sum_add_distrib]

theorem weakExpr_rows [FiniteDimensional ℂ W] (u : L1Loc 2 ℂ W) :
    D.weakExpr P u = ∑ a, ∑ i, post (D.row a)
      (weightedAxis i (frame_entry P a i) u +
        L1Loc.injection (multiply (P.gamma_frame a i).continuous D.S u)) := by
  simp only [D.weakExpr_eq,D.weakGrad_rows,map_sum]

end Block
end Curvature.Optical.Massive
