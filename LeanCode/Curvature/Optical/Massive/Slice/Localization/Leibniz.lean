import Curvature.Optical.Massive.Hessian.Operators

/-!
# Localizing a shifted massive equation in distributions

The derivative falling on the cutoff is taken in the given frame.
This is the principal symbol applied to its differential. The spin
connection and constant shift only multiply the localized input.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Optical.Massive.Slice.Localization

open Sharp (X)
open Sobolev (axis)
open Sobolev.VectorDistribution
open Hessian (scalar scalar_apply component component_apply expr expr_rows)
open Graph.Perturbation (test test_apply)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {m n : X → ℝ} (hm : ContDiff ℝ ∞ m) (P : Plane) (D : Block W)

set_option maxHeartbeats 450000

theorem scalar_comm (hn : ContDiff ℝ ∞ n) (U : Hessian.Dist W) :
    scalar hm (scalar hn U) = scalar hn (scalar hm U) := by
  refine Subtype.ext (funext fun φ => congrArg U.val ?_)
  ext x
  simp only [test_apply,mul_left_comm]

include hm in
theorem directional (i : Fin 2) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ m x (P.e x i)) :=
  (hm.fderiv_right (by simp)).clm_apply (P.regular i)

private theorem directional_sum (i : Fin 2) (U : Hessian.Dist W) :
    (∑ j, scalar (frame_entry P i j)
      (scalar ((hm.fderiv_right (by simp)).clm_apply (contDiff_const (c := axis j))) U)) =
      scalar (directional hm P i) U := by
  have hu : IsDistribution U.val := U.property
  refine Subtype.ext (funext fun φ => ?_)
  simp only [Fin.sum_univ_two,Submodule.coe_add,Pi.add_apply,scalar_apply,← hu.add]
  apply congrArg U.val
  ext x
  have he := congrArg (fderiv ℝ m x) (Sobolev.sum_coord_axis (P.e x i))
  simp only [Fin.sum_univ_two,map_add,map_smul,smul_eq_mul] at he
  simp only [FunLike.coe_add,Pi.add_apply,test_apply]
  rw [← he,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul]
  rw [show P.coordinates.e = P.e from rfl]
  ring

theorem component_mul (i : Fin 2) (U : Hessian.Dist W) :
    component P D i (scalar hm U) = scalar hm (component P D i U) +
      scalar (directional hm P i) U := by
  rw [component_apply,component_apply,map_add,map_sum]
  have hs : Hessian.matrix D.S (scalar (spin_smooth P i) (scalar hm U)) =
      scalar hm (Hessian.matrix D.S (scalar (spin_smooth P i) U)) := by
    rw [scalar_comm (spin_smooth P i) hm]
    rfl
  simp_rw [Hessian.leibniz hm,map_add,fun j =>
    scalar_comm (frame_entry P i j) hm (Hessian.derivative j U)]
  rw [Finset.sum_add_distrib,directional_sum hm,hs]
  abel

variable [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [CompleteSpace W]

theorem injection_mul (U : L1Loc 2 ℂ W) :
    L1Loc.injection (multiply hm.continuous (.id ℂ W) U) =
      scalar hm (L1Loc.injection U) :=
  Subtype.ext (funext fun φ => Graph.test_matrix hm (.id ℂ W) U φ)

variable [FiniteDimensional ℂ W]

def symbol (U : L1Loc 2 ℂ W) : L1Loc 2 ℂ W :=
  ∑ i, multiply (directional hm P i).continuous (D.row i) U

omit [CompleteSpace W] in
theorem symbol_ae (U : L1Loc 2 ℂ W) :
    (symbol hm P D U).repr =ᵐ[volume]
      fun x => ∑ i, fderiv ℝ m x (P.e x i) • D.row i (U.repr x) := by
  simp only [symbol,Fin.sum_univ_two]
  exact (L1Loc.repr_add _ _).trans ((multiply_ae _ _ _).add (multiply_ae _ _ _))

theorem leibniz (U : L1Loc 2 ℂ W) (c : ℂ) :
    D.weakExpr P (multiply hm.continuous (.id ℂ W) U) +
      c • L1Loc.injection (multiply hm.continuous (.id ℂ W) U) =
      scalar hm (D.weakExpr P U + c • L1Loc.injection U) +
        L1Loc.injection (symbol hm P D U) := by
  have he : expr P D (scalar hm (L1Loc.injection U)) =
      scalar hm (expr P D (L1Loc.injection U)) + L1Loc.injection (symbol hm P D U) := by
    rw [expr_rows,expr_rows,map_sum,symbol,map_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [component_mul,map_add]
    refine congrArg₂ (· + ·) rfl ?_
    exact Subtype.ext (funext fun φ => (Graph.test_matrix (directional hm P i) (D.row i) U φ).symm)
  rw [← Hessian.expr_ordinary,← Hessian.expr_ordinary,injection_mul hm,he,map_add,map_smul]
  abel

end Curvature.Optical.Massive.Slice.Localization
