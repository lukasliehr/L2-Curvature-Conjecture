import Curvature.Heat.Setting.Cotangent.Basic
import Curvature.Heat.Setting.Induced.Probe

/-!
# Compact adjoint tests for the two-slot gradient

Move an orthonormalization coefficient to the test before
integrating by parts, so only a single covariant derivative must
be transferred. The Levi-Civita correction is of order zero.
No bound on these coefficients at infinity is used.
-/

open Filter MeasureTheory Set Bundle
open scoped ENNReal InnerProductSpace ComplexConjugate Topology Manifold Bundle ContDiff
noncomputable section

namespace Curvature.Heat
attribute [local instance] InnerProductSpace.complexToReal

namespace Plane.BundleData
open Sobolev Complexified

set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
variable (B : BundleData) {c : ℝ} (P : Comparable c)


theorem multiplyForm_pair {a : X → ℝ} (ha : ContDiff ℝ ∞ a) (w z : B.formTests) :
    ⟪B.formTestClass P w,B.formTestClass P (B.multiplyForm ha z)⟫_ℂ =
      ⟪B.formTestClass P (B.multiplyForm ha w),B.formTestClass P z⟫_ℂ := by
  rw [(B.form_test_pair P _ _).2,(B.form_test_pair P _ _).2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine congrArg (_ * ·) ?_
  change ⟪w.val x j,(a x : ℂ) • z.val x i⟫_ℂ =
    ⟪(a x : ℂ) • w.val x j,z.val x i⟫_ℂ
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal]

def symbolForm (l j : Fin 2) (s : B.tests) : B.formTests :=
  ⟨fun x i => (P.Γ l i j x : ℂ) • s.val x,fun i => B.test_weight (P.Γ_smooth l i j) s.property⟩

def symbolProbe (l j : Fin 2) (w : B.formTests) : B.tests :=
  ⟨fun x => ∑ i, ∑ k, (((P.matrix x)⁻¹ i k * P.Γ l i j x : ℝ) : ℂ) • w.val x k,by
    have he : (fun x => ∑ i, ∑ k, (((P.matrix x)⁻¹ i k * P.Γ l i j x : ℝ) : ℂ) • w.val x k) =
        ∑ i, ∑ k, B.weight (fun y => (P.matrix y)⁻¹ i k * P.Γ l i j y)
          (fun y => w.val y k) := by
      funext x
      simp only [Finset.sum_apply,weight]
    rw [he]
    exact B.tests.sum_mem fun i _ => B.tests.sum_mem fun k _ =>
      B.test_weight ((P.inverse_smooth i k).mul (P.Γ_smooth l i j)) (w.property k)⟩

theorem symbol_pair (l j : Fin 2) (s : B.tests) (w : B.formTests) :
    ⟪B.formTestClass P w,B.formTestClass P (B.symbolForm P l j s)⟫_ℂ =
      ⟪B.testClass P (B.symbolProbe P l j w),B.testClass P s⟫_ℂ := by
  rw [(B.form_test_pair P _ _).2,(B.test_pair P _ _).2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Comparable.formPair,symbolForm,symbolProbe,sum_inner,inner_smul_left,
    inner_smul_right,map_mul,Complex.conj_ofReal,Complex.ofReal_mul,mul_assoc]

theorem inducedColumn_eq (j : Fin 2) (z : B.formTests) :
    B.inducedColumn P j z = B.testDeriv (B.component z j) -
      ∑ l, B.symbolForm P l j (B.component z l) := by
  apply Subtype.ext
  funext x i
  simp only [Fin.sum_univ_two]
  change B.induced P z.val x i j = _
  rw [induced,Fin.sum_univ_two]
  rfl

def inducedColumnAdjoint (j : Fin 2) (w : B.formTests) : B.formTests :=
  B.probe P j (B.adjoint P w) - ∑ l, B.probe P l (B.symbolProbe P l j w)

theorem inducedColumn_pair (j : Fin 2) (w z : B.formTests) :
    ⟪B.formTestClass P w,B.formTestClass P (B.inducedColumn P j z)⟫_ℂ =
      ⟪B.formTestClass P (B.inducedColumnAdjoint P j w),B.formTestClass P z⟫_ℂ := by
  rw [B.inducedColumn_eq,inducedColumnAdjoint,map_sub,map_sum,map_sub,map_sum,
    inner_sub_right,inner_sub_left,inner_sum,sum_inner]
  refine congrArg₂ (· - ·) ?_ (Finset.sum_congr rfl fun l _ => ?_)
  · exact (B.parts P (B.component z j) w).trans (B.test_probe P j (B.adjoint P w) z).symm
  · exact (B.symbol_pair P l j (B.component z l) w).trans
      (B.test_probe P l (B.symbolProbe P l j w) z).symm

def rowAdjoint (a : Fin 2) (w : B.formTests) : B.formTests :=
  ∑ j, B.inducedColumnAdjoint P j (B.multiplyForm (P.read_smooth a j) w)

theorem row_pair (a : Fin 2) (w z : B.formTests) :
    ⟪B.formTestClass P w,(B.formGraph P).grad z a⟫_ℂ =
      ⟪B.formTestClass P (B.rowAdjoint P a w),B.formTestClass P z⟫_ℂ := by
  rw [B.formGraph_grad,readDerivative,LinearMap.sum_apply,map_sum,inner_sum,rowAdjoint,
    map_sum,sum_inner]
  exact Finset.sum_congr rfl fun j _ =>
    (B.multiplyForm_pair P (P.read_smooth a j) w (B.inducedColumn P j z)).trans (B.inducedColumn_pair P j _ z)

end Plane.BundleData
end Curvature.Heat
