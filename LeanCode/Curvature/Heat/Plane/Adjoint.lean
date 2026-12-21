import Curvature.Heat.Plane.FormCoordinates

/-!
# Covariant derivative of a one-form and formal adjoint

Definition 22.10(2),(4) (`st:heat-a:plane`). Put the new derivative
direction first. The Levi-Civita term differentiates the old covector
slot, while the given connection differentiates the bundle values.
-/

open Filter MeasureTheory Set Bundle
open scoped ENNReal Bundle ContDiff Manifold Topology
noncomputable section

namespace Curvature.Heat.Plane.BundleData

variable (B : BundleData) {c : ℝ} (P : Comparable c)

/-- Coordinate components of the induced connection on one-forms. -/
def induced (z : B.Form) (x : X) (i j : Fin 2) : B.Fibre x :=
  B.cov (fun y => z y j) x i - ∑ k, (P.Γ k i j x : ℂ) • z x k

def formalAdjoint (z : B.Form) : B.Section :=
  fun x => -∑ i, ∑ j, ((P.matrix x)⁻¹ i j : ℂ) • B.induced P z x i j

def laplacian (s : B.Section) : B.Section := -B.formalAdjoint P (B.cov s)

theorem induced_test {z : B.Form} (hz : z ∈ B.formTests) (i j : Fin 2) :
    (fun x => B.induced P z x i j) ∈ B.tests := by
  have he : (fun x => B.induced P z x i j) =
      (fun x => B.cov (fun y => z y j) x i) -
        ∑ k, B.weight (P.Γ k i j) (fun x => z x k) := by
    funext x
    rw [Pi.sub_apply,Finset.sum_apply]
    rfl
  rw [he]
  exact B.tests.sub_mem ((B.testDeriv ⟨_,hz j⟩).property i)
    (B.tests.sum_mem fun k _ => B.test_weight (P.Γ_smooth k i j) (hz k))

theorem adjoint_test {z : B.Form} (hz : z ∈ B.formTests) : B.formalAdjoint P z ∈ B.tests := by
  have he : B.formalAdjoint P z =
      -(∑ i, ∑ j, B.weight (fun x => (P.matrix x)⁻¹ i j)
        (fun x => B.induced P z x i j)) := by
    funext x
    simp only [formalAdjoint,Pi.neg_apply,Finset.sum_apply,weight]
  rw [he]
  exact B.tests.neg_mem (B.tests.sum_mem fun i _ => B.tests.sum_mem fun j _ =>
    B.test_weight (P.inverse_smooth i j) (B.induced_test P hz i j))

def adjoint (z : B.formTests) : B.tests := ⟨_,B.adjoint_test P z.property⟩

theorem laplacian_test (s : B.tests) : B.laplacian P s.val ∈ B.tests :=
  B.tests.neg_mem (B.adjoint P (B.testDeriv s)).property

end Curvature.Heat.Plane.BundleData
