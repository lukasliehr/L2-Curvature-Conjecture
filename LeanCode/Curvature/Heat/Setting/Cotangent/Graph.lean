import Curvature.Heat.Setting.Cotangent.Parts

/-!
# The closed covector energy form

Each row of a limit of induced gradients is determined by the
values using the compact pairing identities. The same completion
and resolvent construction therefore applies to the covector bundle.
-/

open Filter MeasureTheory Set Bundle
open scoped ENNReal InnerProductSpace ComplexConjugate Topology Manifold Bundle ContDiff
noncomputable section

namespace Curvature.Heat
attribute [local instance] InnerProductSpace.complexToReal

namespace Plane
private theorem single_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (i : Fin 2) (w : E) (u : Rows E) :
    ⟪PiLp.single 2 i w,u⟫_ℂ = ⟪w,u i⟫_ℂ := by
  rw [PiLp.inner_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

end Plane

namespace Plane.BundleData
open Sobolev Complexified

set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
variable (B : BundleData) {c : ℝ} (P : Comparable c)


theorem row_pair_domain (a : Fin 2) (w : B.formTests) (u : (B.formGraph P).Domain) :
    ⟪B.formTestClass P w,(B.formGraph P).gradient u a⟫_ℂ =
      ⟪B.formTestClass P (B.rowAdjoint P a w),(B.formGraph P).iota u⟫_ℂ := by
  rw [← single_inner]
  exact (B.formGraph P).adjoint_identity _ _ (fun z =>
    (single_inner a _ _).trans (B.row_pair P a w z)) u

theorem formGraph_injective : Function.Injective (B.formGraph P).iota := by
  intro u v huv
  apply (B.formGraph P).ext huv
  apply PiLp.ext
  intro a
  apply (B.formTest_dense P 2 (by simp)).eq_of_inner_right ℂ
  intro w
  exact (B.row_pair_domain P a w u).trans ((congrArg
    (fun z : B.G P => ⟪B.formTestClass P (B.rowAdjoint P a w),z⟫_ℂ) huv).trans
      (B.row_pair_domain P a w v).symm)

def formClosed : ClosedForm (B.G P) (B.formGraph P).Domain :=
  (B.formGraph P).form (B.formTest_dense P 2 (by simp)) (B.formGraph_injective P)

@[simp] theorem formClosed_iota : (B.formClosed P).iota = (B.formGraph P).iota := rfl
@[simp] theorem formClosed_q : (B.formClosed P).q = (B.formGraph P).q :=
  (B.formGraph P).form_q _ _

theorem formDomainEnergy (u v : (B.formGraph P).Domain) :
    (B.formClosed P).q u v =
      ⟪(B.formGraph P).gradient v,(B.formGraph P).gradient u⟫_ℂ := by
  rw [B.formClosed_q]
  rfl

theorem formGraph_domain (z : B.G P) (y : B.H₂ P) :
    (∃ u : (B.formGraph P).Domain,
      (B.formGraph P).iota u = z ∧ (B.formGraph P).gradient u = y) ↔
    ∃ t : ℕ → B.formTests, Tendsto (fun n => B.formTestClass P (t n)) atTop (𝓝 z) ∧
      Tendsto (fun n => (B.formGraph P).grad (t n)) atTop (𝓝 y) :=
  (B.formGraph P).mem_iff_limit z y

theorem formGraph_energy (u : (B.formGraph P).Domain) :
    ‖u‖ ^ 2 = ‖(B.formClosed P).iota u‖ ^ 2 + ‖(B.formGraph P).gradient u‖ ^ 2 ∧
      (B.formClosed P).q u u = ↑(‖(B.formGraph P).gradient u‖ ^ 2) := by
  refine ⟨(B.formGraph P).norm_sq u,?_⟩
  rw [B.formDomainEnergy,inner_self_eq_norm_sq_to_K]
  simp

end Plane.BundleData
end Curvature.Heat
