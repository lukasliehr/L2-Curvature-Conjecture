import Curvature.Heat.Plane.Parts
import Curvature.Heat.PlaneDensity

/-!
# The closed connection form on the plane

Lemma 22.11(3)–(4) (`st:heat-a:form-domain`). The graph completion
provides both bounded maps. The formal adjoint on compact smooth tests
and density of the one-form tests make the value map injective.
-/

open Filter MeasureTheory
open scoped InnerProductSpace Topology

noncomputable section

namespace Curvature.Heat.Plane.BundleData

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

variable (B : BundleData) {c : ℝ} (P : Comparable c)

/-- The two projections really extend the original section and
covariant derivative on compact tests. -/
theorem form_projections :
    let T := B.testGraph P
    (∀ s : B.tests, T.iota (T.lift s) = B.testClass P s ∧
      T.gradient (T.lift s) = B.formTestClass P (B.testDeriv s)) ∧
    ‖T.iota‖ ≤ 1 ∧ ‖T.gradient‖ ≤ 1 ∧
    ∀ u : T.Domain, ‖u‖ ^ 2 = ‖T.iota u‖ ^ 2 + ‖T.gradient u‖ ^ 2 := by
  intro T
  exact ⟨fun _ => ⟨rfl,rfl⟩,
    T.iota.opNorm_le_bound zero_le_one fun u => by simpa using T.norm_iota_le u,
    T.gradient.opNorm_le_bound zero_le_one fun u => by simpa using T.norm_gradient_le u,
    T.norm_sq⟩

/-- Test characterization of weak covariant differentiation. -/
def Weak (F : B.H P) (G : B.G P) : Prop :=
  ∀ z : B.formTests, ⟪B.formTestClass P z,G⟫_ℂ = ⟪B.testClass P (B.adjoint P z),F⟫_ℂ

theorem weak_gradient (u : (B.testGraph P).Domain) :
    B.Weak P ((B.testGraph P).iota u) ((B.testGraph P).gradient u) :=
  fun z => (B.testGraph P).adjoint_identity _ _ (fun s => B.parts P s z) u

theorem iota_injective : Function.Injective (B.testGraph P).iota :=
  (B.testGraph P).iota_injective (B.formTestClass P) (fun z => B.testClass P (B.adjoint P z))
    (B.formTest_dense P 2 (by simp)) (B.parts P)

/-- The joint limits characterize all pairs of a section class and
its closed gradient. -/
theorem form_domain (x : B.H P) (y : B.G P) :
    (∃ u : (B.testGraph P).Domain, (B.testGraph P).iota u = x ∧
      (B.testGraph P).gradient u = y) ↔
    ∃ t : ℕ → B.tests, Tendsto (fun n => B.testClass P (t n)) atTop (𝓝 x) ∧
      Tendsto (fun n => B.formTestClass P (B.testDeriv (t n))) atTop (𝓝 y) :=
  (B.testGraph P).mem_iff_limit x y

/-- The first projection of the closed graph, with its exact form norm. -/
def closedForm : ClosedForm (B.H P) (B.testGraph P).Domain :=
  (B.testGraph P).form (B.test_dense P 2 (by simp)) (B.iota_injective P)

@[simp] theorem closedForm_iota : (B.closedForm P).iota = (B.testGraph P).iota := rfl

@[simp] theorem closedForm_q : (B.closedForm P).q = (B.testGraph P).q :=
  (B.testGraph P).form_q _ _

theorem closedForm_energy (u v : (B.testGraph P).Domain) :
    (B.closedForm P).q u v =
      ⟪(B.testGraph P).gradient v,(B.testGraph P).gradient u⟫_ℂ := by
  rw [B.closedForm_q]
  rfl

end Curvature.Heat.Plane.BundleData
