import Curvature.Heat.FormDomain
import Curvature.Heat.Resolvent

/-!
# The differential generator on compactly supported sections

Theorem 22.12(3) (`sc:heat:resolvent`). The formal connection Laplacian
is the negative of the form generator. Its weak action holds for
every element of the generator domain.
-/

open scoped InnerProductSpace

noncomputable section

namespace Curvature.Heat.Plane.BundleData

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

variable (B : BundleData) {c : ℝ} (P : Comparable c)

theorem differential_generator (s : B.tests) :
    let F := B.closedForm P
    let T := B.testGraph P
    (∃ hs : B.testClass P s ∈ F.generator.domain,
      F.generator ⟨B.testClass P s,hs⟩ = B.testClass P (B.adjoint P (B.testDeriv s)) ∧
      F.generator ⟨B.testClass P s,hs⟩ = -B.testClass P ⟨_,B.laplacian_test P s⟩) ∧
    ∀ u : F.generator.domain,
      ⟪B.testClass P s,F.generator u⟫_ℂ =
        ⟪B.formTestClass P (B.testDeriv s),T.gradient (F.formLift u)⟫_ℂ ∧
      ⟪B.formTestClass P (B.testDeriv s),T.gradient (F.formLift u)⟫_ℂ =
        ⟪B.testClass P (B.adjoint P (B.testDeriv s)),u.val⟫_ℂ := by
  intro F T
  obtain ⟨⟨hs,he⟩,hp⟩ := T.differential_generator (B.test_dense P 2 (by simp))
    (B.iota_injective P) s (B.testClass P (B.adjoint P (B.testDeriv s)))
    (fun t => B.parts P t (B.testDeriv s))
  refine ⟨⟨hs,he,?_⟩,hp⟩
  have hn : (⟨_,B.laplacian_test P s⟩ : B.tests) = -B.adjoint P (B.testDeriv s) := rfl
  rw [hn,map_neg,neg_neg]
  exact he

end Curvature.Heat.Plane.BundleData
