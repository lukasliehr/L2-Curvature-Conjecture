import Curvature.Heat.WeakGradient.Components.Weak
import Curvature.Heat.WeakGradient.Localize
import Curvature.Heat.WeakGradient.ScalarTest

/-!
# Compact truncations belong to the form domain

Lemma 22.11(5) (`st:heat-a:form-domain`). The component of a weakly
differentiable section along a compact smooth section belongs to
ordinary scalar H¹. Approximate this scalar and both derivatives at
once, then multiply by a fixed compact test. Finite reconstruction
gives the compact truncation.
-/

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff

namespace Curvature.Heat.Plane.BundleData

variable (B : BundleData) {c : ℝ} (P : Comparable c)
    {F : B.H P} {G : B.G P}

theorem truncation_mem (h : B.Weak P F G)
    {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) :
    ∃ u : (B.testGraph P).Domain, ⇑((B.testGraph P).iota u) =ᵐ[P.μ]
      fun x => (χ x : ℂ) • F x := by
  refine B.localize P F (fun t s => ?_) hχ hk
  let g (i : Fin 2) (x : X) := ⟪B.coords.encode t.val x,P.row G i x⟫_ℂ +
    ⟪B.coords.encode (B.testRow t i).val x,F x⟫_ℂ
  have hf := P.memLp_iff.mp (Lp.memLp F)
  have hg (i : Fin 2) : MemLp (g i) 2 volume :=
    (B.component_mem P t (P.row_memLp (P.memLp_iff.mp (Lp.memLp G)) i)).add
      (B.component_mem P (B.testRow t i) hf)
  exact B.scalar_test_mem P s (B.component_mem P t hf) hg (B.component_weak P h t)

end Curvature.Heat.Plane.BundleData
