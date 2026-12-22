import Curvature.Initial.PlanarMultipliers.Basic

/-!
# Multiplication of represented distributions

For smooth coefficients, continuity on the compact core identifies
the operator with distributional multiplication. This gives the
horizontal size estimate for arbitrary representatives used in
the strip, also at negative orders.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.PlanarMultipliers
open Parabolic.Graph (Plane)
open Sobolev (Hs L2Class axis classicalGradient Gradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Measurable (testMap dense)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Sobolev.VectorDistribution (evaluate evaluate_apply)
open ForcedStrip.Norms (testProduct testProduct_apply)

namespace Action
variable {m f : Field} {K b : ℝ} (A : Action m b K) (hm : ContDiff ℝ ∞ m)

theorem distribution (u : Horizontal b) (φ : Core) :
    (complexInjection b (A.op u)).val φ = (complexInjection b u).val (testProduct m hm φ) := by
  let L : Horizontal b →L[ℂ] ℂ := (evaluate b φ).comp A.op
  let R : Horizontal b →L[ℂ] ℂ := evaluate b (testProduct m hm φ)
  have he : ⇑L = R := by
    refine (dense b).equalizer L.continuous R.continuous ?_
    funext ψ
    change Hs.action b (A.op (testMap b ψ)) (schwartz φ) =
      Hs.action b (testMap b ψ) (schwartz (testProduct m hm φ))
    rw [(A.test ψ).action,(core_rep b ψ).action]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [testProduct_apply]
    ring
  exact congrFun he u

include hm in
theorem smooth {u : Horizontal b} (hu : Represents f u) :
    Represents (m * f) (A.op u) := by
  obtain ⟨hl,he⟩ := hu
  have hc : LocallyIntegrable (m*f) volume := locallyIntegrable_iff.mpr fun k hk =>
    IntegrableOn.continuousOn_mul hm.continuous.continuousOn (hl.integrableOn_isCompact hk) hk
  refine ⟨hc,Subtype.ext (funext fun φ => ?_)⟩
  rw [A.distribution hm,he,L1Loc.injection_ofFunction,L1Loc.injection_ofFunction]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [Pi.mul_apply,testProduct_apply,smul_eq_mul]
  ring

include A hm in
theorem size_le (hf : size b f ≠ ⊤) :
    size b (m * f) ≤ ENNReal.ofReal K * size b f := by
  obtain ⟨u,hu⟩ := ForcedStrip.Norms.finite_iff.mp hf
  rw [(A.smooth hm hu).size_eq,hu.size_eq,← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_mul ((norm_nonneg _).trans A.bound)]
  exact ENNReal.ofReal_le_ofReal (A.estimate u)

end Action

end Curvature.Initial.PlanarMultipliers
