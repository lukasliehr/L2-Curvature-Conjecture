import Curvature.Graph.Heights.Conjugation.Operator
import Curvature.Graph.Heights.Conjugation.Hessian
import Curvature.Graph.Heights.Conjugation.Equation

/-!
# Local conjugation for the moving-label argument

Step 2 of `st:fd030-3:heights`. A coefficient defined only on
symmetric Hessians gives a smooth local operator on the full open
domain of admissible parameters. Its value almost everywhere is
the original coefficient applied to the conjugated symmetric form.
-/

open Filter MeasureTheory Set TopologicalSpace IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Heights.Conjugation
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 500000

set_option backward.isDefEq.respectTransparency false

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {L : Layout Y p.r p.R p.N} {S : Selection p L}
    {i : Index S} (P : Ball S i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E →L[ℝ] C(P.K,ℝ)) (J : E →L[ℝ] C(P.K,Slope)) (T : E →L[ℝ] Lp Hess 4 P.μ)

variable {W : Set First} {A : First → SymHess →L[ℝ] ℝ} {B : First → ℝ}
    (hW : IsOpen W) (hA : ContDiffOn ℝ ∞ A W) (hB : ContDiffOn ℝ ∞ B W)

include hW hA hB

theorem symmetric_operator_smooth :
    ContDiffOn ℝ ∞ (operator P V J T (extend A) B) (domain P V J W) :=
  operator_smooth P V J T hW (extend_smooth hA) hB

theorem symmetric_operator_ae {z : Params E} (hz : z ∈ domain P V J W)
    (ht : ∀ᵐ x ∂P.μ, ∀ a b, T z.2 x a b = T z.2 x b a) :
    ∀ᵐ x ∂P.μ, ∀ hx : x ∈ P.K,
      let r := first P (raw P V J z ⟨x,hx⟩)
      operator P V J T (extend A) B z x = A r (symmetricLp P V J T z x) + B r := by
  filter_upwards [operator_ae P V J T hW (extend_smooth hA) hB hz,
    symmetricLp_ae P V J T hz ht,ht] with x hx hq hs
  intro hk
  let j := J z.2 ⟨x,hk⟩
  have he : symmetricLp P V J T z x =
      ⟨adjusted P z.1.2 x j (T z.2 x),adjusted_symmetric P z.1.2 x j hs⟩ :=
    Subtype.ext (hq hk)
  rw [hx hk,he,expression_symmetric P A B _ _ _ _ _ hs]
  rfl

end Curvature.Graph.Heights.Conjugation
