import Curvature.Initial.ProfileNormalization.Estimate

/-!
# Normalizing the selected scalar profile

Lemma `st:scalar-assembly:selected-packet:words`. One enlarged
constant covers both quantitative symbol tests and the original
real profile estimates. It is chosen independently of the size.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Real Matrix.Norms.Frobenius Manifold
noncomputable section

namespace Curvature.Initial.SmoothProfile
open Angular (Sphere Space planeAt)
open PacketInput (Parameters Input Word)
open StructuredSymbol (Symbol S1 S3 gradientSize mixedSize)
open CapArea (frame)
open Sobolev (classicalGradient Gradient Hs axis)
open Optical.NormalData (plus)
open AngularChain (d)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
local notation "A" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)

namespace BoundsBeforeNormalization
variable {P : Parameters} {ε C : ℝ} {D : Input P ε} {W : Word}
    (h : BoundsBeforeNormalization D W C)

include h

theorem finish : Sizes D W (normalizedCost C) := by
  have hc : C ≤ normalizedCost C := by unfold normalizedCost; linarith [h.one]
  have hv := mul_le_mul_of_nonneg_right hc (posV D W).le
  have he := mul_le_mul_of_nonneg_right hc D.small.1.le
  have he' := ENNReal.ofReal_le_ofReal he
  exact {
    one := h.one.trans hc
    domain := h.domain
    smooth := h.smooth
    off := h.off
    background := fun w => (h.background w).trans hv
    value := fun x w => (h.value x w).trans hv
    low := fun x w => (h.low x w).trans he
    angular := fun x w => (h.angular x w).trans he
    mixed := fun w => (h.mixed w).trans he'
    two := fun w => (h.two w).trans he'
    four := fun w => (h.four w).trans he'
    leaf := fun w => (h.leaf w).trans he'
    hessian := fun w => (h.hessian w).trans he'
    normalized := ⟨h.symbol,h.symbol_smooth,fun x w => (h.symbol_eq (x,w)).trans
      (changeScale_apply ..),fun _ => changeScale_apply ..,fun _ _ => changeScale_apply ..,
      h.size_one,h.size_three⟩ }

end BoundsBeforeNormalization
end Curvature.Initial.SmoothProfile
