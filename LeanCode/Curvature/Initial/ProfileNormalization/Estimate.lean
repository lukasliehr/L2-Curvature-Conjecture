import Curvature.Initial.ProfileNormalization.Spatial
import Curvature.Initial.ProfileNormalization.Mixed
import Curvature.Initial.ProfileNormalization.Size

/-!
# The derivative and trace tests for normalized symbols

Lemma `st:scalar-assembly:selected-packet:words`. The bound for
the metric second norm includes the density change from Cartesian
volume. The leaf estimate uses the pointwise representative of
the original derivative on every level.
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

theorem grad_estimate (w : Sphere) {p : ℝ≥0∞}
    (hm : eLpNorm (classicalGradient (spatial D W w)) p D.geometry.volumeG ≤ ENNReal.ofReal (C * ε)) :
    eLpNorm (gradientSize D.geometry.metric (h.symbol.r w)) p D.geometry.volumeG ≤
      2 * ENNReal.ofReal (C * ε / W.V ε) := by
  have hv := posV D W
  refine ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall (h.grad w)) p).trans
    (mul_le_mul_right hm _)).trans_eq ?_
  rw [div_eq_inv_mul,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (W.V ε)⁻¹),mul_assoc]

theorem grad_two (w : Sphere) :
    eLpNorm (gradientSize D.geometry.metric (h.symbol.r w)) 2 D.geometry.volumeG ≤
      8 * ENNReal.ofReal (C * ε / W.V ε) := by
  have hv := posV D W
  refine (PacketSobolev.to_metric D.geometry (by norm_num) _).trans ?_
  have hi := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume) (.of_forall (h.grad w)) 2
  refine (mul_le_mul_right (hi.trans (mul_le_mul_right (h.two w) _)) _).trans_eq ?_
  rw [div_eq_inv_mul,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (W.V ε)⁻¹)]
  ring

theorem grad_leaf (w : Sphere) :
    StructuredSymbol.traceGradient D.geometry h.symbol w ≤
      2 * ENNReal.ofReal (C * ε / W.V ε) := by
  have hv := posV D W
  refine iSup_le fun s => ?_
  have hh (y : D.geometry.level w s) := h.grad w y.val
  have hb := (le_iSup (fun t => eLpNorm (fun x : D.geometry.level w t =>
    classicalGradient (spatial D W w) x.val) 2 (D.geometry.area w t)) s).trans (h.leaf w)
  refine ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := D.geometry.area w s)
    (f := fun x => gradientSize D.geometry.metric (h.symbol.r w) x.val)
    (g := fun x => classicalGradient (spatial D W w) x.val) (.of_forall hh) 2).trans
    (mul_le_mul_right hb _)).trans_eq ?_
  rw [div_eq_inv_mul,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (W.V ε)⁻¹),mul_assoc]

theorem hess_two (w : Sphere) :
    eLpNorm ((D.geometry.phase w).complexSize (h.symbol.r w)) 2 D.geometry.volumeG ≤
      ENNReal.ofReal (C * ε / W.V ε) := by
  have hv := posV D W
  refine ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall (h.hess w)) 2).trans
    (mul_le_mul_right (h.hessian w) _)).trans_eq ?_
  rw [div_eq_inv_mul,ENNReal.ofReal_mul (by positivity : 0 ≤ (W.V ε)⁻¹)]

theorem size_three : S3 D.geometry h.symbol (normalizedCost C * ε / W.V ε) := by
  intro w
  obtain ⟨q,hq,hb⟩ := h.angular_weak w
  refine ⟨q,hq,(add_le_add (add_le_add (add_le_add (add_le_add (h.grad_two w)
    (h.grad_estimate w (h.four w))) (h.grad_leaf w)) (h.hess_two w)) hb).trans ?_⟩
  rw [normalizedCost,mul_assoc,mul_div_assoc (64:ℝ),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 64),
    ENNReal.ofReal_ofNat]
  generalize ENNReal.ofReal (C * ε / W.V ε) = a
  refine le_trans (b := 45 * a) (le_of_eq (by ring)) (mul_le_mul_left (by norm_num) _)

end BoundsBeforeNormalization
end Curvature.Initial.SmoothProfile
