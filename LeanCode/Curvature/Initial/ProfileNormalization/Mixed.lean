import Curvature.Initial.ProfileNormalization.Raise

/-!
# The angular weak derivatives of the normalized symbol

Lemma `st:scalar-assembly:selected-packet:words`. Use the weak
gradient provided by the physical H¹ class of each normalized slot.
Its second norm is bounded by the first-order Fourier norm.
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

open Sobolev (L2Class HasWeakGradient)

namespace BoundsBeforeNormalization
variable {P : Parameters} {ε C : ℝ} {D : Input P ε} {W : Word}
    (h : BoundsBeforeNormalization D W C)

include h

theorem slot_gradient (w : Sphere) (i : Fin 2) :
    ∃ G : L2Class 3 (Gradient 3 ℂ), HasWeakGradient ⊤ (h.symbol.dr w (frame w i)) G ∧
      eLpNorm G 2 volume ≤ ENNReal.ofReal (C * ε / W.V ε) := by
  obtain ⟨u,hu,hn⟩ := h.slot_class w i
  obtain ⟨G,hG⟩ := Hs.exists_gradient u
  have hm := (Lp.memLp _).ae_eq hu
  refine ⟨G,⟨(hm.locallyIntegrable (by norm_num)).locallyIntegrableOn _,
      fun j => (hG.2 j).congr (ae_restrict_of_ae hu) .rfl⟩,?_⟩
  have hh : ‖G‖ ≤ ‖u‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Hs.norm_one_sq hG]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [← Lp.enorm_def,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hh.trans hn)

theorem angular_weak (w : Sphere) :
    ∃ q : Fin 2 → Space → Gradient 3 ℂ,
      (∀ i, HasWeakGradient ⊤ (h.symbol.dr w (frame w i)) (q i)) ∧
      eLpNorm (mixedSize D.geometry.metric q) 2 D.geometry.volumeG ≤
        32 * ENNReal.ofReal (C * ε / W.V ε) := by
  choose q hq hn using h.slot_gradient w
  refine ⟨fun i => ⇑(q i),hq,?_⟩
  let g := fun i x => ‖q i x‖
  have hh : eLpNorm (g 0 + g 1) 2 volume ≤
      ENNReal.ofReal (C * ε / W.V ε) + ENNReal.ofReal (C * ε / W.V ε) := by
    refine (eLpNorm_add_le (Lp.aestronglyMeasurable (q 0)).norm
      (Lp.aestronglyMeasurable (q 1)).norm (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
    rw [eLpNorm_norm,eLpNorm_norm]
    exact add_le_add (hn _) (hn _)
  have he (x : Space) :
      ‖mixedSize D.geometry.metric (fun i => ⇑(q i)) x‖ ≤ 4 * ‖(g 0 + g 1) x‖ := by
    rw [Pi.add_apply,Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact Metric.mixed_le D.geometry x _
  refine (PacketSobolev.to_metric D.geometry (by norm_num) _).trans
    ((mul_le_mul_right ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall he) 2).trans
      (mul_le_mul_right hh _)) _).trans_eq ?_)
  rw [ENNReal.ofReal_ofNat]
  ring

end BoundsBeforeNormalization
end Curvature.Initial.SmoothProfile
