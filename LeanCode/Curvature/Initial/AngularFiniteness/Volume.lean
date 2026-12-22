import Curvature.Initial.AngularFiniteness.Decay
import Curvature.Initial.FirstOrder.Chart
import Curvature.Initial.ForcedStrip.Volume.Chart

/-!
# Bulk square integrability of decaying fields

Use the height agreement on the closed slab to identify the set
in the fixed axes. The plane majorant depends only on the foot,
so no regularity of the dominated scalar function is needed.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.AngularFiniteness
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box dV)
open ForcedStrip (Phase Direction S2 AmbientTensor)
open ForcedStrip.Norms (leafH mixedH horizontal mixedComponents componentsH
  timeLp timeSup timeMeasure stripLp stripSup)
open Sobolev (axis)
open RicciCoordinates (Mat form)
open AngularDecay (Rapid)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

open Local (rotate)
open Continuity (region)
open Continuity.GeometricRotation (axes volume_map)
open ForcedStrip.Volume (image closed)
open Parabolic.Continuation.Weight (smooth)

variable {C ε : ℝ} {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f dt : Label → ℝ}
    (hm : GraphMeasures.Data 2 (rotate (F.Q w) g) f dt)
    (hf : EqOn (F.f w) f (box 2))

include hm hf

theorem majorant_two :
    stripLp F g w 2 (power (-2) ∘ F.foot w) < ⊤ := by
  let L := axes (F.orthogonal w)
  let A := power (-2) ∘ F.foot w
  have he : region 2 (F.f w) = region 2 f := by
    refine Set.EqOn.image_eq ?_
    intro z hz
    rw [Φ,Φ,hf hz]
  have hv := (volume_map (F.orthogonal w) g).restrict_image_emb L.measurableEmbedding
    (region 2 f)
  have hc : Continuous (A ∘ L) :=
    ((smooth _).continuous.comp (EntireGraph.foot_smooth _).continuous).comp
      (Local.iso (F.orthogonal w)).continuous
  have ht : (A ∘ L) ∘ Φ f = fun z : Label => power (-2) z.2 :=
    funext fun z => congrArg (power (-2)) (EntireGraph.foot_right (F.orthogonal w) z.2 (f z))
  have hi := MeasurableScale.majorant.comp_snd (volume.restrict (times 2))
  rw [← MeasurableScale.box_product] at hi
  rw [stripLp,ForcedStrip.Volume.image,he,← Transport.norm hv 2 A]
  refine (FirstOrder.product_upper hm hc.continuousOn (by norm_num)).trans_lt
    (ENNReal.mul_lt_top (by norm_num) ?_)
  rw [ht]
  exact hi.2

theorem bulk {u : Ambient → ℝ} (h : Decay F w u) : stripLp F g w 2 u < ⊤ := by
  obtain ⟨K,_,hk⟩ := h
  have he : ∀ᵐ x ∂(dV g).restrict (F.S w),
      ‖u x‖ ≤ K * ‖(power (-2) ∘ F.foot w) x‖ := by
    filter_upwards [ae_restrict_mem (closed w F).measurableSet] with x hx
    obtain ⟨z,hz,rfl⟩ := hx
    rw [Function.comp_apply,F.foot_X,Real.norm_of_nonneg (power_pos _ _).le]
    exact hk z hz
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul he 2).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (majorant_two hm hf))

end Curvature.Initial.AngularFiniteness
