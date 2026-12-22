import Curvature.Initial.ForcedStrip.SecondLapse.Weak.Basic
import Curvature.Initial.ForcedStrip.Forcing.JointEstimate.QFlux

/-!
# Multiplication of negative half-order fields by an ambient vector

Lemma 49.25 (`st:initial-angular:second-A`). Use (P3)(iv) for
both contraction with a vector and multiplication of a scalar by
a vector. The mixed bounds require the input class on almost
every leaf only. Each identity agrees on the actual Cartesian row.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondLapse
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (times)
open Norms (timeMeasure timeLp timeSup leafLp mixedLp stripSup stripLp leafH mixedH)
open FirstNormal.Bulk (Estimate)
open Forcing (MixedEstimate scalar_measurable mixed_combine)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Weak
open FirstNormal.Half (vector_coefficient multV innerPlan inner_plan smooth_components regular_smul)
open Forcing (scalar_components vector_components time_ae_le finite_time_ae)
open LapseMultipliers (scalar vector)
open Norms (components componentsH mixedComponents)
open Phase (coordinate)
open RicciCoordinates (form)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {V Z : Ambient → Ambient} {f : Ambient → ℝ}
    {A B : ℝ≥0∞}
local notation "S" => F.S w
local notation "C" => ENNReal.ofReal CL

theorem row_measurable (hZ : Regular S Z) :
    AEMeasurable (fun s => componentsH F w s (-1/2) (coordinate Z)) timeMeasure :=
  Finset.aemeasurable_fun_sum _ fun i _ =>
    Measurable.scalar_ae (VectorTrace.regular_component hZ i) _

include H

theorem inner_leaf {s : ℝ} (hs : s ∈ times 2) (hV : Regular S V)
    (hc : multV F g w V < ⊤) (hZ : Regular S Z)
    (ht : componentsH F w s (-1/2) (coordinate Z) < ⊤) :
    leafH F w s (-1/2) (fun x => form (g x) (V x) (Z x)) ≤
      C * multV F g w V * componentsH F w s (-1/2) (coordinate Z) := by
  have hv := vector_coefficient H hs hV
  obtain ⟨P⟩ := H.calculus.leaf.coefficient w s hs τ.vector τ.vector τ.scalar innerPlan
    (-1/2) (by norm_num) _ (smooth_components (hV.post vector.contDiff) s) (hv.trans_lt hc)
  rw [← scalar_components,← vector_components]
  have hfin : componentsH F w s (-1/2) (components (vector ∘ Z)) < ⊤ :=
    (vector_components F w s _ Z).trans_lt ht
  obtain ⟨z,hz⟩ := Leaf.finite_iff.mp hfin
  let t := fun j y => (vector (Z (F.X w (s,y))) j : ℂ)
  have he : Leaf.Charts t z := by
    refine ⟨fun i => ?_,hz⟩
    exact (((hZ.post vector.contDiff).post (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).post
      Complex.ofRealCLM.contDiff).smooth.comp_contDiff (F.chart w hs).1 (fun _ =>
        F.mem w ⟨hs,trivial⟩)
  refine le_trans ?_ ((P.smooth_estimate he).trans (mul_le_mul_left (mul_le_mul_right hv _) _))
  refine le_of_eq (Finset.sum_congr rfl fun i _ => congrArg (Norms.size (-1/2)) ?_)
  exact funext fun y => (inner_plan (g (F.X w (s,y))) (V (F.X w (s,y))) (Z (F.X w (s,y))) i).symm

theorem inner (hV : Regular S V) (hc : multV F g w V ≤ A)
    (hZ : Regular S Z) (hz : mixedComponents F w 2 (-1/2) (coordinate Z) ≤ B)
    (ha : A < ⊤) (hb : B < ⊤) :
    Half F w (fun x => form (g x) (V x) (Z x)) (C * A * B) := by
  have hr := (((H.ambient.joint_form F).restrict w).apply hV).apply hZ
  have hf := hz.trans_lt hb
  refine ⟨hr.smooth.continuousOn,(time_ae_le (Measurable.scalar_ae hr _) hf ?_).trans
    (mul_le_mul' (mul_le_mul_right hc C) hz)⟩
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc,
    finite_time_ae hf] with s hs ht
  exact inner_leaf H hs hV (hc.trans_lt ha) hZ ht

theorem smul (hV : Regular S V) (hc : multV F g w V ≤ A)
    (hf : Regular S f) (ht : mixedH F w 2 (-1/2) f ≤ B)
    (ha : A < ⊤) (hb : B < ⊤) :
    mixedComponents F w 2 (-1/2) (coordinate (f • V)) ≤ C * A * B := by
  have hr := regular_smul hf hV
  have hm := ht.trans_lt hb
  refine (time_ae_le (row_measurable hr) hm ?_).trans
    (mul_le_mul' (mul_le_mul_right hc C) ht)
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc,
    finite_time_ae hm] with s hs hst
  exact Forcing.JointEstimate.vector_negative H hs hV (hc.trans_lt ha) hf hst

end Weak
end Curvature.Initial.ForcedStrip.SecondLapse
