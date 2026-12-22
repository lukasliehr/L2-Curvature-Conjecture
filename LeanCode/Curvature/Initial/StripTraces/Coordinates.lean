import Curvature.Initial.StripTensor.Basic
import Curvature.Initial.StripParabolic.Transport
import Curvature.Initial.Incoming.Trace
import Curvature.Initial.ForcedStrip.Norms.Representative
import Curvature.Initial.ForcedStrip.Volume.Chart

/-!
# Changing the Cartesian frame of the half-order trace
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.StripTraces
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open RicciCoordinates (Mat)
open Local (rotate)
open Continuity (times box region dV)
open ForcedStrip
open ForcedStrip.Norms (leafH components componentsH count stripLp timeSup)
open FirstOrder (Trace tensorCost traceSize stripVolume)
open FirstOrder.Tensor (entry derivSize)
open StripTensor (rotateField)
open StripParabolic.Transport (position)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε d : ℝ} {g k : Field} {F : Phase} {w : Sphere} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    {r t : ℕ} {T : Ambient → AmbientTensor r t}

variable {f : Label → ℝ} (he : EqOn (F.f w) f (box 2))

theorem change_entry (Q : Mat 3) (a : AmbientTensor r t) (I : ForcedStrip.Slot r t) :
    Norms.change Qᵀ Qᵀ a I = Tensor.act Qᵀ Q (entries a) I.1 I.2 := by
  rw [Norms.change_apply,Fintype.sum_prod_type,Tensor.act_apply]
  rfl

include he

theorem leaf_entry {s : ℝ} (hs : s ∈ times 2) (T : Ambient → AmbientTensor r t)
    (I : ForcedStrip.Slot r t) (y : Plane) :
    Norms.change (F.Q w)ᵀ (F.Q w)ᵀ (T (F.X w (s,y))) I =
      entry (rotateField (F.Q w) T) (0,I) (Φ f (s,y)) := by
  rw [position he (show (s,y) ∈ box 2 from ⟨hs,trivial⟩),change_entry]
  rfl

theorem change_trace {z : FirstOrder.Tensor.Slot 1 r t → Trace 2}
    (hz : FirstOrder.Represents 2 f (entry (rotateField (F.Q w) T)) z) :
    F.traceNorm w T ≤ ENNReal.ofReal (count r t) * traceSize z := by
  refine iSup₂_le fun s hs => ?_
  have hi : ((F.Q w)ᵀ)ᵀ * (F.Q w)ᵀ = 1 := by
    rw [transpose_transpose]
    exact mul_eq_one_comm.mp (F.orthogonal w)
  refine (Norms.change_both hi F w s (1/2) T).2.trans (mul_le_mul_right ?_ _)
  let a : times 2 := ⟨s,hs⟩
  refine le_iSup_of_le a ?_
  change (∑ i, leafH F w s (1/2) (components _ i)) ≤
    ∑ i : FirstOrder.Tensor.Slot 1 r t, ‖z i a‖ₑ
  conv_rhs => rw [Fintype.sum_prod_type,Fin.sum_univ_one]
  refine Finset.sum_le_sum fun I _ => ?_
  change Norms.size (1/2) (fun y =>
    (Norms.change (F.Q w)ᵀ (F.Q w)ᵀ (T (F.X w (s,y))) I : ℂ)) ≤ _
  simp_rw [leaf_entry he hs]
  exact Incoming.half_scalar (hz (0,I) a)

theorem incoming (hT : ∀ x ∈ F.P w (-2), T x = 0)
    (i : FirstOrder.Tensor.Slot 1 r t) (y : Plane) :
    entry (rotateField (F.Q w) T) i (Φ f (-2,y)) = 0 := by
  have hs : (-2:ℝ) ∈ times 2 := left_mem_Icc.mpr (by norm_num)
  have hy : (-2,y) ∈ box 2 := ⟨hs,trivial⟩
  have hz := hT _ ⟨F.mem w hy,F.u_X w hy⟩
  have he' : i = (0,i.2) := Prod.ext (Subsingleton.elim ..) rfl
  conv_lhs => rw [he']
  rw [← leaf_entry he hs,hz]
  simp [Norms.change_apply]

end Curvature.Initial.StripTraces
