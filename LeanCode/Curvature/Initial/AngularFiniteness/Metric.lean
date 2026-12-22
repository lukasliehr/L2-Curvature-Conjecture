import Curvature.Initial.AngularFiniteness.Decay
import Curvature.Initial.ForcedStrip.Norms.Comparison
import Curvature.Initial.ForcedStrip.Geometry.Tangent
import Curvature.Initial.Continuity.Frame

/-!
# Metric factors on a normalized graph

The metric bounds of the prepared pair control the two moving
frames. The covariant two-tensors need only the inverse root,
which is the matrix of the three ambient frame vectors.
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

open Continuity (Prepared length frame invRoot)
open ForcedStrip.Norms (length_nonneg change change_le change_apply matrix_apply
  norm_le_sum sum_le_norm count dual cost cost_nonneg)

variable {C ε : ℝ} {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (hp : Prepared C ε g k)

include hp

theorem length_le (x u : Ambient) : length (g x) u ≤ 2 * ‖u‖ :=
  Real.sqrt_le_iff.mpr ⟨by positivity,(hp.bounds x u).2.trans (by nlinarith [sq_nonneg ‖u‖])⟩

theorem unit_le (x u : Ambient) (h : form (g x) u u = 1) : ‖u‖ ≤ 2 := by
  have hh := (hp.bounds x u).1
  rw [h] at hh
  nlinarith

theorem frame_le (x : Ambient) (i : Fin 3) : ‖frame (g x) i‖ ≤ 2 := by
  apply unit_le hp
  rw [frame,Continuity.frame_pairing (hp.positive x),real_inner_self_eq_norm_sq,
    Sobolev.norm_axis,one_pow]

theorem leaf_le (F : Phase) (w : Sphere) (x : Ambient) (hx : x ∈ F.S w) (i : Fin 2) :
    ‖F.leafFrame g w x i‖ ≤ 2 := by
  exact unit_le hp x _ ((F.frame_pair hp.positive w hx i i).trans (if_pos rfl))

theorem invRoot_le (x : Ambient) (i j : Fin 3) : |invRoot (g x) i j| ≤ 2 := by
  have he : frame (g x) j i = invRoot (g x) i j := by
    simp [frame,euclideanOperator_apply,Sobolev.axis]
  rw [← he]
  exact (PiLp.norm_apply_le _ _).trans (frame_le hp x j)

theorem tensor_le (x : Ambient) (T : AmbientTensor 0 2) :
    ForcedStrip.Norms.length (g x) T ≤ (cost 0 2 * count 0 2) * ‖T‖ := by
  let A := invRoot (g x)
  have he : change (dual (g x)) A T = change A A T := by
    ext I
    simp [change_apply,matrix_apply]
  change ‖change (dual (g x)) A T‖ ≤ _
  rw [he,mul_assoc]
  have hc : ‖change A A T‖ ≤ cost 0 2 * ∑ i, |T i| := by
    refine (norm_le_sum _).trans ((Finset.sum_le_sum fun i _ =>
      change_le (invRoot_le hp x) (invRoot_le hp x) T i).trans_eq ?_)
    simp [cost,count,mul_assoc]
  exact hc.trans (mul_le_mul_of_nonneg_left (sum_le_norm T) (cost_nonneg _ _))

theorem length_decay {A : Ambient → Ambient} (h : Decay F w A) :
    Decay F w (fun x => length (g x) (A x)) := by
  refine h.dominated (by norm_num : (0:ℝ) ≤ 2) fun x _ => ?_
  rw [Real.norm_of_nonneg (show 0 ≤ length (g x) (A x) from Real.sqrt_nonneg _)]
  exact length_le hp x _

theorem tensor_decay {T : Ambient → AmbientTensor 0 2} (h : Decay F w T) :
    Decay F w (Phase.tensorLength g T) := by
  have hn : 0 ≤ count 0 2 := Nat.cast_nonneg _
  refine h.dominated (mul_nonneg (cost_nonneg 0 2) hn) fun x _ => ?_
  rw [Phase.tensorLength,Real.norm_of_nonneg (length_nonneg _ _)]
  exact tensor_le hp x _

theorem vector_sup {A : Ambient → Ambient} {e : Ambient}
    (h : Decay F w (fun x => A x - e)) :
    stripSup F w (fun x => length (g x) (A x)) < ⊤ := by
  obtain ⟨K,_,hk⟩ := h.bounded
  refine lt_of_le_of_lt (iSup_le fun x => iSup_le fun hx => ?_)
    (ENNReal.ofReal_lt_top (r := 2 * (K + ‖e‖)))
  dsimp only
  rw [← ofReal_norm,Real.norm_of_nonneg (show 0 ≤ length (g x) (A x) from Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((length_le hp _ _).trans (mul_le_mul_of_nonneg_left ?_
    (by norm_num)))
  exact (norm_le_norm_sub_add (A x) e).trans (add_le_add (hk x hx) le_rfl)

end Curvature.Initial.AngularFiniteness
