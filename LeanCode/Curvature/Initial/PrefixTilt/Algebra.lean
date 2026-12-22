import Curvature.Initial.PrefixTilt.Morrey
import Curvature.Alignment.MatrixRoots.Comparison

/-!
# From a tilted normal to the metric and frame

For `st:PI-regx:forced-strip:tilt`, orthogonality to each lifted
coordinate direction recovers the slope. Use the slope cap once
in the quadratic part of the induced metric. The polar frame is
evaluated in the original axes, with no change of its index.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PrefixTilt
open Parabolic.Graph (Field Ambient Label Plane Φ speed labels)
open Continuity (times box region bulk leafSup Prefix gradLength tangentLength thetaLength)
open SpatialBounds (thetaSize firstLength secondLength normalError partialLength)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open FirstOrder (stripVolume)
open FirstOrder.Metric (metricCost metricCost_nonneg)
open Sobolev (axis)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε b c : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

open Parabolic.Graph (X N form_bound form_N_self form_N_X form_one form_sub gamma_difference)
open Continuity (Prepared frame invRoot)
open scoped RealInnerProductSpace
open Alignment.MatrixRoots (inverse_root_estimate)

variable {G : Mat 3} {p : Plane} {D : ℝ}

theorem form_error (hg : ‖euclideanOperator (G-1)‖ ≤ D) {u v : Ambient}
    (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) : |form (G-1) u v| ≤ 4 * D := by
  have hd := (norm_nonneg _).trans hg
  exact (form_bound _ _ _).trans ((mul_le_mul hg
    (mul_le_mul hu hv (norm_nonneg _) (by norm_num)) (by positivity) hd).trans_eq (by ring))

theorem slope_bound (hg : ‖euclideanOperator (G-1)‖ ≤ D) (hG : G.PosDef)
    (hu : ‖N G p‖ ≤ 2) (hp : ‖p‖ ≤ 1) :
    ‖p‖ ≤ 2 * (2 * ‖N G p - axis 2‖ + 4*D) := by
  have hD := (norm_nonneg _).trans hg
  have he (i : Fin 2) : |p i| ≤ 2 * ‖N G p - axis 2‖ + 4*D := by
    have hi := ConnectionTrace.X_le hp i
    have hh := form_error hg hu hi
    rw [form_sub,form_N_X hG,form_one,zero_sub,abs_neg] at hh
    have ha := (abs_real_inner_le_norm (N G p - axis 2) (X p i)).trans
      (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
    rw [inner_sub_left,real_inner_comm (X p i) (axis 2),
      show ⟪X p i,axis 2⟫ = p i by simp [axis,EuclideanSpace.inner_single_right,Parabolic.Graph.X]] at ha
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hh).1,(abs_le.mp hh).2]
  refine le_trans (b := ∑ i, |p i|) ?_ ?_
  · apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun i => |p i|) (fun _ _ => abs_nonneg _)
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)).trans_eq (by simp; ring)

theorem gamma_bound (hg : ‖euclideanOperator (G-1)‖ ≤ D) (hp : ‖p‖ ≤ 1) :
    ‖Parabolic.Graph.gamma G p - 1‖ ≤ 2 * (‖p‖ + 4*D) := by
  have hD := (norm_nonneg _).trans hg
  have he (i j : Fin 2) : |(Parabolic.Graph.gamma G p - 1) i j| ≤ ‖p‖ + 4*D := by
    have hh : form (Parabolic.Graph.gamma G p - 1) (axis i) (axis j) =
        (Parabolic.Graph.gamma G p - 1) i j := RicciCoordinates.form_axis ..
    rw [← hh,gamma_difference,Parabolic.Graph.lift_axis,Parabolic.Graph.lift_axis]
    refine (abs_add_le ..).trans (add_le_add ?_
      (form_error hg (ConnectionTrace.X_le hp i) (ConnectionTrace.X_le hp j)))
    rw [abs_mul]
    have hi (k : Fin 2) : |⟪p,axis k⟫| ≤ ‖p‖ := by
      simpa only [Sobolev.norm_axis,mul_one] using abs_real_inner_le_norm p (axis k)
    exact (mul_le_of_le_one_left (abs_nonneg _) ((hi i).trans hp)).trans (hi j)
  exact le_of_sq_le_sq ((ConnectionTrace.matrix_sq he).trans_eq (by ring)) (by positivity)

theorem frame_error (H : Prepared C ε g k) (x : Ambient) (i : Fin 3) :
    ‖frame (g x) i - axis i‖ ≤ 3*C*ε := by
  let A := Einstein.symmetric (g x) (H.toData.metric_symm x)
  have he : A ∈ Alignment.MatrixRoots.interval 3 (1/2) 2 := by
    intro v
    rw [← Parabolic.Graph.form_dot]
    exact H.bounds x v
  have hp : A ∈ Alignment.MatrixRoots.cone 3 := H.positive x
  have hr : ‖euclideanOperator (invRoot (g x) - 1)‖ ≤ ‖euclideanOperator (g x - 1)‖ := by
    have hh := inverse_root_estimate he
    rw [Alignment.MatrixRoots.invRoot_eq hp] at hh
    exact hh
  have hv : frame (g x) i - axis i = euclideanOperator (invRoot (g x) - 1) (axis i) := by
    change _ = (invRoot (g x) - 1).toEuclideanLin (axis i)
    rw [map_sub,LinearMap.sub_apply]
    change _ = euclideanOperator (invRoot (g x)) (axis i) - euclideanOperator 1 (axis i)
    rw [euclideanOperator_one,frame]
  rw [hv]
  exact ((euclideanOperator _).le_opNorm _).trans
    (by rw [Sobolev.norm_axis,mul_one]; exact hr.trans (H.op_bound x))

theorem original_error (H : Prepared C ε g k) (x v r : Ambient) (i : Fin 3) (hv : ‖v‖ ≤ 2) :
    |form (g x) v (frame (g x) i) - r i| ≤ 6 * (3*C*ε) + ‖v-r‖ := by
  have hF := frame_error H x i
  have hE : ‖frame (g x) i‖ ≤ 2 := by
    have ht := (H.bounds x (frame (g x) i)).1
    rw [frame,Continuity.frame_pairing (H.positive x),real_inner_self_eq_norm_sq,
      Sobolev.norm_axis] at ht
    unfold frame
    nlinarith
  have h₁ := form_error (H.op_bound x) hv hE
  rw [form_sub,form_one] at h₁
  have h₂ := (abs_real_inner_le_norm v (frame (g x) i - axis i)).trans
    (mul_le_mul hv hF (norm_nonneg _) (by norm_num))
  rw [inner_sub_right] at h₂
  have h₃ := abs_real_inner_le_norm (v-r) (axis i)
  rw [inner_sub_left,Sobolev.norm_axis,mul_one,
    show ⟪r,axis i⟫ = r i by simp [axis,EuclideanSpace.inner_single_right]] at h₃
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

end Curvature.Initial.PrefixTilt
