import Curvature.Initial.SelectedCartesian.Basic
import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Norm
import Curvature.Initial.LapseCoefficients.Projection

/-!
# Coordinate bounds from intrinsic first and second derivatives

Expand the tangent-independent slots in the metric frame at the
point, using all three Cartesian directions in both derivatives.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedCartesian
open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Γ grad form field)
open Sobolev (classicalGradient Gradient axis)
open PacketInput (H2real)
open DiagonalCaps (H1real)
open ForcedStrip (Low)
open Continuity (frame length dV)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open ForcedStrip.VectorTrace.Elliptic (frame_sq)

theorem sum3 {E : Type*} [NormedAddCommGroup E] (f : Gradient 3 E) {B : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ B) : ‖f‖ ≤ 3 * B := by
  refine le_trans (b := ∑ i, ‖f i‖) ?_
    ((Finset.sum_le_sum (s := Finset.univ) fun i _ => hf i).trans_eq (by simp))
  apply le_of_sq_le_sq _ (by positivity)
  rw [Sobolev.gradient_norm_sq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

theorem on_axes (L : Ambient →L[ℝ] Ambient) {B : ℝ} (h : ∀ i, ‖L (axis i)‖ ≤ B) (v : Ambient) :
    ‖L v‖ ≤ 3*B*‖v‖ := by
  conv_lhs => rw [← Sobolev.sum_coord_axis v,map_sum]
  refine (norm_sum_le ..).trans ?_
  simp only [map_smul,norm_smul]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul (PiLp.norm_apply_le v i) (h i) (norm_nonneg _) (norm_nonneg _)).trans_eq
      (by simp; ring)

theorem in_frame {A : RicciCoordinates.Mat 3} (hp : A.PosDef) (hc : EntireGraph.Comparable A)
    (L : Ambient →L[ℝ] Ambient) {B : ℝ} (h : ∀ i, ‖L (frame A i)‖ ≤ B) (v : Ambient) :
    ‖L v‖ ≤ 6 * B * ‖v‖ := by
  have hh (i : Fin 3) : ‖form A (frame A i) v‖ ≤ 2 * ‖v‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.norm_eq_abs,sq_abs,RicciCoordinates.form_symm
      (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian)]
    refine (Finset.single_le_sum (f := fun j => form A v (frame A j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans ?_
    rw [frame_sq hp,ForcedStrip.LapseMultipliers.length_sq hp]
    exact (hc v).2.trans (by nlinarith [sq_nonneg ‖v‖])
  conv_lhs => rw [← Continuity.frame_resolution hp v,map_sum]
  refine (norm_sum_le ..).trans ?_
  simp only [map_smul,norm_smul]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul (hh i) (h i) (norm_nonneg _) (by positivity)).trans_eq (by simp; ring)

variable {M : Double.Metric} {x : Ambient} (hx : x ∈ M.Ω)
    (hc : EntireGraph.Comparable (M.g x)) (V : Ambient → Ambient)

include hx hc

theorem first_at (Y : Ambient) :
    ‖M.nabla V x Y‖ ≤ 12 * firstLength M V x * ‖Y‖ := by
  refine (in_frame (M.positive x hx) hc (M.nabla V x)
    (B := 2 * firstLength M V x) (fun i => ?_) Y).trans_eq (by ring)
  refine (LapseCoefficients.euclidean hc _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j =>
    M.length x (M.nabla V x (frame (M.g x) j))^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem second_at (U Y : Ambient) :
    ‖second M V x U Y‖ ≤ 72 * secondLength M V x * ‖U‖ * ‖Y‖ := by
  let L := M.nabla V x
  let A (a : Ambient) := fderiv ℝ (M.nabla V) x a + (M.Γ x a).comp L - L.comp (M.Γ x a)
  let B := (fderiv ℝ (M.nabla V) x).flip Y + (M.Γ x).flip (L Y) - L.comp ((M.Γ x).flip Y)
  let e := frame (M.g x)
  let s := secondLength M V x
  have hi (i j : Fin 3) : ‖A (e i) (e j)‖ ≤ 2 * s := by
    let F (i j) := M.length x (second M V x (e i) (e j)) ^ 2
    refine (LapseCoefficients.euclidean hc _).trans
      (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by norm_num))
    exact (Finset.single_le_sum (f := F i) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun l => ∑ k, F l k)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hb (i : Fin 3) : ‖B (e i)‖ ≤ 6 * (2*s) * ‖Y‖ :=
    in_frame (M.positive x hx) hc (A (e i)) (hi i) _
  exact (in_frame (M.positive x hx) hc B hb U).trans_eq
    (by change _ = 72 * s * ‖U‖ * ‖Y‖; ring)

end Curvature.Initial.SelectedCartesian
