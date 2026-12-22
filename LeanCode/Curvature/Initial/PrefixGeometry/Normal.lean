import Curvature.Initial.ConnectionTrace.Array
import Curvature.Initial.PrefixTilt.Basic
import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Norm
import Curvature.Parabolic.Graph.Identities.Shape.Normal
import Curvature.Initial.GraphMeasures.Bounds

/-!
# The vertical and horizontal components of a graph normal

Lemma `st:fd067-2:geometry`. The vertical covector component is
the reciprocal of the graph weight. Pair the unit normal against
its difference from the vertical axis to control this component
directly. The horizontal covector components then use the slope.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal InnerProductSpace Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PrefixGeometry
open Parabolic.Graph (Field Ambient Plane Label Φ metric weight slope)
open RicciCoordinates (Mat form grad)
open Sobolev (axis)
open Local (rotate)
open Continuity (times box a bulk leafSup gradLength thetaLength tangentLength)
open SpatialBounds (induced thetaSize Bγ gammaChange gammaConnection planeSup normalError pointError Geometry geometricSum BγSize)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
open Parabolic.Graph (form_N form_N_self form_N_vertical W_pos)
open Continuity (length)

open ForcedStrip.VectorTrace.Elliptic (form_le)
open Parabolic.Graph (q N W)
variable {b : ℝ} {g : Field} {f dt : Label → ℝ} {w : Label}

theorem vertical {G : Mat 3} (hp : G.PosDef) (p : Plane) :
    |form G (N G p) (axis 2) - 1| ≤ length G (N G p - axis 2) := by
  have hn : length G (N G p) = 1 := by rw [length,form_N_self hp,Real.sqrt_one]
  have h := form_le hp (N G p) (N G p - axis 2)
  rw [map_sub,form_N_self hp,hn,one_mul,abs_sub_comm] at h
  exact h

theorem horizontal {G : Mat 3} (hp : G.PosDef) (p : Plane) (i : Fin 2) :
    |form G (N G p) (axis i.castSucc)| = (W G p)⁻¹ * |p i| := by
  have he : ⟪q p,axis i.castSucc⟫_ℝ = -p i := by
    rw [Sobolev.axis,EuclideanSpace.inner_single_right]
    simp [q]
  rw [form_N hp,he,abs_mul,abs_neg,abs_of_pos (inv_pos.mpr (W_pos hp _))]

variable (h : GraphMeasures.Data b g f dt) (hw : w ∈ box b)
include h

theorem vertical_bound :
    |form (g (Φ f w)) (Parabolic.Graph.normal g f w) (axis 2) - 1| ≤ normalError g f w :=
  vertical (h.definite _) _

theorem inverse_le : (weight g f w)⁻¹ ≤ 2 := by
  let G := g (Φ f w)
  have he := form_le (h.definite (Φ f w)) (N G (slope f w)) (axis (Fin.last 2))
  rw [form_N_vertical (h.definite _),length,form_N_self (h.definite _),Real.sqrt_one,one_mul] at he
  refine (le_abs_self _).trans (he.trans ?_)
  apply Real.sqrt_le_iff.mpr
  have hu := (h.bounds (Φ f w) (axis (Fin.last 2))).2
  rw [Sobolev.norm_axis] at hu
  exact ⟨by norm_num,hu.trans (by norm_num)⟩


theorem horizontal_bound :
    (∑ i : Fin 2, |form (g (Φ f w)) (Parabolic.Graph.normal g f w) (axis i.castSucc)|) ≤
      4 * ‖slope f w‖ := by
  refine (ConnectionTrace.sum₂ (A := 2 * ‖slope f w‖) fun i => ?_).trans_eq (by ring)
  rw [Parabolic.Graph.normal,horizontal (h.definite _)]
  exact mul_le_mul (inverse_le h (w := w)) (PiLp.norm_apply_le (slope f w) i) (abs_nonneg _) (by norm_num)

include hw

theorem weight_bound : |weight g f w - 1| ≤ 2 * normalError g f w := by
  have hh : 0 < weight g f w := W_pos (h.definite _) _
  have he : |(weight g f w)⁻¹ - 1| ≤ normalError g f w := by
    change |(W (g (Φ f w)) (slope f w))⁻¹ - 1| ≤ _
    rw [← form_N_vertical (h.definite _)]
    exact vertical_bound h
  have hv : |weight g f w - 1| = weight g f w * |(weight g f w)⁻¹ - 1| := by
    have he' := abs_mul (weight g f w) ((weight g f w)⁻¹-1)
    rw [abs_of_pos hh,mul_sub,mul_inv_cancel₀ hh.ne',mul_one,abs_sub_comm] at he'
    exact he'
  exact hv.trans_le (mul_le_mul (h.W_bound w hw) he (abs_nonneg _) (by norm_num))

theorem speed_bound :
    |dt w - 1| ≤ 2 * |a g f dt w - 1| + 2 * normalError g f w := by
  have hh : 0 < weight g f w := W_pos (h.definite _) _
  have he : dt w - 1 = weight g f w * (a g f dt w - 1) + (weight g f w - 1) := by
    rw [mul_sub,a,mul_div_cancel₀ _ hh.ne',mul_one]
    ring
  rw [he]
  refine (abs_add_le ..).trans (add_le_add ?_ (weight_bound h hw))
  rw [abs_mul,abs_of_pos hh]
  exact mul_le_mul_of_nonneg_right (h.W_bound w hw) (abs_nonneg _)

end Curvature.Initial.PrefixGeometry
