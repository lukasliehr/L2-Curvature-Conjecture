import Curvature.Initial.PrefixGeometry.Normal
import Curvature.Initial.PrefixTilt.Decay
import Curvature.Initial.Propagation.Compare

/-!
# Height and phase on a normalized prefix

Lemma `st:fd067-2:geometry`. The time derivative of the height
error is bounded even at a cap by its prescribed within derivative.
The initial height error is zero on the whole incoming plane.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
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

variable {C ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

theorem height {K : ℝ} (m : GraphMeasures.Data b g f dt) (hK : 0 ≤ K)
    (h₀ : ∀ y, f (-2,y) = -2)
    (h : ∀ w ∈ box b, |dt w - 1| ≤ K) (w : Label) (hw : w ∈ box b) :
    |f w - w.1| ≤ 4*K := by
  have hh (t) (ht : t ∈ times b) :
      HasDerivWithinAt (fun s => f (s,w.2) - s) (dt (t,w.2) - 1) (times b) t :=
    (m.derivative t ht w.2).sub (hasDerivWithinAt_id _ _)
  have he := (convex_Icc (-2:ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun t => dt (t,w.2)-1) hh (fun t ht => h (t,w.2) ⟨ht,trivial⟩)
    (left_mem_Icc.mpr m.span.le) hw.1
  simp only [h₀,sub_self,sub_zero,Real.norm_eq_abs] at he
  refine he.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hw.1.1],
    by linarith [hw.1.2,m.upper]⟩) hK

variable (H : NormalizedPrefix C ε g k Q u b)
local notation "g'" => rotate Q g
local notation "k'" => rotate Q k
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt

include H

theorem lapse {CL : ℝ} (hC : 0 < CL)
    (hl : bulk b g' f' ⊤ (fun w => a g' f' dt' w - 1) ≤ ENNReal.ofReal (CL * ε))
    (w : Label) (hw : w ∈ box b) : |a g' f' dt' w - 1| ≤ CL * ε := by
  obtain ⟨c,_,_,h,he⟩ := PrefixTilt.extension H
  obtain ⟨_,hv⟩ := Propagation.lapse_bound h he
  have ht := (Propagation.Norms.pointwise H.prefix h.prepared H.interval.1 H.slope
    (Propagation.speed_bound h he) hv w hw).trans hl
  rw [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff (mul_pos hC H.prepared.positive_size).le] at ht
  exact ht

end Curvature.Initial.PrefixGeometry
