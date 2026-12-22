import Curvature.Initial.LowBounds.Tangent
import Curvature.Initial.LowBounds.Theta
import Curvature.Initial.LowBounds.Measures
import Curvature.Initial.LapseRecovery.Bulk

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.LowBounds
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ slope)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  gradA cartesian scalarGrad Na projection covVector length frame)
open SpatialBounds (partialLength vLength vSharp DqLength NvLength thetaSize firstLength secondLength)
open Local (rotate)
open RicciCoordinates (Mat grad field form)
open Sobolev (axis)
open ForcedStrip (Phase Low)
open ForcedStrip.Norms (stripLp stripSup leafLp timeSup mixedLp mixedH magnitude)
open StripParabolic.Transport (position)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


open Incoming (split)

variable {C ε d CL CG : ℝ} {g k : Field} {F : Phase} {w : Sphere} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    (H : TrialPrefix C ε g k (F.Q w) u 2 d) (he : EqOn (F.f w) u.solution.f (box 2))
local notation "Q" => F.Q w
local notation "R" => euclideanOperator (F.Q w)
local notation "g'" => rotate (F.Q w) g
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap
local notation "N'" => Parabolic.Graph.normal g' f'
local notation "a'" => Continuity.a g' f' dt'
local notation "π'" => projection g' f'
local notation "σ'" => SpatialBounds.Bounds 2 c' (F.Q w) g f' dt' ε d CL CG


include H he

theorem spatial (h : σ') :
    Low.spatialLapse F g w ≤ ENNReal.ofReal (7 * CL * ε) := by
  let L := ENNReal.ofReal (CL * ε)
  have ha : stripSup F w (fun x => F.a g w x - 1) ≤ L := by
    refine iSup₂_le ?_
    rintro _ ⟨z,hz,rfl⟩
    change ‖F.a g w (F.X w z) - 1‖ₑ ≤ L
    rw [← ofReal_norm,Real.norm_eq_abs,lapse_eq H he hz]
    exact ENNReal.ofReal_le_ofReal (h.geometry.lapse z hz)
  have heq : ∀ z ∈ box 2, F.a g w (F.X w z) - 1 = a' z - 1 :=
    fun z hz => congrArg (· - 1) (lapse_eq H he hz)
  rw [Low.spatialLapse,
    mixed_eq H he (A := fun x => F.a g w x - 1) (B := fun z => a' z - 1)
      heq (H.measures.a_continuous.sub continuousOn_const) (p := 2) (by norm_num) (by simp),
    mixed_eq H he (fun z hz => grad_length H he hz)
      (LapseRecovery.grad_continuous H.toNormalizedPrefix) (p := 2) (by norm_num) (by simp),
    mixed_eq H he (fun z hz => v_length H he hz)
      (LapseRecovery.v_continuous (LapseBridge.chart H) H.prefix)
      (p := 4) (by norm_num) (by simp),
    strip_eq H he (fun z hz => tangent_length H he hz),
    strip_eq H he (fun z hz => Nv_length H he hz),
    strip_eq H he (fun z hz => dq_length H he hz)]
  have h₁ := h.norms.first
  have h₂ := h.norms.second
  have h₃ := h.norms.third
  unfold SpatialBounds.firstSum at h₁
  unfold SpatialBounds.secondSum at h₂
  unfold SpatialBounds.thirdSum at h₃
  have h₁' := (split (split h₁).1).1
  have h₂' := (split (split (split h₂).1).1).1
  refine le_trans (b := L + L + L + L + L + L + L)
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add ha (split h₃).2) (split (split h₁').1).2) (split h₂').2)
      (split h₁').2) (split (split h₃).1).1) (split (split h₃).1).2) ?_
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 7)]
  norm_num [L]
  exact le_of_eq (by ring)

theorem theta_trace (h : σ') :
    timeSup (fun s => leafLp F g w s 2 (magnitude g (F.thetaArray g w))) ≤
      ENNReal.ofReal (CL * ε) := by
  rw [trace_eq H he (fun z hz => theta_length H he hz)]
  exact (split h.norms.first).2

theorem theta (h : σ') : Low.thetaSize F g w ≤ ENNReal.ofReal (3 * CL * ε) := by
  have hc := LapseRecovery.theta_continuous H.toNormalizedPrefix
  rw [Low.thetaSize,mixed_eq H he (fun z hz => theta_length H he hz) hc
      (p := 2) (by norm_num) (by simp),
    mixed_eq H he (fun z hz => theta_length H he hz) hc (p := 4) (by norm_num) (by simp),
    strip_eq H he (fun z hz => theta_D_length H he hz)]
  have h₁ := h.norms.first
  have h₂ := h.norms.second
  unfold SpatialBounds.firstSum at h₁
  unfold SpatialBounds.secondSum at h₂
  refine le_trans (add_le_add (add_le_add (split h₁).2
    (split (split (split (split h₂).1).1).1).1) (split (split h₁).1).2) ?_
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
  norm_num
  exact le_of_eq (by ring)

end Curvature.Initial.LowBounds
