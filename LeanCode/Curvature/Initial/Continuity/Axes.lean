import Curvature.Initial.Continuity.Prepared
import Curvature.Initial.Continuity.Rotation.Orders
import Curvature.Initial.Continuity.GeometricRotation

/-!
# Prepared fields in any orthogonal chart

Definition 45.1(A2), `st:initial-cont:setting`. Keep the sharper
component hypothesis in the original coordinates and retain the same
operator, Cartesian and geometric estimates in the chosen coordinates.
-/

open Matrix MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Continuity
open Parabolic
open Parabolic.Graph (Field)
open Parabolic.Continuation (ε₀_le)
open RicciCoordinates (Mat)
open Local (rotate)

structure InAxes (C ε : ℝ) (g k : Field) : Prop where
  local_data : Local.Prepared 1 g k
  deviation : Graph.deviation g ≤ 3*C*ε
  ordered : orderedNorm g ≤ ENNReal.ofReal (C*ε)
  geometric : geometricNorm g k ≤ ENNReal.ofReal (C*ε)

variable {C ε : ℝ} {g k : Field} {Q : Mat 3}

theorem Prepared.rotated (h : Prepared C ε g k) (hQ : Qᵀ * Q = 1) :
    InAxes C ε (rotate Q g) (rotate Q k) :=
  ⟨Rotation.prepared hQ h.local_data,(Rotation.deviation hQ g).trans_le h.deviation,
    (Rotation.ordered hQ h.metric).trans_le h.ordered,
    (GeometricRotation.invariant hQ h.toData).trans_le h.geometric⟩

theorem InAxes.continuation (h : InAxes C ε g k) : Continuation.Data 1 (1/2) 2 g k := by
  refine ⟨h.local_data.toData,by norm_num,by norm_num,fun x v => ?_⟩
  obtain ⟨hl,hu⟩ := h.local_data.bounds x v
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith [ε₀_le] : (1/2:ℝ) ≤ 1-Continuation.ε₀)
    (sq_nonneg _)).trans hl, hu.trans (mul_le_mul_of_nonneg_right
      (by linarith [ε₀_le] : 1+Continuation.ε₀ ≤ 2) (sq_nonneg _))⟩

end Curvature.Initial.Continuity
