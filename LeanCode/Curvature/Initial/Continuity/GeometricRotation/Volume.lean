import Curvature.Initial.Continuity.Data
import Curvature.Initial.Local.Rotation.Basic
import Curvature.Measure.Transport
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Geometric volume in the new axes

Item (A2) of `st:initial-cont:setting`. The two determinant factors
cancel including in the reflected case. The measurable isometry
also transports arbitrary extended norms on the completions.
-/

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Continuity.GeometricRotation
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Mat)
open Local (rotate iso)

variable {Q : Mat 3} (hQ : Qᵀ * Q = 1) (g : Field)

def axes := (iso hQ).toMeasurableEquiv

include hQ

theorem det_eq (x : Ambient) : (rotate Q g x).det = (g (euclideanOperator Q x)).det := by
  have h := congrArg Matrix.det hQ
  rw [Matrix.det_mul,Matrix.det_one] at h
  rw [rotate,Matrix.det_mul,Matrix.det_mul,mul_right_comm,h,one_mul]

theorem volume_map : MeasurePreserving (axes hQ) (dV (rotate Q g)) (dV g) := by
  have hv : MeasurePreserving (axes hQ) volume volume := (iso hQ).measurePreserving
  have he := (axes hQ).measurableEmbedding
  refine ⟨he.measurable,?_⟩
  ext s hs
  have hr := (hv.restrict_preimage_emb he s).map_eq
  rw [Measure.map_apply he.measurable hs,dV,dV,withDensity_apply _ (he.measurable hs),
    withDensity_apply _ hs,← hr,he.lintegral_map]
  simp only [det_eq hQ,axes]
  rfl

theorem norm_map {E : Type*} [NormedAddCommGroup E] (p : ℝ≥0∞) (u : Ambient → E) :
    eLpNorm (u ∘ (euclideanOperator Q)) p (dV (rotate Q g)) = eLpNorm u p (dV g) :=
  Transport.norm (volume_map hQ g) p u

theorem completed_norm {E : Type*} [NormedAddCommGroup E] (p : ℝ≥0∞) (u : Ambient → E) :
    eLpNorm (α := NullMeasurableSpace Ambient (dV (rotate Q g)))
      (u ∘ (euclideanOperator Q)) p (dV (rotate Q g)).completion =
    eLpNorm (α := NullMeasurableSpace Ambient (dV g)) u p (dV g).completion :=
  Transport.norm (Transport.completed_preserving (volume_map hQ g)) p u

end Curvature.Initial.Continuity.GeometricRotation
