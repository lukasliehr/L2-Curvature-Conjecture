import Curvature.Initial.Continuity.GeometricRotation.Tensor
import Curvature.Initial.Continuity.GeometricRotation.Volume

/-!
# Geometric sizes in rotated graph coordinates

Definition 45.1(A2), `st:initial-cont:setting`. The pointwise lengths
and volume measure transform by the same orthogonal change, with
no orientation restriction. All three size equalities are in the
extended reals and require no integrability assumption.
-/

open Matrix MeasureTheory
open scoped ENNReal ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Continuity.GeometricRotation
open Parabolic.Graph (Field Data)
open RicciCoordinates (Mat)
open Local (rotate)

variable {Q : Mat 3} (hQ : Qᵀ * Q = 1) {R : ℝ} {g k : Field} (h : Data R g k)

include hQ h

theorem sizes (p : ℝ≥0∞) :
    eLpNorm (ricciLength (rotate Q g)) p (dV (rotate Q g)) =
      eLpNorm (ricciLength g) p (dV g) ∧
    eLpNorm (tensorLength (rotate Q g) (rotate Q k)) p (dV (rotate Q g)) =
      eLpNorm (tensorLength g k) p (dV g) ∧
    eLpNorm (derivativeLength (rotate Q g) (rotate Q k)) p (dV (rotate Q g)) =
      eLpNorm (derivativeLength g k) p (dV g) := by
  rw [funext (ricci_length hQ h.metric h.positive),funext (tensor_length hQ h.positive k),
    funext (derivative_length hQ h.metric h.positive h.tensor)]
  exact ⟨norm_map hQ g p (ricciLength g),norm_map hQ g p (tensorLength g k),
    norm_map hQ g p (derivativeLength g k)⟩

theorem invariant : geometricNorm (rotate Q g) (rotate Q k) = geometricNorm g k := by
  obtain ⟨hr,ht,hd⟩ := sizes hQ h 2
  rw [geometricNorm,geometricNorm,hr,ht,hd]

end Curvature.Initial.Continuity.GeometricRotation
