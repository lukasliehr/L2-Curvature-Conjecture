import Curvature.Einstein.BottomConstraints.Block
import Curvature.Exterior.Comparison
import Curvature.Exterior.ScaledEstimates
import Curvature.Exterior.Velocity.Observer

/-!
# The comparison isometry and the observer form

For `st:fd094-1:velocity`, pull positivity from the source through
the pointwise differential. The acceleration is orthogonal to the
normal, so its rescaled length is its target observer length.
-/

open Filter Metric Set
open scoped Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior

open Einstein (X SpatialVector point spacePart metric eta)
open Einstein.BottomConstraints (ambient ambient_apply)
open Sobolev (axis)

theorem Fields.observer_nonneg {f : Fields} {z : X} (hn : 0 < f.n z)
    (hg : (f.g z).val.PosDef) (u : X) : 0 ≤ f.observer z u u := by
  have ht : ambient f.n f.g z (axis 0) u = -(f.n z)^2 * u 0 := by
    rw [← Einstein.spacetime_time,Einstein.spacetime_apply]
    simp [ambient_apply]
  have hv : ambient f.n f.g z (f.T z) u = -(f.n z) * u 0 := by
    rw [T,Einstein.BottomConstraints.normal,map_smul,smul_apply,ht,smul_eq_mul]
    field_simp
  have hs : 0 ≤ RicciCoordinates.form (f.g z).val (spacePart u) (spacePart u) := by
    by_cases h : spacePart u = 0
    · simp [h]
    exact (Parabolic.Graph.form_positive hg h).le
  rw [observer,spacetime,hv,ambient_apply]
  nlinarith only [hs,sq_nonneg (f.n z * u 0)]

namespace Comparison

variable {p : Parameters} {η τ M : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} (d : Comparison p η f j c τ M C) {z : X}

/-- Norm of a target vector in the rest frame of the pushed normal. -/
def observerLength (z u : X) := Velocity.length (d.G (d.F z)) (d.V z) u

theorem unit (hz : z ∈ source f j) :
    metric d.G (d.F z) (d.V z) (d.V z) = -1 := by
  rw [V,velocity,d.isometry _ hz]
  exact Einstein.BottomConstraints.normal_unit (n := f.n ∘ placement (radius j) c)
    (z := z) (f.g ∘ placement (radius j) c)
    (d.input.geometry.positive _ (physical (c := c) hz))

theorem observer_pullback (hz : z ∈ source f j) (v : X) :
    Velocity.observerSq (d.G (d.F z)) (d.V z) (fderivWithin ℝ d.F (source f j) z v) =
      (f.scaled (radius j) c).observer z v v := by
  let L := fderivWithin ℝ d.F (source f j) z
  change metric d.G (d.F z) (L v) (L v) +
    2 * (metric d.G (d.F z) (L (scaledNormal f j c z)) (L v))^2 = _
  unfold L
  rw [d.isometry _ hz,d.isometry _ hz,sq,← mul_assoc]
  rfl

theorem observer_nonneg (hz : z ∈ source f j) (u : X) :
    0 ≤ Velocity.observerSq (d.G (d.F z)) (d.V z) u := by
  obtain ⟨v,rfl⟩ := (d.invertible hz).surjective u
  rw [d.observer_pullback hz]
  have h := physical (c := c) hz
  exact Fields.observer_nonneg (d.input.geometry.positive _ h) (d.input.geometry.definite _ h) v

theorem observer_comparison (hz : z ∈ source f j)
    (hb : Einstein.entryNorm (d.G (d.F z) - eta) ≤ 1/2) (u : X) :
    ‖u‖ ≤ Velocity.factor M * d.observerLength z u ∧
      d.observerLength z u ≤ Velocity.factor M * ‖u‖ :=
  Velocity.comparison hb (d.bounded _ hz) (d.unit hz) (d.observer_nonneg hz) u

theorem push_acceleration (hz : z ∈ source f j) :
    d.observerLength z (fderivWithin ℝ d.F (source f j) z
      (f.scaledAcceleration (radius j) c z)) = f.scaledLength (radius j) c z := by
  rw [observerLength,Velocity.length,d.observer_pullback hz,Fields.observer,
    Fields.scaled_orthogonal,mul_zero,add_zero]
  rfl

end Comparison
end Curvature.Exterior
