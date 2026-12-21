import Curvature.Weighted.TensorChange

/-!
# Transformed fields on a diffeomorphic image

The formula on the source determines the target field, including
its smoothness. Thus the four estimates need only the regularity
of the given tensor, the map and its inverse.

See `st:fm204-1:tensor-change`.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.TensorChange

open Harmonic.MetricChange
open Extension.Ball.Density (D₁ D₂)
open RicciCoordinates (Mat)

variable {U V : Set X} {v : X → X} {x : X} {h F : X → Mat 3}

variable (χ : OpenPartialHomeomorph X X)
    (hy : EqOn (id+v) χ χ.source) (hz : ContDiffOn ℝ ∞ χ.symm χ.target)
    (hv : ContDiffOn ℝ ∞ v χ.source)
    (hb : ∀ x ∈ χ.source, ‖jac v x‖ ≤ 1/4) (hh : ContDiffOn ℝ ∞ h χ.source)
    (he : ∀ x ∈ χ.source, F (χ x) = ((jac (id+v) x)⁻¹)ᵀ * h x * (jac (id+v) x)⁻¹)

include hy hz hv hb hh he

omit hy in
theorem smooth_of_pull : ContDiffOn ℝ ∞ F χ.target := by
  let P := fun x => (jac (id+v) x)⁻¹
  have hd : ∀ x ∈ χ.source, (jac (id+v) x).det ≠ 0 :=
    fun x hx => (invert ((hv.contDiffAt (χ.open_source.mem_nhds hx)).differentiableAt
      (by simp)) (hb x hx)).1
  have hp : ContDiffOn ℝ ∞ P χ.source :=
    (matrix_inverse χ.open_source (by simp) (smooth_jac χ.open_source
      (contDiffOn_id.add hv)) hd).1
  have hc := (((Harmonic.MetricChange.transpose.contDiff.comp_contDiffOn hp).mul hh).mul hp)
  apply (hc.comp hz (fun _ hx => χ.map_target hx)).congr
  intro y hy'
  have H := he _ (χ.map_target hy')
  rw [χ.right_inv hy'] at H
  exact H

theorem tensor_change (hx : x ∈ χ.source) :
    ‖F (χ x)‖ ≤ 200000 * ‖h x‖ ∧
    ‖F (χ x) - 1‖ ≤ 200000 * (‖h x - 1‖ + ‖jac v x‖) ∧
    ‖D₁ F (χ x)‖ ≤ 200000 * (‖D₁ h x‖ + ‖D₁ (jac v) x‖ * ‖h x‖) ∧
    ‖D₂ F (χ x)‖ ≤ 200000 * (‖D₂ h x‖ + ‖D₁ (jac v) x‖ * ‖D₁ h x‖ +
      (‖D₂ (jac v) x‖ + ‖D₁ (jac v) x‖ ^ 2) * ‖h x‖) := by
  have hm : MapsTo (id+v) χ.source χ.target := fun _ h => hy.symm h ▸ χ.map_source h
  have H := pointwise χ.open_source hv hh (smooth_of_pull χ hz hv hb hh he)
    χ.open_target hm hb (fun _ h => (congrArg F (hy h)).trans (he _ h)) hx
  rwa [hy hx] at H

end Curvature.Weighted.TensorChange
