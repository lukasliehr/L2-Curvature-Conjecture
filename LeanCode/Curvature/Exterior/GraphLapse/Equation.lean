import Curvature.Exterior.GraphLapse.Equation.Slice

/-!
# The lapse equation in maximal graph coordinates

Lemma 70.17 (`st:fd094-1:graph-lapse`). Evaluate the physical lapse
equation in the image of the coordinate basis by the inverse spatial
differential. Its Gram matrix is the graph metric. The scale squared
in the Laplacian is exactly the one in the contracted second forms.
-/

open Metric Set Module
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GraphLapse

open Interior (Space O)
open Einstein (SpatialVector)
open RicciCoordinates (basis field)
open Sobolev (axis)

variable {p : Parameters} {η τ M H t : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} {d : Comparison p η f j c τ M C} {Y : Trajectory.Field} {z : Space}

theorem equation (h : Buffered d H Y) (ht : t ∈ Icc 0 (width f j)) (hz : z ∈ O (3/8)) :
    Interior.J (A (d.graphMetric Y t)) (B (d.graphMetric Y t))
        (fun w => d.graphLapse Y t w - 1) z =
      W (d.graphMetric Y t) (d.graphSecond Y t) z * d.graphLapse Y t z := by
  let a := lengthScale (radius j)
  let x := physicalPoint j c Y t z
  obtain ⟨e,he⟩ := d.inverse_invertible h.inverse ht hz
  let b := (basis 3).map e.toLinearEquiv
  have hb (i : Fin 3) : b i = fderiv ℝ (fun w => Y (t,w)) z (axis i) := by
    rw [← he,show b i = e.toLinearEquiv (basis 3 i) from Basis.map_apply _ _ _,
      RicciCoordinates.basis_apply]
    rfl
  have hg : Chart.gram (field (f.spatial (a*t)) x) b = d.graphMetric Y t z := by
    ext i k
    rw [Chart.gram_apply,hb,hb]
    exact (metric_pair h ht hz (axis i) (axis k)).symm.trans (RicciCoordinates.form_axis _ i k)
  have hk (i k) : d.graphSecond Y t z i k = a * field (f.k (a*t)) x (b i) (b k) := by
    rw [hb,hb]
    exact second_pair h ht hz i k
  have hd (i : Fin 3) : fderiv ℝ (physicalPoint j c Y t) z (basis 3 i) = a • b i := by
    rw [label_derivative h ht hz,hb,RicciCoordinates.basis_apply]
    rfl
  have ht' : a*t ∈ Icc 0 f.S := physical_time ht
  have hs := scaled_square d.input ht' x a b hg hk
  have hl := scaled_laplace (scale_pos (radius_pos j)) (d.input.patch ht').chart
    (slice_pullback h ht) (d.input.leaf_lapse ht') hz b hd
    ((RicciCoordinates.gram_form _).trans hg.symm)
  rw [operator_eq isOpen_ball (GraphJets.induced_smooth h ht) (h.spacelike t ht) hz,hs,
    lapse_value,hl,LapseEquation.coordinate d.input ht',Function.comp_apply]
  unfold x a
  ring

end Curvature.Exterior.GraphLapse
