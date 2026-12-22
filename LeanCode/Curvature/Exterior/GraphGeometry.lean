import Curvature.Exterior.GraphGeometry.Second

/-!
# Maximality in spatial graph coordinates

Lemma 70.9 (`st:fd094-1:graph-domain`). Evaluate the physical trace
in the basis obtained by applying the differential of the spatial
inverse. Its Gram matrix is exactly the graph metric. The second
form carries one additional constant factor from the dilation.
-/

open Metric Set
open scoped Matrix.Norms.L2Operator

namespace Curvature.Exterior.Comparison

open Einstein (Mat SpatialVector point)
open Einstein.BottomConstraints (domain mem_domain)
open Einstein.ConstraintFields (Field Patch trace)
open RicciCoordinates (form field)
open Sobolev (axis)

private theorem trace_zero {h k : Field} {x : SpatialVector} (hP : Patch univ h k)
    (hm : trace h k x = 0) {L : SpatialVector →L[ℝ] SpatialVector} (hi : L.IsInvertible)
    (a : ℝ) (H K : Mat 3)
    (hH : ∀ i j, H i j = form (h x) (L (axis i)) (L (axis j)))
    (hK : ∀ i j, K i j = form (a • k x) (L (axis i)) (L (axis j))) :
    (∑ i, ∑ j, H⁻¹ i j * K i j) = 0 := by
  obtain ⟨e,he⟩ := hi
  let b := (RicciCoordinates.basis 3).map e.toLinearEquiv
  have hb (i : Fin 3) : b i = L (axis i) := by
    rw [← he,show b i = e.toLinearEquiv (RicciCoordinates.basis 3 i) from
      Module.Basis.map_apply _ _ _,RicciCoordinates.basis_apply]
    rfl
  have hgram : Chart.gram (field h x) b = H := by
    ext i j
    rw [Chart.gram_apply,hb,hb,hH]
    rfl
  have hk (i j) : K i j = a * field k x (b i) (b j) := by
    rw [hK,hb,hb,field, RicciCoordinates.form_apply,RicciCoordinates.form_apply]
    simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [hP.trace_eq (mem_univ x),hP.chart.metricTrace_eq_sum (mem_univ x) b,hgram] at hm
  calc
    _ = a * ∑ i, ∑ j, H⁻¹ i j * field k x (b i) (b j) := by
      simp only [hk,Finset.mul_sum,mul_left_comm _ a]
    _ = 0 := by rw [hm,mul_zero]

variable {p : Parameters} {η τ M : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector} {C : ℕ → ℝ}
    (d : Comparison p η f j c τ M C)
    {Y : ℝ × SpatialVector → SpatialVector} (hi : GraphInverse (width f j) d.projection Y)
    {t : ℝ} (ht : t ∈ Icc 0 (width f j)) {z : SpatialVector} (hz : z ∈ ball (0 : SpatialVector) (3/8))

include hi ht hz

theorem graph_maximal : trace (d.graphMetric Y t) (d.graphSecond Y t) z = 0 := by
  let a := lengthScale (radius j)
  let x := c + a • Y (t,z)
  have hD : point t (Y (t,z)) ∈ domain (width f j) univ := mem_domain.mpr ⟨ht,mem_univ _⟩
  have ht' : a*t ∈ Icc 0 f.S := by
    have h := Rescale.maps_domain f.S (radius_pos j) c hD
    rw [placement_point,mem_domain] at h
    exact h.1
  refine trace_zero (d.input.patch ht') (d.input.maximal _ ht' x)
    (d.inverse_invertible hi ht hz) a (d.graphMetric Y t z) (d.graphSecond Y t z) ?_ ?_
  · intro i k
    have h := d.graph_metric_pullback hi ht hz (axis i) (axis k)
    rw [placement_point] at h
    exact (RicciCoordinates.form_axis _ i k).symm.trans h
  · intro i k
    have h := d.graph_second_pullback hi ht hz (axis i) (axis k)
    rw [width,Rescale.second (radius_pos j) c d.input.geometry hD,placement_point] at h
    exact h

end Curvature.Exterior.Comparison
