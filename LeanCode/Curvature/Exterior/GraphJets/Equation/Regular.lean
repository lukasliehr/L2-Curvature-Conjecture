import Curvature.Exterior.GraphJets.Equation.Basic
import Curvature.Exterior.GraphGeometry.Isometry

/-!
# Regularity of the spatial graph equation

For `st:fd094-1:graph-jets`, the spacetime metric on the target
is smooth and nondegenerate on an open neighbourhood of every
graph point. On a fixed slice this also gives ordinary smoothness
of the positive three-metric and its inverse.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Exterior.GraphJets

open Einstein (X Mat SpatialVector metric regular)
open Sobolev (axis)
open Interior (O)
open Weighted.TensorChange (Comparable)

variable {p : Parameters} {η τ M H t : ℝ} {f : Fields} {j : ℕ} {c z : SpatialVector}
    {C : ℕ → ℝ} {d : Comparison p η f j c τ M C} {Y : ℝ × SpatialVector → SpatialVector}
    (h : Buffered d H Y) (ht : t ∈ Icc 0 (width f j))

open scoped Matrix.Norms.L2Operator in
theorem model_metric (d : Comparison p η f j c τ M C) :
    Chart.IsMetricOn (metric d.G) (d.O ∩ d.G ⁻¹' regular) :=
  Einstein.isMetricOn (d.smooth.continuousOn.isOpen_inter_preimage d.opened Einstein.isOpen_regular)
    (d.smooth.mono inter_subset_left) inter_subset_right

include h ht

theorem graph_regular : MapsTo (d.graph Y t) (O (3/8)) (d.O ∩ d.G ⁻¹' regular) := by
  intro z hz
  refine ⟨d.contains (d.graph_target h.inverse ht hz),?_⟩
  rw [d.graph_eq h.inverse ht hz]
  exact d.regular_image (d.graph_source h.inverse ht hz)

theorem u_smooth : ContDiffOn ℝ ∞ (u d Y t) (O (3/8)) :=
  (d.height_smooth h.inverse ht).sub contDiffOn_const

theorem slope_smooth : ContDiffOn ℝ ∞ (slope d Y t) (O (3/8)) :=
  (contDiffOn_piLp 2).mpr fun _ =>
    ((u_smooth h ht).fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem slot_smooth (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun w => d.graphTangent Y t w (axis i)) (O (3/8)) := by
  have hh : ContDiffOn ℝ ∞ (fun w => fderiv ℝ (d.height Y t) w (axis i)) (O (3/8)) :=
    ((d.height_smooth h.inverse ht).fderiv_of_isOpen isOpen_ball
      (m := ∞) (by simp)).clm_apply contDiffOn_const
  simp_rw [d.graphTangent_axis]
  exact contDiffOn_const.add (hh.smul contDiffOn_const)

open scoped Matrix.Norms.Frobenius

theorem induced_smooth : ContDiffOn ℝ ∞ (d.graphMetric Y t) (O (3/8)) := by
  have hg := (model_metric d).smooth.comp (d.graph_smooth h.inverse ht) (graph_regular h ht)
  let L : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] Mat 3 :=
    { toFun := Matrix.of
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun k =>
      (hg.clm_apply (slot_smooth h ht i)).clm_apply (slot_smooth h ht k))

theorem A_smooth : ContDiffOn ℝ ∞ (A d Y t) (O (3/8)) :=
  MatrixBounds.smooth_inverse (induced_smooth h ht) fun z hz =>
    (h.spacelike t ht z hz).det_pos.ne'

theorem A_symm (hz : z ∈ O (3/8)) : (A d Y t z).IsSymm :=
  (Matrix.isHermitian_iff_isSymm.mp (h.spacelike t ht z hz).isHermitian).inv

theorem A_comparable (hz : z ∈ O (3/8)) : Comparable (A d Y t z) (1/2) 2 := by
  have hs := Matrix.isHermitian_iff_isSymm.mp (h.spacelike t ht z hz).isHermitian
  have hb := (positive_matrix_bounds hs (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1:ℝ)/2 ≤ 2) (h.bounds t ht z hz)).2.2
  simpa only [Comparable,A,one_div,inv_inv] using hb

theorem A_close (hz : z ∈ O (3/8)) : ‖A d Y t z - 1‖ ≤ graphThreshold :=
  h.close t ht z hz

end Curvature.Exterior.GraphJets
