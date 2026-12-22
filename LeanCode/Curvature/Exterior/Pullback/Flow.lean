import Curvature.Exterior.Pullback.Basic

/-!
# The actual trajectory of the original labels

Lemma 70.19 (`st:fd094-1:pullback`). The projected comparison map
has the prescribed velocity after composition with the graph inverse.
Its spatial differential inverts the graph relabelling on the full
open label ball, including a slice at either time face.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Comparison

open Einstein (SpatialVector point)
open Einstein.CanonicalData (spatialOut)
open Trajectory (slice outer)

variable {p : Parameters} {η τ M H : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} (d : Comparison p η f j c τ M C) {Y : Trajectory.Field}
    (h : Buffered d H Y) {t : ℝ} {y : SpatialVector}

theorem label_subset : Trajectory.inner ⊆ ball (0:SpatialVector) (1/2) :=
  ball_subset_ball (by norm_num)

theorem graph_subset : outer ⊆ ball (0:SpatialVector) (3/8) :=
  ball_subset_ball (by norm_num)

theorem projection_smooth :
    ContDiffOn ℝ ∞ d.projection (Icc 0 (width f j) ×ˢ Trajectory.inner) :=
  (Registration.Scalar.smooth_of_germs d.projection_germ).mono
    (prod_mono Subset.rfl label_subset)

include h

theorem projection_maps (ht : t ∈ Icc 0 (width f j)) :
    MapsTo (slice d.projection t) Trajectory.inner outer := by
  intro y hy
  have hm := (d.projection_motion ht (label_subset hy)).trans_lt
    ((mul_le_mul_of_nonneg_left ht.2 (zero_le_one.trans d.size)).trans_lt h.short)
  apply mem_ball_zero_iff.mpr
  change ‖d.projection (t,y)‖ < 1/8
  linarith only [norm_le_norm_sub_add (d.projection (t,y)) y,hm,mem_ball_zero_iff.mp hy]

theorem projection_inverse (ht : t ∈ Icc 0 (width f j)) (hy : y ∈ Trajectory.inner) :
    Y (t,d.projection (t,y)) = y :=
  (h.inverse.unique t ht _ (graph_subset (d.projection_maps h ht hy)) y (label_subset hy) rfl).symm

theorem label_derivative (ht : t ∈ Icc 0 (width f j)) (hy : y ∈ Trajectory.inner) :
    HasDerivWithinAt (fun v => d.projection (v,y))
      (d.labelVelocity Y (t,d.projection (t,y))) (Icc 0 (width f j)) t := by
  have hh := spatialOut.hasFDerivAt.comp_hasDerivWithinAt t
    (d.hasDerivWithin_F ht (label_subset hy))
  rw [map_smul] at hh
  simp only [labelVelocity,graphLapse,graphSpatial,graphNormal,d.projection_inverse h ht hy]
  exact hh

theorem trajectory : Trajectory.Flow (width f j) (d.labelVelocity Y) d.projection := by
  refine ⟨⟨d.positive,d.short⟩,(d.labelVelocity_smooth h.inverse).mono
    (prod_mono Subset.rfl graph_subset),d.projection_smooth,
    fun _ ht => d.projection_maps h ht,fun y hy => ?_,fun _ ht _ hy =>
      (d.label_derivative h (Ioo_subset_Icc_self ht) hy).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)⟩
  rw [projection,d.bottom _ (label_subset hy),Einstein.spacePart_point]

theorem relabel_derivative (ht : t ∈ Icc 0 (width f j)) (hy : y ∈ Trajectory.inner)
    (v : SpatialVector) :
    fderiv ℝ (fun w => Y (t,w)) (d.projection (t,y))
      (fderiv ℝ (slice d.projection t) y v) = v := by
  have hm := (d.trajectory h).path_smooth ht
  have hi := d.inverse_smooth h.inverse ht
  have hi' := (hi.contDiffAt (isOpen_ball.mem_nhds
    (graph_subset (d.projection_maps h ht hy)))).differentiableAt (by simp)
  have he : (fun w => Y (t,w)) ∘ slice d.projection t =ᶠ[𝓝 y] id :=
    (isOpen_ball.eventually_mem hy).mono fun _ hx => d.projection_inverse h ht hx
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hi' ((hm.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)),
    fderiv_id] at hd
  exact DFunLike.congr_fun hd v

end Curvature.Exterior.Comparison
