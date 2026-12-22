import Curvature.Optical.ParallelFrame.Bounds.Gradient
import Curvature.Optical.Planar.Basic

/-!
# The planar setting on a broad face

For `st:alignment:broad-frame:bounds` enlarge only the comparison
constant. The metric, time connection and parallel basis are those
of the given face. Compare each component norm with its intrinsic
length on the actual slab before evaluating mixed norms.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical

open Sharp (X time slab xt)
open Sharp.Frame (basis SlabField frameLength)
open Sharp.Frame.SlabField (coordinate)
open Heat.Plane (Comparable)

namespace ParallelFrame

def boundCost (K₀ Λ : ℝ) :=
  max Λ (max (cost K₀ Λ) (coordinateCost K₀ Λ + spatialCost K₀ Λ + 4*covariantCost K₀ Λ))

theorem lambda_le_boundCost (K₀ Λ : ℝ) : Λ ≤ boundCost K₀ Λ :=
  le_max_left _ _

theorem one_le_boundCost (K₀ : ℝ) {Λ : ℝ} (hΛ : 1 ≤ Λ) : 1 ≤ boundCost K₀ Λ :=
  hΛ.trans (lambda_le_boundCost _ _)

theorem uniform_le_boundCost (K₀ Λ : ℝ) : cost K₀ Λ ≤ boundCost K₀ Λ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem sizes_le_boundCost (K₀ Λ : ℝ) :
    coordinateCost K₀ Λ + spatialCost K₀ Λ + 4*covariantCost K₀ Λ ≤ boundCost K₀ Λ :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem coordinate_le_boundCost {K₀ Λ : ℝ} (hk : 1 ≤ K₀) (hΛ : 1 ≤ Λ) :
    coordinateCost K₀ Λ ≤ boundCost K₀ Λ :=
  (le_add_of_nonneg_right (spatialCost_pos hk hΛ).le).trans
    ((le_add_of_nonneg_right (mul_nonneg (by norm_num) (covariantCost_pos hk hΛ).le)).trans
      (sizes_le_boundCost _ _))

theorem covariant_le_boundCost {K₀ Λ : ℝ} (hk : 1 ≤ K₀) (hΛ : 1 ≤ Λ) :
    4*covariantCost K₀ Λ ≤ boundCost K₀ Λ :=
  (le_add_of_nonneg_left (add_nonneg (zero_le_one.trans (one_le_coordinateCost hk hΛ))
    (spatialCost_pos hk hΛ).le)).trans (sizes_le_boundCost _ _)

end ParallelFrame

namespace BroadFace

open ParallelFrame (boundCost coordinateCost covariantCost)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M) {p q : ℕ}

def planarMetric (t : ℝ) : Comparable (boundCost K₀ Λ) where
  one_le := ParallelFrame.one_le_boundCost _ H.one_le
  g := (H.P t).g
  smooth := (H.P t).smooth
  symm := (H.P t).symm
  bounds x v := by
    have hh := ParallelFrame.lambda_le_boundCost K₀ Λ
    exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ (H.P t).pos hh)
      (sq_nonneg _)).trans ((H.P t).bounds x v).1,
      ((H.P t).bounds x v).2.trans (mul_le_mul_of_nonneg_right hh (sq_nonneg _))⟩

theorem frame_four :
    eLpNorm (fun x => ⨆ t ∈ Icc 0 s, ENNReal.ofReal (H.frameDerivative (t,x))) 4 volume ≤
      ENNReal.ofReal (boundCost K₀ Λ) := by
  have hh := H.frame_max H.rotation_law (Or.inr rfl)
  rw [RaySup.xt_eq H.time.1 H.frameDerivative_continuous] at hh
  have he (z) : ‖H.frameDerivative z‖ₑ = ENNReal.ofReal (H.frameDerivative z) :=
    Real.enorm_of_nonneg (Real.sqrt_nonneg _)
  unfold RaySup.maximum at hh
  simp only [he] at hh
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  have hp := ParallelFrame.covariantCost_pos H.one_le_K₀ H.one_le
  exact (mul_le_of_le_one_right hp.le H.size.2).trans
    ((le_mul_of_one_le_left hp.le (by norm_num : (1:ℝ) ≤ 4)).trans
      (ParallelFrame.covariant_le_boundCost H.one_le_K₀ H.one_le))

def planar : Planar.Geometry (boundCost K₀ Λ) s where
  time := H.time
  P := H.planarMetric
  metric := H.sectionData.smooth
  B := H.A
  connection := H.A_smooth
  compatible := H.sectionData.compatible
  e := H.frame
  smooth := H.frame_smooth
  ortho := H.evolution.ortho
  parallel _ hz := H.parallel hz
  bound := H.frame_four

theorem planar_magnitude (F : SlabField p q) {z : ℝ × X} (hz : z ∈ Planar.strip s) :
    H.planar.magnitude F z = H.length F z :=
  ((H.framed hz.1).length_eq z.2 (F z)).symm

theorem planar_ae (F : SlabField p q) :
    H.planar.magnitude F =ᵐ[slab s] H.length F :=
  (RaySup.mem_strip s).mono fun _ hz => H.planar_magnitude F hz

theorem planar_density : H.planar.Density := by
  intro t ht
  exact (H.density_bound ht).trans (ENNReal.ofReal_le_ofReal
    (ParallelFrame.coordinate_le_boundCost H.one_le_K₀ H.one_le))

theorem planar_coordSize :
    H.planar.coordSize = H.coordinateSup +
      ∑ i, (xt s 2 ⊤ (H.coordGradient i) + xt s 2 ⊤ (H.coordTime i)) := by
  rw [Planar.Geometry.coordSize,coordinateSup,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_assoc,eLpNorm_congr_ae (H.planar_ae (coordinate i)),
    Sharp.xt_congr _ _ (H.planar_ae _),Sharp.xt_congr _ _ (H.planar_ae _)]
  rfl

theorem planar_coordinates : H.planar.Coordinates := by
  have hc := ENNReal.ofReal_le_ofReal (ParallelFrame.coordinate_le_boundCost H.one_le_K₀ H.one_le)
  refine ⟨H.planar_density,?_,H.initial_bound_scalars.trans hc⟩
  rw [H.planar_coordSize]
  exact H.coordinate_vectors.trans hc

end BroadFace
end Curvature.Optical
