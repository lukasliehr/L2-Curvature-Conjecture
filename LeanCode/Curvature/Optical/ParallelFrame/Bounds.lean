import Curvature.Optical.ParallelFrame.Bounds.Mixed
import Curvature.Optical.ParallelFrame.Bounds.Planar

/-!
# Parallel frames under a broad ray bound

Proposition 72.11 (`st:alignment:broad-frame:bounds`). The one frame
from `existsUnique_parallel` satisfies all three sets of bounds and
all four planar conditions. Use one constant chosen before the face,
its parameters and either choice of signed phase.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.BroadFace

open Sharp (X time slab xt)
open Sharp.Frame (basis)
open Sharp.Frame.SlabField (vector)
open ParallelFrame (cost spatialCost covariantCost coordinateCost boundCost)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M)

def uniformSize :=
  eLpNorm (fun z : ℝ × X => (H.P z.1).matrix z.2 - 1) ⊤ (slab s) +
  eLpNorm (fun z => H.J z - 1) ⊤ (slab s) +
  eLpNorm (fun z => H.frameMatrix z - 1) ⊤ (slab s)

def derivativeSize :=
  xt s 2 ⊤ H.metricGradient + xt s 2 ⊤ H.densityGradient + xt s 2 ⊤ H.frameSpatial +
    (xt s 2 ⊤ H.frameDerivative + xt s 4 ⊤ H.frameDerivative) +
    ∑ i, (xt s 2 ⊤ (H.coordGradient i) + xt s 2 ⊤ (H.coordTime i))

def rotationSize := xt s 2 ⊤ (H.length H.rotationForm) + xt s 4 ⊤ (H.length H.rotationForm)

theorem uniformSize_le : H.uniformSize ≤ ENNReal.ofReal (boundCost K₀ Λ * (h+η)) := by
  rw [uniformSize,add_right_comm]
  exact H.uniform.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (ParallelFrame.uniform_le_boundCost _ _) (add_nonneg H.ray_size.1 H.size.1.le)))

private theorem mixed_sum (g j c d f r w : ℝ≥0∞) :
    g+j+d+f+w+r ≤ (g+j+c+w+d)+(f+r) :=
  (le_add_of_nonneg_right (a := g+j+d+f+w+r) (b := c) zero_le).trans_eq (by ac_rfl)

theorem derivativeSize_le : H.derivativeSize + H.rotationSize ≤
    ENNReal.ofReal (boundCost K₀ Λ * η) := by
  have hc := zero_le_one.trans (ParallelFrame.one_le_coordinateCost H.one_le_K₀ H.one_le)
  have he := (ParallelFrame.spatialCost_pos H.one_le_K₀ H.one_le).le
  have hv := (ParallelFrame.covariantCost_pos H.one_le_K₀ H.one_le).le
  have hη := H.size.1
  refine le_trans ?_ ((add_le_add (add_le_add H.coordinate_bound H.frameSpatial_bound)
    H.covariant).trans ?_)
  · unfold derivativeSize rotationSize coordinateSize
    exact mixed_sum _ _ (xt s 2 ⊤ H.connectionArray) _ _ _ _
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul,← add_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (ParallelFrame.sizes_le_boundCost _ _) hη.le)

theorem rotationSize_le : H.rotationSize ≤ ENNReal.ofReal (boundCost K₀ Λ * η) :=
  le_add_self.trans H.derivativeSize_le

/-- All conclusions refer to `H.frame` itself. Uniqueness concerns
sections on the physical strip, so no equality is asserted beyond it. -/
structure Bounds (C : ℝ) : Prop where
  smooth : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × X => H.frame z.1 z.2 i) (ClosedData.cylinder 0 s X)
  initial : ∀ x, H.frame 0 x = H.e x
  parallel : ∀ z ∈ ClosedData.cylinder 0 s X, ∀ i,
    H.Dt (vector (fun q => H.frame q.1 q.2 i)) z = 0
  unique : ∀ i (v : ℝ × X → X), ContDiffOn ℝ ∞ v (ClosedData.cylinder 0 s X) →
    (∀ y, v (0,y) = H.e y i) → (∀ z ∈ ClosedData.cylinder 0 s X, H.Dt (vector v) z = 0) →
      EqOn v (fun z => H.frame z.1 z.2 i) (ClosedData.cylinder 0 s X)
  ortho : ∀ z ∈ ClosedData.cylinder 0 s X, ∀ i j,
    H.γ z (H.frame z.1 z.2 i) (H.frame z.1 z.2 j) = if i = j then 1 else 0
  oriented : ∀ z, ∀ hz : z ∈ ClosedData.cylinder 0 s X,
    H.d.volume H.o (H.Φ z) (H.mem hz) ![H.d.T (H.Φ z),H.d.V (H.Φ z),
      (0,H.Z z (H.frame z.1 z.2 0)),(0,H.Z z (H.frame z.1 z.2 1))] = 1
  uniform : H.uniformSize ≤ ENNReal.ofReal (C * (h+η))
  derivatives : H.derivativeSize ≤ ENNReal.ofReal (C * η)
  rotation : H.rotationSize ≤ ENNReal.ofReal (C * η)
  planar : ∃ A : Planar.Geometry C s, A.Coordinates ∧
    (∀ t, (A.P t).g = (H.P t).g) ∧ A.B = H.A ∧ A.e = H.frame

theorem bounds : H.Bounds (boundCost K₀ Λ) :=
  ⟨H.frame_smooth,H.frame_zero,fun _ hz => H.parallel hz,fun _ _ => H.frame_unique,
    fun _ hz => H.frame_ortho hz,fun _ hz => H.frame_oriented hz,
    H.uniformSize_le,le_self_add.trans H.derivativeSize_le,H.rotationSize_le,
    H.planar,H.planar_coordinates,fun _ => rfl,rfl,rfl⟩

theorem broad_frame (hK : 1 ≤ K₀) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {s η h : ℝ} (H : BroadFace s η h K₀ Λ E M), H.Bounds C :=
  ⟨boundCost K₀ Λ,(ParallelFrame.one_le_coordinateCost hK hΛ).trans
    (ParallelFrame.coordinate_le_boundCost hK hΛ),fun H => H.bounds⟩

theorem signed {σ b : ℝ} (hσ : σ = -1 ∨ σ = 1) (hb : 0 < b)
    {u : ℝ × M → ℝ} (hu : EqOn H.d.U (fun p => σ * u p) (ClosedData.cylinder 0 s M))
    {p : ℝ × M} (hp : p ∈ ClosedData.cylinder 0 s M)
    (ht : (H.d.ambient.n p)⁻¹ * derivWithin (fun t => u (t,p.2)) (Icc 0 s) p.1 = -σ * b⁻¹) :
    H.d.TU p = -b⁻¹ ∧ H.d.TU p < 0 ∧ H.Bounds (boundCost K₀ Λ) := by
  have he : H.d.TU p = -b⁻¹ := by
    have heq : EqOn (fun t => H.d.U (t,p.2)) (fun t => σ * u (t,p.2)) (Icc 0 s) :=
      fun _ hr => hu (ClosedData.mem hr)
    rw [ClosedData.TU,derivWithin_congr heq (heq hp.1),derivWithin_const_mul_field,
      mul_left_comm,ht]
    rcases hσ with rfl | rfl <;> ring
  exact ⟨he,he.trans_lt (neg_neg_of_pos (inv_pos.mpr hb)),H.bounds⟩

end Curvature.Optical.BroadFace
