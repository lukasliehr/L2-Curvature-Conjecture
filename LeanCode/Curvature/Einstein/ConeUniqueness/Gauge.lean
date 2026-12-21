import Curvature.Einstein.ConeUniqueness.Linear
import Curvature.Einstein.ConeGauge

/-!
# Gauge uniqueness on the closed cone

For `st:a3-end-wave:cones` (1), the gauge equation already has a
continuous linear right-hand side. The initial data of its column
are precisely the lower components and their within-time derivatives.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Cone
open Wave (Eucl Point)
open Sobolev (axis)

namespace Data

variable (K : Data) {D : Set X} {g : X → Sym 4}

theorem gauge_vanishes (hs : K.closed ⊆ D) (hu : UniqueDiffOn ℝ D)
    (hc : D ⊆ closure (interior D)) (hg : ContDiffOn ℝ ∞ g D) (hd : MapsTo g D regular)
    (he : ∀ x ∈ D, reducedWithinAt D g x)
    (ha : MapsTo g K.closed admissible) (hv : K.Speed g)
    (h₀ : ∀ y ∈ ball K.center K.radius, ∀ i, CWithin D g i (point 0 y) = 0)
    (h₁ : ∀ y ∈ ball K.center K.radius, ∀ i,
      fderivWithin ℝ (CWithin D g i) D (point 0 y) (axis 0) = 0) :
    ∀ x ∈ K.closed, ∀ i, CWithin D g i x = 0 := by
  obtain ⟨B,hB,hF⟩ := gauge_linear hu hc hg hd he
  have hf := gaugeColumn_smooth hu hg hd
  have hbase (y) (hy : y ∈ ball K.center K.radius) : gaugeColumn D g (point 0 y) = 0 := by
    ext i
    exact h₀ y hy i
  have htime (y) (hy : y ∈ ball K.center K.radius) :
      dₐ D (gaugeColumn D g) 0 (point 0 y) = 0 := by
    have hm := hs (K.base_mem (ball_subset_closedBall hy))
    have hh := (hf.differentiableOn (by simp) _ hm).hasFDerivWithinAt
    ext i
    have hv := ((EuclideanSpace.proj i : X →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt _
      hh).fderivWithin (hu _ hm)
    exact (DFunLike.congr_fun hv (axis 0)).symm.trans (h₁ y hy i)
  intro x hx i
  have H := K.linear_vanishes hs hu hc hg hd ha hv hf hB hF hbase htime x hx
  rw [← gaugeColumn_apply,H]
  rfl

end Data
end Curvature.Einstein.Cone
