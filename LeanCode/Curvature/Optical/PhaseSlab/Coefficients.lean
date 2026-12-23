import Curvature.Optical.PhaseSlab.Slots

/-!
# Connection coefficients of smooth fields

For `st:fd093-1:connection`. The function `g(𝐃_X Y,Z)` of smooth fields X, Y, Z is smooth on the
slab up to its included endpoints, since it has the same formula in every product chart. The
derivative of a function in the slice is dual to its slice gradient.
-/

open Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.PhaseSlab

open AngularGeometry AngularGeometry.NormalSlab
open ClosedData (coords)
open Slab (side coord)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {D : NormalSlab J E M} {χ : OpenPartialHomeomorph M E}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem smooth_ΓIn (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) :
    ContDiffOn ℝ ∞ (D.ΓIn χ) (region J χ) := by
  letI := FiniteDimensional.complete ℝ (ℝ × E)
  exact (D.chart (Θ := ℝ) hχ isOpen_univ).smooth_Γ

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem smooth_metricIn (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) :
    ContDiffOn ℝ ∞ (D.metricIn χ) (region J χ) :=
  (D.chart (Θ := ℝ) hχ isOpen_univ).smooth_g

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The covariant derivative in a chart is smooth up to the included endpoints. -/
theorem smooth_covIn (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {Y X : ℝ × E → ℝ × E}
    (hY : ContDiffOn ℝ ∞ Y (region J χ)) (hX : ContDiffOn ℝ ∞ X (region J χ)) :
    ContDiffOn ℝ ∞ (fun z => D.covIn χ Y z (X z)) (region J χ) := by
  have hu : UniqueDiffOn ℝ (region J χ) := fun z hz =>
    (side_unique J E z hz.1).inter (((isOpen_univ.prod χ.open_target)).mem_nhds hz.2)
  have h1 : ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ Y (region J χ) z (X z)) (region J χ) :=
    (hY.fderivWithin hu (by simp)).clm_apply hX
  have h2 : ContDiffOn ℝ ∞ (fun z => D.ΓIn χ z (X z) (Y z)) (region J χ) :=
    ((smooth_ΓIn hχ).clm_apply hX).clm_apply hY
  refine (h1.add h2).congr fun z hz => ?_
  rw [covIn,add_apply,ContinuousLinearMap.flip_apply]
  refine congrArg (fun A : ℝ × E →L[ℝ] ℝ × E => A (X z) + _) ?_
  exact (fderivWithin_inter ((isOpen_univ.prod χ.open_target).mem_nhds hz.2)).symm

/-- The coefficient `g(𝐃_X Y,Z)` of smooth fields is smooth up to the included endpoints. -/
theorem smooth_coefficient {X Y Z : ℝ × M → ℝ × E} (hY : SmoothVector J Y)
    (hX : SmoothVector J X) (hZ : SmoothVector J Z) :
    SmoothFunction J E fun p => D.metric p (D.cov p Y (X p)) (Z p) := fun χ hχ => by
  have h := ((smooth_metricIn (D := D) hχ).clm_apply
    (smooth_covIn (D := D) hχ (hY χ hχ) (hX χ hχ))).clm_apply (hZ χ hχ)
  refine h.congr fun z hz => ?_
  have hx : χ.symm z.2 ∈ χ.source := χ.map_target hz.2.2
  have hq : coords χ (z.1,χ.symm z.2) = z := Prod.ext rfl (χ.right_inv hz.2.2)
  have h1 := cov_chart (D := D) hY hχ (p := (z.1,χ.symm z.2)) hz.1.1 hx (X (z.1,χ.symm z.2))
  have h2 := D.metricIn_frame hχ (p := (z.1,χ.symm z.2)) hx
    (D.cov (z.1,χ.symm z.2) Y (X (z.1,χ.symm z.2))) (Z (z.1,χ.symm z.2))
  rw [h1,hq] at h2
  exact h2.symm

end Curvature.Optical.PhaseSlab
