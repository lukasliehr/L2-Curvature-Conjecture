import Curvature.Optical.AngularGeometry.SlabCov
import Curvature.Optical.AngularGeometry.SubmanifoldRule

/-!
# The slice connection inside the spacetime connection

`st:fm114-1:metric-projection`, cuts in a slab. At every time of the slab, including a time cap, the
spatial part of the spacetime derivative in a spatial direction is the Levi-Civita connection of the
slice. In coordinates the spatial Christoffel symbols of `-n²dt² + g(t)` are those of `g(t)`.
-/

open Set Manifold IsManifold Filter Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Atlas (coefficients differential coefficients_apply)
open Chart (Form Lin christoffel IsMetricOn)
open ClosedData (productForm productForm_apply)
open Slab (side)

section Representative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {g : BilinearField 𝓘(ℝ,E) M}

/-- The connection coefficients of the chosen representative are those of the metric in the
preferred chart. -/
theorem representative_christoffel (hg : SmoothMetric 𝓘(ℝ,E) g) (p : M) :
    christoffel (hg.representative p) (chartAt E p p) =
      christoffel (coefficients (chartAt E p) g) (chartAt E p p) := by
  obtain ⟨U,A⟩ := hg.representative_spec p
  have ht := mem_extChartAt_target (I := 𝓘(ℝ,E)) p
  let L := (extChartAt 𝓘(ℝ,E) p).target ∩ U
  have hL : L ⊆ (chartAt E p).target := by
    intro z hz
    have H := hz.1
    rw [extChartAt_target] at H
    exact H.1
  have hG : EqOn (hg.representative p) (coefficients (chartAt E p) g) L :=
    fun z hz => (A.agrees hz).trans (chartMetric_eq_coefficients g p (hL hz))
  exact A.metric.christoffel_eqOn (hg.chart_metric (chart_mem_maximalAtlas p))
    ((uniqueDiffOn_extChartAt_target p).inter A.metric.isOpen) inter_subset_right hL hG ⟨ht,A.mem⟩

end Representative

namespace NormalSlab

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (D : NormalSlab J E M) {χ : OpenPartialHomeomorph M E} {t : ℝ} {y : E}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem metricIn_differentiable (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (ht : t ∈ J.carrier)
    (hy : y ∈ χ.target) :
    DifferentiableWithinAt ℝ (D.metricIn χ) (side J.carrier E) (t,y) := by
  have h : (t,y).1 ∈ J.carrier ∧ (t,y).2 ∈ χ.target := ⟨ht,hy⟩
  exact ((((D.smooth_lapseIn h hχ).pow 2).neg.smul contDiffWithinAt_const).add
    (contDiffWithinAt_const.clm_comp
      ((D.smooth_spatialIn h hχ).clm_comp contDiffWithinAt_const))).differentiableWithinAt (by simp)

/-- Spatial derivatives of the spatial entries of the spacetime metric. -/
theorem metricIn_spatial (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (ht : t ∈ J.carrier)
    (hy : y ∈ χ.target) (u v w : E) :
    fderivWithin ℝ (D.metricIn χ) (side J.carrier E) (t,y) (0,u) (0,v) (0,w) =
      fderiv ℝ (coefficients χ (D.h t)) y u v w := by
  let c : E → ℝ × E := fun x => (t,x)
  have hc : HasFDerivAt c (ContinuousLinearMap.inr ℝ ℝ E) y :=
    (hasFDerivAt_const (𝕜 := ℝ) t y).prodMk (hasFDerivAt_id _)
  have hG := (D.metricIn_differentiable hχ ht hy).hasFDerivWithinAt
  have hm : MapsTo c univ (side J.carrier E) := fun x _ => ⟨ht,mem_univ _⟩
  have hd := (HasFDerivWithinAt.comp (g := D.metricIn χ) y hG hc.hasFDerivWithinAt hm).hasFDerivAt
    univ_mem
  have hC := ((D.riemannian t ht).toSmoothMetric.chart_metric hχ).smooth.contDiffAt
    (χ.open_target.mem_nhds hy)
  have h₁ := ((hC.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const v y)).clm_apply
    (hasFDerivAt_const w y)
  have h₂ := (hd.clm_apply (hasFDerivAt_const ((0,v) : ℝ × E) y)).clm_apply
    (hasFDerivAt_const ((0,w) : ℝ × E) y)
  have he : (fun x => (D.metricIn χ ∘ c) x (0,v) (0,w)) =
      fun x => coefficients χ (D.h t) x v w := by
    funext x
    change D.metricIn χ (t,x) (0,v) (0,w) = _
    rw [metricIn_apply]
    simp [spatialIn]
  rw [he] at h₂
  have h := DFunLike.congr_fun (h₂.unique h₁) u
  simpa using h

/-- The spatial connection coefficients of the spacetime metric are those of the slice metric. -/
theorem ΓIn_spatial (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (ht : t ∈ J.carrier)
    (hy : y ∈ χ.target) (u v : E) :
    (D.ΓIn χ (t,y) (0,u) (0,v)).2 = christoffel (coefficients χ (D.h t)) y u v := by
  have hz : (t,y).1 ∈ J.carrier ∧ (t,y).2 ∈ χ.target := ⟨ht,hy⟩
  have hm := (D.riemannian t ht).toSmoothMetric.chart_metric hχ
  apply (hm.invertible y hy).injective
  refine ContinuousLinearMap.ext fun w => ?_
  rw [hm.christoffel_lower hy]
  have hi : coefficients χ (D.h t) y (D.ΓIn χ (t,y) (0,u) (0,v)).2 w =
      D.metricIn χ (t,y) (D.ΓIn χ (t,y) (0,u) (0,v)) (0,w) := by
    rw [metricIn_apply]
    simp [spatialIn]
  rw [hi]
  change D.metricIn χ (t,y) ((D.metricIn χ (t,y)).inverse (Chart.koszul _ (0,u) (0,v))) (0,w) = _
  rw [(D.metricIn_invertible hz hχ).self_apply_inverse,Chart.koszul_apply,
    D.metricIn_spatial hχ ht hy,D.metricIn_spatial hχ ht hy,D.metricIn_spatial hχ ht hy]

end NormalSlab

end Curvature.Optical.AngularGeometry
