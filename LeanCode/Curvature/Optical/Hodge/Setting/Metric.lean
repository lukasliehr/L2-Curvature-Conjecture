import Curvature.Optical.Hodge.Setting.Basic

/-!
# The induced metric and area measure on the transported plane

For `st:hodge:setting`(1), the metric is expressed in the identity
chart on the parameter plane. Its Borel measure is the geometric area
measure. The area formula needs no uniform ellipticity ratio.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData
open Sharp (X)
open Sharp.Frame (basis SlabField)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {t : ℝ} {z : ℝ × X}

local notation "R" => 𝓘(ℝ,X)
local notation "D" => cylinder 0 s X

def gram (z : ℝ × X) := Chart.gram (G.γ z) basis
def J (z : ℝ × X) := √(G.gram z).det
def area (t : ℝ) : Measure X := volume.withDensity fun y => ENNReal.ofReal (G.J (t,y))

theorem gram_apply (z : ℝ × X) (i j : Fin 2) :
    G.gram z i j = G.γ z (basis i) (basis j) := Chart.gram_apply _ _ i j

theorem det_pos (hz : z ∈ D) : 0 < (G.gram z).det :=
  gram_det_positive basis (G.γ z).toBilinForm
    (G.P.γ_symm (G.on_face hz)) (G.P.γ_pos (G.on_face hz))

theorem J_pos (hz : z ∈ D) : 0 < G.J z := Real.sqrt_pos.mpr (G.det_pos hz)

theorem γ_smooth : ContDiffOn ℝ ∞ G.γ D := fun _ h => (G.P.smooth_γ (G.on_face h)).regular h

theorem n_smooth : ContDiffOn ℝ ∞ G.n D := fun _ h => (G.P.smooth_n (G.on_face h)).regular h

theorem A_smooth : ContDiffOn ℝ ∞ G.A D := fun _ h => (G.P.smooth_A (G.on_face h)).regular h

theorem J_smooth : ContDiffOn ℝ ∞ G.J D := by
  refine ContDiffOn.sqrt ?_ (fun _ hz => (G.det_pos hz).ne')
  simp only [Matrix.det_apply',gram_apply]
  refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => ?_)
  exact (G.γ_smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const

theorem γ_metric (ht : t ∈ Icc 0 s) : IsRiemannian R (fun y => G.γ (t,y)) :=
  G.P.cutMetric ht

theorem area_metric (ht : t ∈ Icc 0 s) :
    (G.γ_metric ht).volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ) = G.area t := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let hg := (G.γ_metric ht).toSmoothMetric
  let C := hg.preferredChart b 0
  have hc : C.target = univ := by
    change (extChartAt R (0:X)).source = univ
    rw [extChartAt_model_space_eq_id]
    rfl
  have hw (y) : C.weight y = G.J (t,y) := by
    change metricDensity b ((MetricCoordinates.preferred R 0).form
      (fun y => G.γ (t,y)) y) = _
    rw [MetricCoordinates.preferred_form _ _ _ (by rw [extChartAt_model_space_eq_id]; trivial)]
    have hi (p : X) : chartD R 0 p = ContinuousLinearMap.id ℝ X := by
      rw [chartD,extChartAt_model_space_eq_id]
      exact mfderiv_id
    have hm : chartMetric R (fun y => G.γ (t,y)) 0 y = G.γ (t,y) := by
      ext v w
      rw [chartMetric_apply]
      simp only [hi]
      change G.γ (t,y) ((ContinuousLinearMap.id ℝ X).inverse v)
        ((ContinuousLinearMap.id ℝ X).inverse w) = _
      rw [ContinuousLinearMap.inverse_id]
      rfl
    rw [hm]
    change √|(G.gram (t,y)).det| = _
    rw [abs_of_pos (G.det_pos (ClosedData.mem ht))]
    rfl
  ext B hB
  have hμ : (hg.volumeMeasure b).restrict C.target = C.localMeasure :=
    hg.volumeMeasure_preferred b 0
  have hx : C.invFun = id := by
    change ⇑(extChartAt R (0:X)) = id
    rw [extChartAt_model_space_eq_id]
    rfl
  change hg.volumeMeasure b B = G.area t B
  rw [DensityChart.measure_chart hμ hB (by rw [hc]; exact subset_univ _),hx,image_id,
    area,withDensity_apply _ hB]
  simp only [hw]

def spatial {q : ℕ} (F : SlabField 0 q) (ht : t ∈ Icc 0 s) (y v : X) :=
  SectionCurl.spatial (G.γ_metric ht) (fun u => F (t,u)) y v

def gradient {q : ℕ} (F : SlabField 0 q) (ht : t ∈ Icc 0 s) (y : X) :=
  SectionCurl.spatialGradient (G.γ_metric ht) (fun u => F (t,u)) y

def laplace (f : ℝ × X → ℝ) (z : ℝ × X) :=
  Chart.scalarLaplace (fun y => G.γ (z.1,y)) (fun y => f (z.1,y)) z.2

def gauss (e : Sharp.Frame.Basis₂) (z : ℝ × X) :=
  Chart.curvatureValue (fun y => G.γ (z.1,y)) z.2 (e 0) (e 1) (e 0) (e 1)

end Curvature.Optical.Hodge.Geometry
