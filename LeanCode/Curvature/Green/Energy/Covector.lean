import Curvature.Green.Energy.Basic
import Curvature.Measure.Divergence
import Curvature.Geometry.RegularSections

/-!
# Smooth compact covector tests and their divergence

For `st:green:conventions` (6), smoothness is imposed directly on
the covector components. Raising the index in a chart gives the
components of a smooth tangent field. Both this field and its
divergence have support in the original compact set.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Bundle
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green

open Harmonic (X volumeMeasure)
open Sobolev (axis)
open Atlas (coefficients differential vectorCoords)

local notation "I" => 𝓘(ℝ,X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]

def SmoothCovector (q : Covector M) : Prop :=
  ∀ χ ∈ maximalAtlas I ∞ M, ∀ i : Fin 3,
    ContDiffOn ℝ ∞ (fun y => entries χ q y i) χ.target

structure CompactCovector (q : Covector M) : Prop where
  smooth : SmoothCovector q
  compact : IsCompact (closure {x | q x ≠ 0})

def chartCovector (χ : OpenPartialHomeomorph M X) (q : Covector M) (y : X) : X →L[ℝ] ℝ :=
  (q (χ.symm y)).comp (mfderiv I I χ.symm y)

theorem chartCovector_eq (χ : OpenPartialHomeomorph M X) (q : Covector M) (y : X) :
    chartCovector χ q y = ∑ i, entries χ q y i • EuclideanSpace.proj i := by
  apply ContinuousLinearMap.ext
  intro v
  conv_lhs => rw [← Sobolev.sum_coord_axis v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

variable {χ : OpenPartialHomeomorph M X} {q : Covector M}

theorem SmoothCovector.chart (hq : SmoothCovector q) (hχ : χ ∈ maximalAtlas I ∞ M) :
    ContDiffOn ℝ ∞ (chartCovector χ q) χ.target := by
  simp_rw [funext (chartCovector_eq χ q)]
  exact ContDiffOn.sum fun i _ => (hq χ hχ i).smul contDiffOn_const

variable [IsManifold I ∞ M] {g : BilinearField I M} (hg : IsRiemannian I g)

/-- The divergence of the metric dual. -/
def delta (hg : IsRiemannian I g) (q : Covector M) : M → ℝ :=
  hg.toSmoothMetric.divergence (sharp g q)

include hg

theorem lower_sharp_chart (hχ : χ ∈ maximalAtlas I ∞ M) {y : X} (hy : y ∈ χ.target) :
    coefficients χ g y (vectorCoords χ (sharp g q) y) = chartCovector χ q y := by
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hy
  apply ContinuousLinearMap.ext
  intro v
  rw [Atlas.vectorCoords_apply hχ hp,Atlas.coefficients_apply hχ hp,
    ContinuousLinearEquiv.symm_apply_apply,lower_sharp hg,chartCovector,χ.left_inv hp]
  rfl

theorem sharp_coords (hχ : χ ∈ maximalAtlas I ∞ M) {y : X} (hy : y ∈ χ.target) :
    vectorCoords χ (sharp g q) y = (coefficients χ g y).inverse (chartCovector χ q y) := by
  rw [← lower_sharp_chart hg hχ hy,((hg.chart_metric hχ).invertible y hy).inverse_apply_self]

theorem SmoothCovector.sharp_coords_smooth (hq : SmoothCovector q)
    (hχ : χ ∈ maximalAtlas I ∞ M) :
    ContDiffOn ℝ ∞ (vectorCoords χ (sharp g q)) χ.target :=
  ((hg.chart_metric hχ).smooth_inverse.clm_apply (hq.chart hχ)).congr fun _ hy =>
    sharp_coords hg hχ hy

theorem SmoothCovector.sharp_smooth (hq : SmoothCovector q) :
    ContMDiff I (I).tangent ∞ (T% (sharp g q)) := by
  intro p
  have hc := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hp := mem_chart_source X p
  exact (Atlas.vectorCoords_regularAt_iff hc hp (by simp)).mp
    ((hq.sharp_coords_smooth hg hc).contDiffAt
      ((chartAt X p).open_target.mem_nhds ((chartAt X p).map_source hp)))

theorem smoothCovector_iff :
    SmoothCovector q ↔ ContMDiff I (I).tangent ∞ (T% (sharp g q)) := by
  refine ⟨fun hq => hq.sharp_smooth hg,?_⟩
  intro h χ hχ i
  have hs : ContDiffOn ℝ ∞ (vectorCoords χ (sharp g q)) χ.target :=
    (Atlas.vectorCoords_regularOn hχ (by simp) isOpen_univ h.contMDiffOn).mono
      (fun _ hy => ⟨hy,mem_univ _⟩)
  apply (((hg.chart_metric hχ).smooth.clm_apply hs).clm_apply
    (contDiffOn_const (c := axis i))).congr
  intro y hy
  rw [lower_sharp_chart hg hχ hy]
  rfl

theorem SmoothCovector.delta_smooth (hq : SmoothCovector q) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (delta hg q) := by
  intro p
  let χ := chartAt X p
  have hc := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hp : p ∈ χ.source := mem_chart_source X _
  have hs := hq.sharp_coords_smooth hg hc
  have hd := hs.fderiv_of_isOpen χ.open_target (m := ∞) (by simp)
  have he := Chart.traceL.contDiff.comp_contDiffOn
    (hd.add ((hg.chart_metric hc).smooth_christoffel.clm_apply hs))
  apply (((he.contDiffAt (χ.open_target.mem_nhds (χ.map_source hp))).contMDiffAt).comp p
    (contMDiffAt_of_mem_maximalAtlas hc hp)).congr_of_eventuallyEq
  filter_upwards [χ.open_source.eventually_mem hp] with x hx
  exact hg.toSmoothMetric.divergence_inChart hc hx
    (((hq.sharp_smooth hg) x).mdifferentiableAt (by simp))

theorem sharp_support (q : Covector M) :
    vectorSupport (sharp g q) = closure {x | q x ≠ 0} := by
  apply congrArg closure
  ext x
  exact not_congr ((map_eq_zero_iff _ (hg.nondegenerate x)).symm.trans
    (by rw [lower_sharp hg]))

theorem CompactCovector.sharp_compact (hq : CompactCovector q) :
    IsCompact (vectorSupport (sharp g q)) := by
  rw [sharp_support hg]
  exact hq.compact

variable [T2Space M]

theorem CompactCovector.delta_compact (hq : CompactCovector q) : HasCompactSupport (delta hg q) :=
  HasCompactSupport.of_support_subset_isCompact (hq.sharp_compact hg)
    (Function.support_subset_iff'.mpr fun _ hx =>
      hg.toSmoothMetric.divergence_eq_zero ((hq.smooth.sharp_smooth hg).of_le (by simp)) hx)

omit [IsManifold I ∞ M] hg in
theorem CompactCovector.length_compact (hq : CompactCovector q) :
    HasCompactSupport (covectorLength g q) := by
  refine HasCompactSupport.of_support_subset_isCompact hq.compact
    (Function.support_subset_iff'.mpr fun x hx => ?_)
  have hz : q x = 0 := by_contra fun hn => hx (subset_closure hn)
  simp [covectorLength,hz]

end Curvature.Green
