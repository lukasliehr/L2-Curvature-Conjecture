import Curvature.Measure.Coarea.Regular.Basic
import Curvature.Measure.Coarea.LevelDensity

/-!
# Lapse density in regular level coordinates

Theorem 30.14 (`sc:coarea:regular-level`), density step. The first
coordinate of the adapted chart is the given function. Use the actual
induced metric on the free block and the singleton gradient Gram
matrix in the level density lemma.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Manifold Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Coarea

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I" => 𝓘(ℝ,E)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

namespace RegularLevel

variable {g : BilinearField 𝓘(ℝ,E) M} {U : Set M} {u : M → ℝ}
    (h : RegularLevel g U u)

open Chart
local notation "V" => Free E
local notation "J" => 𝓘(ℝ,Free E)
local notation "b" => EuclideanSpace.basisFun (Fin (finrank ℝ E - 1)) ℝ

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (a : OrthonormalBasis ι ℝ E)

variable (X : h.Folio) (s : ℝ) (q : level U u s) {y : Free E}

theorem slice_block (hy : y ∈ (X.slice s).target) :
    letI := (h.embedded s).charted
    let B := TemporalChart.frame h.frame b
    let z := h.split.symm (s,y)
    let T := MetricCoordinates.fromAtlas (X.slice_atlas (h.embedded s) q)
    (gram ((MetricCoordinates.fromAtlas X.smooth).form g z) B.toBasis).toBlocks₂₂ =
      gram (T.form (inducedField J I (Subtype.val : level U u s → M) g) y) (b).toBasis := by
  letI := (h.embedded s).charted
  letI := (h.embedded s).manifold
  have hz : h.split.symm (s,y) ∈ X.chart.target := hy
  dsimp only
  rw [MetricCoordinates.fromAtlas_form X.smooth g hz,
    MetricCoordinates.fromAtlas_form (X.slice_atlas (h.embedded s) q) _ hy,
    (h.embedded s).induced_in_slice g (X.slice s) q hy]
  ext i j
  change gram _ (TemporalChart.frame h.frame b).toBasis (.inr i) (.inr j) = _
  rw [gram_apply,gram_apply,OrthonormalBasis.coe_toBasis,
    TemporalChart.frame_space,TemporalChart.frame_space,SliceChart.induced_apply]
  rfl

theorem density_eq (hy : y ∈ (X.slice s).target) :
    letI := (h.embedded s).charted
    let z := h.split.symm (s,y)
    let T := MetricCoordinates.fromAtlas (X.slice_atlas (h.embedded s) q)
    (MetricCoordinates.fromAtlas X.smooth).density a g z =
      h.lapse (X.chart.symm z) *
        T.density b (inducedField J I (Subtype.val : level U u s → M) g) y := by
  letI := (h.embedded s).charted
  letI := (h.embedded s).manifold
  let B := TemporalChart.frame h.frame b
  let z := h.split.symm (s,y)
  let A := MetricCoordinates.fromAtlas X.smooth
  let T := MetricCoordinates.fromAtlas (X.slice_atlas (h.embedded s) q)
  let γ := inducedField J I (Subtype.val : level U u s → M) g
  have hz : z ∈ X.chart.target := hy
  have hp := X.subset (X.chart.map_target hz)
  have he : (gram (A.form g z) B.toBasis).toBlocks₂₂ = gram (T.form γ y) (b).toBasis :=
    h.slice_block X s q hy
  have hu : IsUnit (gram (A.form g z) B.toBasis).toBlocks₂₂ := by
    rw [he]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (h.induced s |>.chart_gram_posDef b T hy).det_pos.ne')
  have hd : MDifferentiableAt I 𝓘(ℝ,ℝ) u (A.toFun z) :=
    (h.smooth.contMDiffAt (h.open_set.mem_nhds hp)).mdifferentiableAt (by simp)
  have hc : ∀ i : Unit, EqOn (u ∘ A.toFun) (B.toBasis.coord (.inl i)) A.source := by
    rintro ⟨⟩ v hv
    have hh := X.coordinates (X.chart.symm v) (X.chart.map_target hv)
    rw [X.chart.right_inv hv] at hh
    exact hh.symm.trans (TemporalChart.frame_repr h.frame b v).symm
  have hf := (level_density_chart h.metric.toSmoothMetric A B.toBasis
    (fun _ : Unit => u) (y := z) hz (fun _ => hd) hc hu).2
  rw [he,Matrix.det_unique (n := Unit),Matrix.of_apply] at hf
  change A.density a g z = h.lapse (A.toFun z) * T.density b γ y
  have hh : 0 < g (A.toFun z) (gradient I g u (A.toFun z)) (gradient I g u (A.toFun z)) :=
    h.positive hp
  rw [MetricCoordinates.density,metricDensity_basis a B,metricDensity,hf,
    abs_of_pos hh,Real.sqrt_div (abs_nonneg _),MetricCoordinates.density,metricDensity,
    div_eq_mul_inv,mul_comm]
  rfl

end RegularLevel
end Curvature.Coarea
