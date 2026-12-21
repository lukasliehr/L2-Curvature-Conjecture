import Curvature.Measure.Coarea.SpacetimeChart.Relative
import Curvature.Measure.Coarea.NullSetting.Section
import Curvature.Measure.Coarea.Temporal.Chart

/-!
# Time and level as the first two coordinates

The smooth relative charts in st:coarea:spacetime-chart. The coordinate
domain is relatively open over the allowed real times. The direction of
the time coordinate is the same at both ends.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open NullSetting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {J : Time.Domain} {t u : M → ℝ} {D : E ≃L[ℝ] (ℝ × ℝ) × Plane}

def timeRow (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) Plane).comp D.toContinuousLinearMap)

def labelRow (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) Plane).comp D.toContinuousLinearMap)

theorem timeRow_surjective (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) : Function.Surjective (timeRow D) := by
  intro r
  refine ⟨D.symm ((r,0),0), ?_⟩
  change (D _).1.1 = _
  rw [D.apply_symm_apply]

structure SpacetimeChart (I : ModelWithCorners ℝ E H) (J : Time.Domain) (t u : M → ℝ)
    (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) extends PartialEquiv E M where
  W : Set E
  open_W : IsOpen W
  source_eq : source = W ∩ timeRow D ⁻¹' J.carrier
  target_open : IsOpen target
  parametrization : ContMDiffOn 𝓘(ℝ,E) I ∞ toFun source
  coordinates : ContMDiffOn I 𝓘(ℝ,E) ∞ invFun target
  time : ∀ y ∈ source, t (toFun y) = timeRow D y
  label : ∀ y ∈ source, u (toFun y) = labelRow D y

namespace SpacetimeChart

variable (X : SpacetimeChart I J t u D)

theorem unique : UniqueDiffOn ℝ X.source :=
  X.source_eq.symm ▸ unique_time_side J _ (timeRow_surjective D) X.open_W

def metricCoordinates : MetricCoordinates I M where
  toPartialEquiv := X.toPartialEquiv
  source_borel := by
    letI := borel E
    letI : BorelSpace E := ⟨rfl⟩
    rw [X.source_eq]
    exact X.open_W.measurableSet.inter (J.connected.measurableSet.preimage
      (timeRow D).continuous.measurable)
  source_unique := X.unique
  target_open := X.target_open
  parametrization := X.parametrization.of_le (by simp)
  coordinates := X.coordinates.of_le (by simp)

theorem row {f : M → ℝ} {L : E →L[ℝ] ℝ}
    (hf : ContMDiff I 𝓘(ℝ,ℝ) 1 f) (he : ∀ y ∈ X.source, f (X.toFun y) = L y)
    {y : E} (hy : y ∈ X.source) (v : E) :
    mvfderiv I f (X.toFun y) (X.metricCoordinates.paramD y v) = L v := by
  have H := mfderiv_comp_mfderivWithin y (hf.mdifferentiable one_ne_zero (X.toFun y))
    ((X.parametrization y hy).mdifferentiableWithinAt (by simp)) (X.unique y hy).uniqueMDiffWithinAt
  have h : EqOn (f ∘ X.toFun) L X.source := fun _ hz => he _ hz
  rw [mfderivWithin_eq_fderivWithin, fderivWithin_congr h (h hy), L.fderivWithin (X.unique y hy)] at H
  exact (DFunLike.congr_fun H v).symm

theorem inv_time {p : M} (hp : p ∈ X.target) : timeRow D (X.invFun p) = t p := by
  rw [← X.time _ (X.map_target' hp), X.right_inv' hp]

theorem inv_label {p : M} (hp : p ∈ X.target) : labelRow D (X.invFun p) = u p := by
  rw [← X.label _ (X.map_target' hp), X.right_inv' hp]

def free (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) : Plane →L[ℝ] E :=
  D.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Plane)

theorem free_apply (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) (v : Plane) :
    free D v = D.symm ((0,0),v) := rfl

theorem time_free (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) (v : Plane) : timeRow D (free D v) = 0 := by
  change (D (free D v)).1.1 = 0
  rw [free_apply, D.apply_symm_apply]

theorem label_free (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) (v : Plane) : labelRow D (free D v) = 0 := by
  change (D (free D v)).1.2 = 0
  rw [free_apply, D.apply_symm_apply]

end SpacetimeChart
end Curvature.Coarea
