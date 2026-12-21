import Curvature.Measure.Coarea.NullMeasures.Chart
import Curvature.Measure.Coarea.NullBoundary

/-!
# Local finiteness and the boundary identification

For sc:coarea:null-measures (ii), the adapted chart weight J is positive
and continuous even before the eikonal condition is imposed. Its local
measure is exactly the corresponding restriction of the time measure.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open NullSetting


namespace NullSetting
open SpacetimeChart

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    {f : M → ℝ≥0∞}

variable (s : ℝ)

/-- The time-area density is measured in the increasing time coordinates. -/
def sheetChart [Nonempty (Sheet u s)] (X : SpacetimeChart I J t u h.spacetimeSplit) :
    DensityChart SheetModel (Sheet u s) := by
  letI := (h.atlas s).charted
  let C := X.levelCoordinates s (h.atlas s)
  refine ⟨X.levelMap s,C.source_measurable,C.target_open,C.parametrization.continuousOn,
    C.coordinates.continuousOn,(X.Jarea g) ∘ insertLabel h.spacetimeSplit s,?_,?_⟩
  · exact (X.continuous_area h.metric.toSmoothMetric).comp
      (insertLabel_smooth _ _).continuous.continuousOn (mapsTo_preimage _ _)
  · exact fun _ hw => X.Jarea_pos h hw

variable [FiniteDimensional ℝ V]
    [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)]
    [∀ r, BorelSpace (P r)] [∀ r, SecondCountableTopology (P r)]

variable [SecondCountableTopology M]

theorem nuT_restrict [Nonempty (Sheet u s)] (X : SpacetimeChart I J t u h.spacetimeSplit) :
    (h.nuT s).restrict (h.sheetChart s X).target = (h.sheetChart s X).localMeasure := by
  apply Measure.ext_of_lintegral
  intro F hF
  exact (h.nuT_local s X hF).trans ((h.sheetChart s X).lintegral_localMeasure hF).symm

theorem nuT_locallyFinite : IsLocallyFiniteMeasure (h.nuT s) := by
  constructor
  intro q
  letI : Nonempty (Sheet u s) := ⟨q⟩
  obtain ⟨X,hx⟩ := h.adapted h.spacetimeSplit q.val
  let D := h.sheetChart s X
  obtain ⟨W,hw,ho,hs,hlt⟩ := D.finite_neighborhood (p := q) hx
  refine ⟨W,hw,?_⟩
  rwa [DensityChart.measure_apply_of_restrict (h.nuT_restrict s X) ho.measurableSet hs]

theorem nuL_locallyFinite : IsLocallyFiniteMeasure (h.nuL s) := by
  letI := h.nuT_locallyFinite s
  exact IsLocallyFiniteMeasure.withDensity_ofReal (μ := h.nuT s)
    (h.toTemporalSlab.lapse_continuous.comp continuous_subtype_val)

theorem compact_finite (K : Set (Sheet u s)) (hk : IsCompact K) :
    h.nuT s K < ⊤ ∧ h.nuL s K < ⊤ := by
  letI := h.nuT_locallyFinite s
  letI := h.nuL_locallyFinite s
  exact ⟨hk.measure_lt_top,hk.measure_lt_top⟩

theorem nuL_boundary (ho : h.Optical) : h.nuL s = h.boundaryMeasure ho s := by
  apply h.eq_boundary_measure ho s
  intro hne X F hF
  exact h.nuL_local s X hF

end NullSetting
end Curvature.Coarea
