import Curvature.Bel.Boundary.Continuity
import Curvature.Bel.Boundary.Transition

/-!
# The boundary measure determined by a normal field

For `st:bel:boundary` glue the positive Gram densities on the
hypersurface. The transition proof applies to every admissible C¹
parametrization, including the preferred boundary charts. The
resulting Borel measure is independent of the normalized transversal.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Bel.Boundary.Surface

variable {F H K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {j : M → N} {g : BilinearField J N}
    [FiniteDimensional ℝ F] [IsManifold J 1 N] {W V X : Along J j}
    (h : Surface I J g j W) (hv : Normalized g W V)

def weighted (C : MetricCoordinates I M) : DensityChart E M where
  toPartialEquiv := C.toPartialEquiv
  source_measurable := C.source_measurable
  target_open := C.target_open
  parametrization_cont := C.parametrization.continuousOn
  coordinates_cont := C.coordinates.continuousOn
  weight := h.density C V
  weight_cont := h.density_continuous C hv.continuous
  weight_pos := fun _ hx => h.density_pos C hv hx

theorem compatible (C D : MetricCoordinates I M) :
    (h.weighted hv C).Compatible (h.weighted hv D) ∅ :=
  fun x hx hp _ => ⟨C.transitionD D x,C.transition_deriv D hx hp,h.transition V C D hp⟩

variable [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem cover : (⋃ C, (h.weighted hv C).target) = univ :=
  iUnion_eq_univ_iff.mpr fun p => ⟨MetricCoordinates.preferred I p,mem_extChartAt_source _⟩

theorem unique :
    ∃! μ : Measure M, ∀ C : MetricCoordinates I M, μ.restrict C.target =
      (h.weighted hv C).localMeasure := by
  apply DensityChart.existsUnique_measure (h.cover hv) MeasurableSet.empty
  · intro C
    simp [DensityChart.patch]
  exact h.compatible hv

def measure : Measure M := (h.unique hv).exists.choose

theorem restrict (C : MetricCoordinates I M) :
    (h.measure hv).restrict C.target = (h.weighted hv C).localMeasure :=
  (h.unique hv).exists.choose_spec C

theorem properties :
    IsLocallyFiniteMeasure (h.measure hv) ∧ (∀ K, IsCompact K → h.measure hv K < ⊤) ∧
      SigmaFinite (h.measure hv) := by
  obtain ⟨hl,hk,hs,_⟩ := DensityChart.measure_properties (h.cover hv) MeasurableSet.empty
    (by intro C; simp [DensityChart.patch]) (h.restrict hv)
  exact ⟨hl,hk,hs⟩

theorem lintegral_patch (C : MetricCoordinates I M) {f : M → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p in C.target, f p ∂(h.measure hv)) =
      ∫⁻ x in C.source, f (C.toFun x) * ENNReal.ofReal (h.density C V x) := by
  rw [h.restrict hv]
  exact (h.weighted hv C).lintegral_localMeasure hf

theorem eq_measure_of_lintegral {μ : Measure M}
    (hm : ∀ C : MetricCoordinates I M, ∀ f : M → ℝ≥0∞, Measurable f →
      (∫⁻ p in C.target, f p ∂μ) =
        ∫⁻ x in C.source, f (C.toFun x) * ENNReal.ofReal (h.density C V x)) :
    μ = h.measure hv := by
  refine (h.unique hv).unique (fun C => Measure.ext_of_lintegral _ (fun f hf => ?_))
    (h.restrict hv)
  exact (hm C f hf).trans ((h.weighted hv C).lintegral_localMeasure hf).symm

theorem independent_measure (hx : Normalized g W X) : h.measure hx = h.measure hv := by
  apply h.eq_measure_of_lintegral hv
  intro C f hf
  rw [h.lintegral_patch hx C hf]
  apply setLIntegral_congr_fun C.source_measurable
  intro y hy
  exact congrArg (fun r => f (C.toFun y) * ENNReal.ofReal r)
    (h.density_eq C hy (V := X) (X := V) (hx.pairing _) (hv.pairing _))

/-- The parameter boundary carries zero measure whenever the ambient
model boundary does. The half-space specialization follows below. -/
theorem boundary_null (hI : MeasureTheory.volume (frontier (range I)) = 0) :
    h.measure hv (I.boundary M) = 0 := by
  let ψ := fun p : M => h.weighted hv (MetricCoordinates.preferred I p)
  have hc : (⋃ p, (ψ p).target) = univ :=
    iUnion_eq_univ_iff.mpr fun p => ⟨p,mem_extChartAt_source _⟩
  have hn (a : M) : MeasureTheory.volume ((ψ a).patch (I.boundary M)) = 0 := by
    apply measure_mono_null _ hI
    intro y hy
    have hy' : y ∈ (extChartAt I a).target := hy.1
    let p := (extChartAt I a).symm y
    have hp : p ∈ (chartAt H a).source :=
      (extChartAt_source (I := I) a).le ((extChartAt I a).map_target hy')
    have hb : I.IsBoundaryPoint p := hy.2
    have ht : extChartAt I a p ∈ frontier (extChartAt I a).target :=
      (ModelWithCorners.isBoundaryPoint_iff_of_mem_atlas (I := I) one_ne_zero
        (chart_mem_atlas H a) hp).mp hb
    rw [show extChartAt I a p = y from (extChartAt I a).right_inv hy'] at ht
    refine ⟨subset_closure (extChartAt_target_subset_range a hy'),fun he => ht.2 ?_⟩
    rw [extChartAt_target,interior_inter,
      ((chartAt H a).open_target.preimage I.continuous_symm).interior_eq]
    rw [extChartAt_target] at hy'
    exact ⟨hy'.1,he⟩
  exact (DensityChart.measure_properties hc
    (ModelWithCorners.isClosed_boundary (I := I) one_ne_zero).measurableSet hn
    (fun p => h.restrict hv (MetricCoordinates.preferred I p))).2.2.2

end Curvature.Bel.Boundary.Surface
