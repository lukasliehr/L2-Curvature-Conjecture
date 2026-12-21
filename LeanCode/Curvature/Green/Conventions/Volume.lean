import Curvature.Harmonic.Laplacian
import Curvature.Green.Conventions.Test
import Curvature.Hilbert.ManifoldEnergy.Measure
import Curvature.Measure.Coarea.FoliationChart.Volume

/-!
# Volume and relative compact support

Definition `st:green:conventions` (1). Use the same Borel measure as
the energy construction. The chart statements apply to arbitrary
smooth charts and the null-set statements to arbitrary subsets.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green

open Harmonic (X volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]

theorem test_univ (ψ : M → ℝ) :
    Test univ ∞ ψ ↔ ψ ∈ Hilbert.ManifoldEnergy.tests M := by
  change _ ↔ ContMDiff I R ∞ ψ ∧ HasCompactSupport ψ
  rw [Test,contMDiffOn_univ]
  exact and_congr_right fun _ => ⟨fun h => h.comp_homeomorph (Homeomorph.Set.univ M).symm,
    fun h => h.comp_homeomorph (Homeomorph.Set.univ M)⟩

local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {χ : OpenPartialHomeomorph M X}

theorem volume_singleton (p : M) : volumeMeasure hg {p} = 0 := by
  have hc := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  apply (Coarea.chart_null_iff b₀ hg hc (singleton_subset_iff.mpr (mem_chart_source X p))).mpr
  rw [image_singleton,measure_singleton]

theorem volume_nullSingletonClass : NullSingletonClass (volumeMeasure hg) := ⟨volume_singleton hg⟩

theorem completed_volume_nullSingletonClass : NullSingletonClass (volumeMeasure hg).completion :=
  ⟨fun p => volume_singleton hg p⟩

theorem volume_properties :
    SigmaFinite (volumeMeasure hg) ∧ SigmaFinite (volumeMeasure hg).completion ∧
    (∀ K : Set M, IsCompact K → volumeMeasure hg K < ⊤) ∧
    (∀ U : Set M, IsOpen U → U.Nonempty → 0 < volumeMeasure hg U) ∧
    NullSingletonClass (volumeMeasure hg) := by
  obtain ⟨h,h',hk⟩ := Coarea.chart_volume_properties b₀ hg
  exact ⟨h,h',fun K hK => (hk K hK).1,fun _ => Coarea.volume_open_pos b₀ hg,
    volume_nullSingletonClass hg⟩

theorem chart_volume (hχ : χ ∈ maximalAtlas I ∞ M) :
    ((volumeMeasure hg).restrict χ.source).map χ =
      (volume.restrict χ.target).withDensity
        (fun y => ENNReal.ofReal (Real.sqrt (Harmonic.metricMatrix χ g y).det)) := by
  rw [show ((volumeMeasure hg).restrict χ.source).map χ = _ from
    Coarea.map_chart_volume b₀ hg hχ]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem χ.open_target.measurableSet] with y hy
  rw [Coarea.density_formula b₀ hg hχ hy]
  rw [Harmonic.gram_metricMatrix]

include hg in
omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem density_pos (hχ : χ ∈ maximalAtlas I ∞ M) {y : X} (hy : y ∈ χ.target) :
    0 < Real.sqrt (Harmonic.metricMatrix χ g y).det := by
  have hh := Coarea.density_positive b₀ hg hχ hy
  rw [Coarea.density_formula b₀ hg hχ hy] at hh
  rwa [Harmonic.gram_metricMatrix] at hh

theorem chart_null (hχ : χ ∈ maximalAtlas I ∞ M) {A : Set M} (hs : A ⊆ χ.source) :
    (volumeMeasure hg A = 0 ↔ volume (χ '' A) = 0) ∧
    ((volumeMeasure hg).completion A = 0 ↔ (volume : Measure X).completion (χ '' A) = 0) :=
  ⟨Coarea.chart_null_iff b₀ hg hχ hs,Coarea.chart_completed_null_iff b₀ hg hχ hs⟩

end Curvature.Green
