import Curvature.Geometry.VolumeEvolution.Density
import Curvature.Geometry.FoliatedMetric.Second
import Curvature.Measure.Coarea.FoliationChart.Volume

/-!
# Evolution in charts of the actual leaves

For `st:geometry:volume-evolution-lemma`, the trace in a spatial
chart uses the chart representative of the geometric second form.
The measure is the pushforward of the restricted slice volume.
-/

open Filter Set Module MeasureTheory Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.NormalFoliation.Data

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E] {I : Opens ℝ}
    [IsManifold 𝓘(ℝ,E) ∞ M] (d : Data (E := E) I M) {χ : OpenPartialHomeomorph M E}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)

local notation "S" => 𝓘(ℝ,E)

/-- The trace of the second form restricted to a slice, in the chosen coordinates. -/
def meanIn (χ : OpenPartialHomeomorph M E) : ℝ × E → ℝ :=
  mean (d.spatialIn χ) (fun z => Atlas.coefficients χ (d.second z.1) z.2)

omit [Fintype ι] [DecidableEq ι] in
theorem meanIn_eq (t : I) (hχ : χ ∈ maximalAtlas S ∞ M) {z : ℝ × E}
    (hz : z ∈ (I : Set ℝ) ×ˢ χ.target) :
    d.meanIn χ z = mean (d.spatialIn χ)
      (k (d.lapseIn χ) (Atlas.coefficients (box t χ) d.metric)) z := by
  unfold meanIn mean shape
  dsimp only
  rw [d.second_inChart t hχ hz.1 hz.2]

theorem volume_evolution (hχ : χ ∈ maximalAtlas S ∞ M) {t : ℝ} (ht : t ∈ I)
    {x : E} (hx : x ∈ χ.target) :
    HasDerivAt (fun s => density b.toBasis (d.spatialIn χ) (s,x))
      (-d.lapseIn χ (t,x) * d.meanIn χ (t,x) * density b.toBasis (d.spatialIn χ) (t,x)) t := by
  let a : I := ⟨t,ht⟩
  have hz : (t,x) ∈ (I : Set ℝ) ×ˢ χ.target := ⟨ht,hx⟩
  rw [d.meanIn_eq a hχ hz]
  exact (d.block a hχ).volume_evolution hz b.toBasis

theorem density_eq (hχ : χ ∈ maximalAtlas S ∞ M)
    (hH : EqOn (d.meanIn χ) 0 ((I : Set ℝ) ×ˢ χ.target))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) {x : E} (hx : x ∈ χ.target) :
    density b.toBasis (d.spatialIn χ) (s,x) = density b.toBasis (d.spatialIn χ) (t,x) := by
  let a : I := ⟨s,hs⟩
  apply (d.block a hχ).density_eq b.toBasis I.isOpen d.interval x
    (fun _ hu => ⟨hu,hx⟩) _ hs ht
  intro u hu
  have hz : (u,x) ∈ (I : Set ℝ) ×ˢ χ.target := ⟨hu,hx⟩
  rw [← d.meanIn_eq a hχ hz]
  exact hH hz

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M]

open Classical in
/-- The extension by zero outside the open time domain has no effect on
the ordinary derivative of the integral at any time in the domain. -/
def chartVolume (χ : OpenPartialHomeomorph M E) (t : ℝ) : Measure E :=
  if ht : t ∈ I then
    (((d.riemannian t ht).volumeMeasure b).restrict χ.source).map χ
  else 0

theorem chart_volume (hχ : χ ∈ maximalAtlas S ∞ M) {t : ℝ} (ht : t ∈ I) :
    d.chartVolume b χ t = (volume.restrict χ.target).withDensity
      (fun x => ENNReal.ofReal (density b.toBasis (d.spatialIn χ) (t,x))) := by
  rw [chartVolume,dif_pos ht,Coarea.map_chart_volume b (d.riemannian t ht) hχ]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem χ.open_target.measurableSet] with x hx
  exact congrArg ENNReal.ofReal (Coarea.density_formula b (d.riemannian t ht) hχ hx)

theorem chart_integral (hχ : χ ∈ maximalAtlas S ∞ M) {t : ℝ} (ht : t ∈ I)
    (f : E → ℝ) :
    (Integrable f (d.chartVolume b χ t) ↔
      IntegrableOn (fun x => f x * density b.toBasis (d.spatialIn χ) (t,x)) χ.target) ∧
    (∫ x, f x ∂d.chartVolume b χ t) =
      ∫ x in χ.target, f x * density b.toBasis (d.spatialIn χ) (t,x) := by
  let w := fun x => ENNReal.ofReal ((MetricCoordinates.fromAtlas hχ).density b (d.h t) x)
  have he : AEMeasurable w (volume.restrict χ.target) :=
    ((Coarea.density_continuous b (d.riemannian t ht) hχ).aemeasurable
      χ.open_target.measurableSet).ennreal_ofReal
  have hi : ∀ᵐ x ∂volume.restrict χ.target, w x < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hw : (fun x => (w x).toReal • f x) =ᵐ[volume.restrict χ.target]
      fun x => f x * density b.toBasis (d.spatialIn χ) (t,x) := by
    filter_upwards [ae_restrict_mem χ.open_target.measurableSet] with x hx
    dsimp only [w]
    rw [ENNReal.toReal_ofReal (Coarea.density_positive b (d.riemannian t ht) hχ hx).le,
      Coarea.density_formula b (d.riemannian t ht) hχ hx,smul_eq_mul,mul_comm]
    rfl
  rw [chartVolume,dif_pos ht,Coarea.map_chart_volume b (d.riemannian t ht) hχ]
  exact ⟨(integrable_withDensity_iff_integrable_smul₀' he hi).trans (integrable_congr hw),
    (integral_withDensity_eq_integral_toReal_smul₀ he hi f).trans (integral_congr_ae hw)⟩

end Curvature.NormalFoliation.Data
