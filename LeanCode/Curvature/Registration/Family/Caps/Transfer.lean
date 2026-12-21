import Curvature.Harmonic.Chart
import Curvature.Registration.FamilyBackground
import Curvature.ScalarRegion.CutData.Basic

/-!
# Volume transfer on a Borel part of a cap

Lemma 125.14 (`st:fd188-2:caps`). A chart uses the full three-dimensional
leaf metric. Its restriction to a Borel set still uses all three tangent
directions in the density, even when the set has no interior.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family.Caps

open Harmonic (X volumeMeasure)
open ScalarRegion (areaWeight column)
local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [MeasurableSpace M] [BorelSpace M] (χ : MetricCoordinates S M)
    {E : Set X}

omit [MeasurableSpace M] [BorelSpace M] in
theorem image_eq (hs : E ⊆ χ.source) :
    χ.toFun '' E = χ.target ∩ χ.invFun ⁻¹' E := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨χ.map_source' (hs hx),by rw [mem_preimage,χ.left_inv' (hs hx)]; exact hx⟩
  · exact fun hp => ⟨χ.invFun p,hp.2,χ.right_inv' hp.1⟩

theorem image_borel (he : MeasurableSet E) (hs : E ⊆ χ.source) :
    MeasurableSet (χ.toFun '' E) := by
  rw [image_eq χ hs,← Subtype.image_preimage_coe]
  exact MeasurableSet.subtype_image χ.target_open.measurableSet
    (χ.coordinates.continuousOn.restrict.measurable he)

omit [MeasurableSpace M] [BorelSpace M] in
theorem inverse_image (hs : E ⊆ χ.source) : χ.invFun '' (χ.toFun '' E) = E := by
  rw [image_image]
  exact (EqOn.image_eq (fun _ hx => χ.left_inv' (hs hx) : EqOn (χ.invFun ∘ χ.toFun) id E)).trans
    (image_id _)

variable {g : BilinearField S M} (hg : IsRiemannian S g)

include hg in
omit [MeasurableSpace M] [BorelSpace M] in
theorem density {G : Chart.Form Bel.ChartPoint} {d : X →L[ℝ] ℝ} {x : X} (hx : x ∈ χ.source)
    (he : ∀ v w, χ.form g x v w = G (column d v) (column d w)) :
    χ.density b₀ g x = areaWeight G d := by
  rw [hg.chart_density b₀ χ hx,areaWeight]
  congr 2
  ext i j
  simp only [Chart.gram_apply,Matrix.of_apply,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  exact he _ _

variable [IsManifold S ∞ M] [SecondCountableTopology M]
    {V : Set X} {ρ : X → ℝ} (he : MeasurableSet E) (hs : E ⊆ χ.source) (hv : E ⊆ V)
    (hw : EqOn ρ (χ.density b₀ g) E)

def induced (V : Set X) (ρ : X → ℝ) :=
  (volume.restrict V).withDensity fun x => ENNReal.ofReal (ρ x)

include he hs hv hw in
theorem integral {f : M → ℝ≥0∞} (hf : Measurable f) {u : X → ℝ≥0∞}
    (hu : EqOn u (f ∘ χ.toFun) E) :
    (∫⁻ x in E, u x ∂induced V ρ) =
      ∫⁻ p in χ.toFun '' E, f p ∂volumeMeasure hg := by
  have hh : ContinuousOn ρ E := ((χ.density_continuous b₀ hg.toSmoothMetric).mono hs).congr hw
  have hi := DensityChart.lintegral_patch (X := χ.weighted b₀ hg.toSmoothMetric)
    (hg.toSmoothMetric.volumeMeasure_restrict b₀ χ) hf (image_borel χ he hs)
    (show χ.toFun '' E ⊆ χ.target from (image_eq χ hs).le.trans inter_subset_left)
  change _ = ∫⁻ x in χ.invFun '' (χ.toFun '' E),
    f (χ.toFun x) * ENNReal.ofReal (χ.density b₀ g x) at hi
  rw [inverse_image χ hs] at hi
  refine Eq.trans ?_ hi.symm
  rw [induced,restrict_withDensity he,Measure.restrict_restrict_of_subset hv,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
      (hh.aemeasurable he).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setLIntegral_congr_fun he fun x hx => ?_
  dsimp only [Pi.mul_apply]
  rw [hu hx,hw hx,Function.comp_apply,mul_comm]

include he hs hv hw in
theorem measure :
    ((induced V ρ).restrict E).map χ.toFun =
      (volumeMeasure hg).restrict (χ.toFun '' E) := by
  have hm : AEMeasurable χ.toFun ((induced V ρ).restrict E) := by
    rw [induced,restrict_withDensity he,Measure.restrict_restrict_of_subset hv]
    exact ((χ.parametrization.continuousOn.mono hs).aemeasurable he).mono_ac
      (withDensity_absolutelyContinuous _ _)
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map' hf.aemeasurable hm]
  exact integral χ hg he hs hv hw hf (fun _ _ => rfl)

end Curvature.Registration.Family.Caps
