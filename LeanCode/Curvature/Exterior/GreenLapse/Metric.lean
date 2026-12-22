import Curvature.Calculus.LapseEnergy.Tests
import Curvature.Green.Comparison
import Curvature.Initial.Local.Ambient
import Curvature.Initial.LapseCoefficients.Tangent
import Curvature.Measure.Coarea.FoliationChart.Volume
import Curvature.Weighted.TensorChange.Ellipticity

/-!
# The global chart for the local Poisson estimate

Lemma 70.15 (`st:fd094-1:green-lapse`). The metric has a single
ellipticity parameter and no assumption at infinity. Work with the
identity chart and identify both its measure and its differential
length with the Cartesian conventions on the normal slices.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GreenLapse

open Harmonic (X volumeMeasure)
open Initial.Local (ambient)
open Parabolic.Graph (Field metricGradient gradientLength)
open Sobolev (classicalGradient)

local notation "I" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

structure Metric (Λ : ℝ) (g : Field) : Prop where
  one : 1 ≤ Λ
  smooth : ContDiff ℝ ∞ g
  positive : ∀ x, (g x).PosDef
  bounds : ∀ x, Weighted.TensorChange.Comparable (g x) Λ⁻¹ Λ

theorem chart : OpenPartialHomeomorph.refl X ∈ maximalAtlas I ∞ X := chart_mem_maximalAtlas 0

theorem entries (u : X → ℝ) :
    Green.entries (OpenPartialHomeomorph.refl X) (mvfderiv I u) = classicalGradient u := by
  funext x
  apply PiLp.ext
  intro i
  simp only [Green.entries,OpenPartialHomeomorph.refl_symm,OpenPartialHomeomorph.refl_apply,
    PiLp.toLp_apply,mvfderiv,mfderiv_eq_fderiv]
  change fderiv ℝ u x (fderiv ℝ id x (Sobolev.axis i)) = fderiv ℝ u x (Sobolev.axis i)
  rw [fderiv_id]
  rfl

namespace Metric
variable {Λ : ℝ} {g : Field} (h : Metric Λ g)
include h

theorem riemannian : IsRiemannian I (ambient g) :=
  (show Initial.Local.SmoothData g g from ⟨h.smooth,h.smooth,h.positive,
    fun x => Matrix.isHermitian_iff_isSymm.mp (h.positive x).isHermitian⟩).riemannian

theorem comparison : Green.Comparison (ambient g) (OpenPartialHomeomorph.refl X) univ Λ := by
  refine ⟨Subset.rfl,h.one,?_⟩
  intro y _ v
  rw [ambient,Temporal.Interior.coefficients_refl,RicciCoordinates.field,Parabolic.Graph.form_dot]
  exact h.bounds y v

theorem volume_eq : volumeMeasure h.riemannian = Initial.Continuity.dV g := by
  have he := Coarea.map_chart_volume b₀ h.riemannian chart
  change ((volumeMeasure h.riemannian).restrict univ).map id =
    (volume.restrict (univ : Set X)).withDensity _ at he
  rw [Measure.restrict_univ,Measure.map_id,Measure.restrict_univ] at he
  rw [he,Initial.Continuity.dV]
  apply congrArg (Measure.withDensity volume)
  funext y
  rw [Coarea.density_formula b₀ h.riemannian chart (mem_univ y),
    ambient,Temporal.Interior.coefficients_refl]
  exact congrArg (fun A : Einstein.Mat 3 => ENNReal.ofReal (Real.sqrt A.det))
    (RicciCoordinates.gram_form (g y))

theorem gradient_eq (u : X → ℝ) (x : X) :
    gradient I (ambient g) u x = metricGradient g u x := by
  apply (h.riemannian.toSmoothMetric.invertible x).injective
  apply ContinuousLinearMap.ext
  intro v
  rw [h.riemannian.toSmoothMetric.gradient_pairing,mvfderiv,mfderiv_eq_fderiv]
  exact (Initial.LapseCoefficients.musical (h.positive x) (fderiv ℝ u x) v).symm

theorem length_eq (u : X → ℝ) : h.riemannian.differentialNorm u = gradientLength g u := by
  funext x
  rw [← Green.Acceleration.length_eq,h.gradient_eq]
  rfl

theorem differential_le (u : X → ℝ) (x : X) :
    h.riemannian.differentialNorm u x ≤ Real.sqrt Λ * ‖classicalGradient u x‖ := by
  have hh := (h.comparison.covector h.riemannian chart
    (show x ∈ OpenPartialHomeomorph.refl X '' univ from ⟨x,mem_univ _,rfl⟩) (mvfderiv I u)).2
  rw [entries] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (zero_le_one.trans h.one),← Green.LapseEnergy.energy_length]
  exact hh

end Metric
end Curvature.Exterior.GreenLapse
