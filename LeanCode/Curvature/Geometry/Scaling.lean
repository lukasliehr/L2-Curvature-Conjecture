import Curvature.Geometry.Scaling.Geometry
import Curvature.Geometry.BorelNorm
import Curvature.Geometry.InclusionScaling.Regular

/-!
# Scaling curvature norms on an embedded spacelike hypersurface

`st:sequence:scaling`. Part (a) is `intrinsic` for any Riemannian
three-manifold and `geometry` together with `slice_volume` for an
embedding. In (b), `measurable_squares` applies to the inclusion both
before and after rescaling. The three equalities in `curvature_norms`
use one and the same restriction of each volume measure.

The ambient atlas includes the smooth extensions of convention C1.
The second fundamental form is differentiated on the slice, while the
ambient Riemann derivative is evaluated along the inclusion only after
the full tensor has been formed.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Scaling

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {ι : M → N} {T : ∀ p : M, TangentSpace J (ι p)}
    {o : DivCurl.TimeOrientation J g} (h : Hypersurface.Spacelike (E := E) g ι T o)
    [MeasurableSpace M] [BorelSpace M] (b : OrthonormalBasis (Fin 3) ℝ E)
    {r : ℝ} (hr : 0 < r)

local notation "I" => 𝓘(ℝ, E)

theorem measurable_squares (j : ℕ) :
    let ha : HasChartExtensions I I (id : M → M) := chartExtensions_of_smooth contMDiff_id
    let Dk := (Cap.jets ha h.spatial.toSmoothMetric (h.k_regular b.toBasis) (j+1)).val
    (Measurable fun x => ENNReal.ofReal
      (h.ambient.observerNorm (h.unit x) (h.ambient.jetTensor j (ι x)) ^ 2)) ∧
    (Measurable fun x => ENNReal.ofReal (h.spatial.tensorNorm (h.spatial.ricciJetTensor j x) ^ 2)) ∧
    (Measurable fun x => ENNReal.ofReal (h.spatial.tensorNorm (Dk x) ^ 2)) := by
  intro ha Dk
  exact ⟨h.ambient.measurable_jet_sq h.atlas h.smooth.continuous h.unit
    (fun a => (h.normal_smooth a).continuousOn) j, h.spatial.measurable_ricciJet_sq ha j,
    h.spatial.measurable_tensorNorm_sq
      (Cap.jets ha h.spatial.toSmoothMetric (h.k_regular b.toBasis) (j+1)).property⟩

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology N]

/-- Every derivative order and every Borel patch, including the whole
hypersurface. The identities also hold for arbitrary restricted sets. -/
theorem curvature_norms (j : ℕ) (A : Set M) :
    letI : SecondCountableTopology M := h.embedding.secondCountableTopology
    let h' := h.rescale hr
    let μ := (h.spatial.volumeMeasure b).restrict A
    let ν := (h'.spatial.volumeMeasure b).restrict A
    let ha : HasChartExtensions I I (id : M → M) := chartExtensions_of_smooth contMDiff_id
    let Dk := (Cap.jets ha h.spatial.toSmoothMetric (h.k_regular b.toBasis) (j+1)).val
    let Dk' := (Cap.jets ha h'.spatial.toSmoothMetric (h'.k_regular b.toBasis) (j+1)).val
    let c := ENNReal.ofReal (r ^ ((j:ℝ) + 1/2))
    h'.ambient.observerL2 h'.unit (fun x => h'.ambient.jetTensor j (ι x)) ν =
      c * h.ambient.observerL2 h.unit (fun x => h.ambient.jetTensor j (ι x)) μ ∧
    eLpNorm (fun x => h'.spatial.tensorNorm (h'.spatial.ricciJetTensor j x)) 2 ν =
      c * eLpNorm (fun x => h.spatial.tensorNorm (h.spatial.ricciJetTensor j x)) 2 μ ∧
    eLpNorm (fun x => h'.spatial.tensorNorm (Dk' x)) 2 ν =
      c * eLpNorm (fun x => h.spatial.tensorNorm (Dk x)) 2 μ := by
  letI : SecondCountableTopology M := h.embedding.secondCountableTopology
  intro h' μ ν ha Dk Dk' c
  exact ⟨curvature_scaling h.ambient hr h'.ambient h.unit h'.unit (slice_volume h hr b) j A,
    ricci_scaling b h.spatial hr h'.spatial j A,
    second_scaling b h.spatial hr h'.spatial ha (h.k_regular b.toBasis)
      (h'.k_regular b.toBasis) (h.second_tensor_scale hr) j A⟩

end Curvature.Scaling
