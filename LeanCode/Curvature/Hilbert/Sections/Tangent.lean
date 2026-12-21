import Curvature.Hilbert.Sections.Frame
import Curvature.Harmonic.Laplacian
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Measurable coordinates for differentials

For `st:hilbert-a:identification`, use the metric on tangent spaces to
represent covectors by their Riesz vectors. Thus an orthonormal tangent
frame reads an actual differential by applying its isometry to the
Riemannian gradient, with precisely the dual norm.
-/

open Filter MeasureTheory Set Bundle Manifold
open scoped Bundle ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Hilbert.Sections

open Harmonic (X)
local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {t : M → ℝ}
local notation "T" => (fun x : M => TangentSpace I x)

theorem tangent_frame [SecondCountableTopology M] :
    letI : RiemannianBundle T := hg.tangentMetric
    Nonempty (Frame X T 3) := by
  letI : RiemannianBundle T := hg.tangentMetric
  letI : IsContMDiffRiemannianBundle I ∞ X T :=
    ⟨hg.bundleMetric.inner,hg.bundleMetric.contMDiff,fun _ _ _ => rfl⟩
  exact measurable_frame I (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

include hg in
theorem gradient_continuous (ht : ContMDiff I 𝓘(ℝ,ℝ) ∞ t) :
    Continuous (fun x => TotalSpace.mk' X x (gradient I g t x)) := by
  have ht' : ContMDiffOn I 𝓘(ℝ,ℝ) 2 t univ :=
    ht.contMDiffOn.of_le (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  exact continuousOn_univ.mp (Harmonic.gradient_regular hg.toSmoothMetric isOpen_univ ht').continuousOn

include hg in
theorem gradient_measurable [MeasurableSpace M] [OpensMeasurableSpace M]
    (ht : ContMDiff I 𝓘(ℝ,ℝ) ∞ t) :
    MeasurableSection X (gradient I g t) :=
  of_continuous (gradient_continuous hg ht)

theorem gradient_norm_continuous (ht : ContMDiff I 𝓘(ℝ,ℝ) ∞ t) :
    letI : RiemannianBundle T := hg.tangentMetric
    Continuous (fun x => ‖gradient I g t x‖) := by
  letI : RiemannianBundle T := hg.tangentMetric
  letI : IsContinuousRiemannianBundle X T :=
    ⟨hg.bundleMetric.inner,hg.bundleMetric.contMDiff.continuous,fun _ _ _ => rfl⟩
  have hc := gradient_continuous hg ht
  have h := Continuous.inner_bundle (F := X) (b := id) (v := gradient I g t)
    (w := gradient I g t) hc hc
  simpa only [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] using! h.sqrt

/-- Linear isometry from the metric dual fibre onto the Euclidean model. -/
def cotangentIso :
    letI : RiemannianBundle T := hg.tangentMetric
    Frame X T 3 → ∀ x : M, StrongDual ℝ (TangentSpace I x) ≃ₗᵢ[ℝ] Model 3 := by
  letI : RiemannianBundle T := hg.tangentMetric
  intro U x
  letI := tangent_finite I x
  letI := FiniteDimensional.complete ℝ (TangentSpace I x)
  let L : TangentSpace I x ≃ₗᵢ[ℝ] StrongDual ℝ (TangentSpace I x) :=
    InnerProductSpace.toDual ℝ (TangentSpace I x)
  exact L.symm.trans (U.iso x)

theorem cotangentIso_symm :
    letI : RiemannianBundle T := hg.tangentMetric
    ∀ (U : Frame X T 3) (x : M) (b : Model 3),
      (cotangentIso hg U x).symm b = g x ((U.iso x).symm b) := by
  letI : RiemannianBundle T := hg.tangentMetric
  intro U x b
  exact congrArg (fun k : BilinearField I M => k x ((U.iso x).symm b)) hg.bundleMetric_inner

theorem cotangentIso_differential (t : M → ℝ) :
    letI : RiemannianBundle T := hg.tangentMetric
    ∀ (U : Frame X T 3) (x : M), cotangentIso hg U x (mvfderiv I t x) =
      U.toCoords (gradient I g t) x := by
  letI : RiemannianBundle T := hg.tangentMetric
  intro U x
  apply (cotangentIso hg U x).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply,cotangentIso_symm,Frame.toCoords,
    LinearIsometryEquiv.symm_apply_apply]
  exact ContinuousLinearMap.ext fun v => (hg.gradient_pairing t x v).symm

theorem measurable_differential [MeasurableSpace M] [OpensMeasurableSpace M]
    (ht : ContMDiff I 𝓘(ℝ,ℝ) ∞ t) :
    letI : RiemannianBundle T := hg.tangentMetric
    ∀ U : Frame X T 3, Measurable (fun x => cotangentIso hg U x (mvfderiv I t x)) := by
  letI : RiemannianBundle T := hg.tangentMetric
  intro U
  simp only [cotangentIso_differential]
  exact U.measurable_toCoords (gradient_measurable hg ht)

end Curvature.Hilbert.Sections
