import Curvature.Angular.Arc.Differential
import Curvature.Angular.Sphere
import Curvature.Geometry.Frames.Plane
import Curvature.Measure.Surface

/-!
# Round area Jacobian in a spherical parametrization

For Lemma 90.30 (`st:fd136-3:cross-map`), use the norm of the tangent
plane as a subspace of the ambient three-space. The differential of the
inclusion identifies this plane with the manifold tangent space.
-/

open MeasureTheory Metric Set Module
open scoped ENNReal Manifold ContDiff RealInnerProductSpace Topology

noncomputable section

namespace Curvature.Angular

instance space_finrank_three : Fact (finrank ℝ Space = 2 + 1) := ⟨by simp [Space]⟩

/-- The tangent plane with its induced Euclidean length. -/
def planeAt (z : Sphere) : Submodule ℝ Space := (tangentIncl z).range

theorem planeAt_eq (z : Sphere) : planeAt z = (ℝ ∙ (z : Space))ᗮ := tangentIncl_range z

theorem planeAt_finrank (z : Sphere) : finrank ℝ (planeAt z) = 2 := by
  rw [planeAt_eq]
  exact Submodule.finrank_orthogonal_span_singleton (n := 2) (ne_zero_of_mem_unit_sphere z)

def identifyPlane (z : Sphere) : TangentSpace (𝓡 2) z ≃ₗ[ℝ] planeAt z :=
  LinearEquiv.ofInjective (tangentIncl z).toLinearMap (tangentIncl_injective z)

theorem identifyPlane_coe (z : Sphere) (v : TangentSpace (𝓡 2) z) :
    (identifyPlane z v : Space) = tangentIncl z v := rfl

/-- Differential between the two Euclidean planes. -/
def roundDifferential (M : Sphere → Sphere) (z : Sphere) :
    planeAt z →ₗ[ℝ] planeAt (M z) :=
  (identifyPlane (M z)).toLinearMap ∘ₗ (mfderiv (𝓡 2) (𝓡 2) M z).toLinearMap ∘ₗ
    (identifyPlane z).symm.toLinearMap

theorem roundDifferential_apply (M : Sphere → Sphere) (z : Sphere)
    (v : TangentSpace (𝓡 2) z) :
    roundDifferential M z (identifyPlane z v) =
      identifyPlane (M z) (mfderiv (𝓡 2) (𝓡 2) M z v) := by
  simp [roundDifferential]

def roundJacobian (M : Sphere → Sphere) (z : Sphere) : ℝ :=
  (roundDifferential M z).normDet

theorem roundJacobian_nonneg (M : Sphere → Sphere) (z : Sphere) :
    0 ≤ roundJacobian M z := (roundDifferential M z).normDet_nonneg

/-- Absolute determinant in any orthonormal bases of the source and target planes. -/
theorem roundJacobian_eq_abs_det (M : Sphere → Sphere) (z : Sphere)
    (b : OrthonormalBasis (Fin 2) ℝ (planeAt z))
    (c : OrthonormalBasis (Fin 2) ℝ (planeAt (M z))) :
    roundJacobian M z = |((roundDifferential M z).toMatrix b.toBasis c.toBasis).det| := by
  rw [roundJacobian, LinearMap.normDet_eq_norm_det_toMatrix _ b c, Real.norm_eq_abs]

abbrev ChartPlane := EuclideanSpace ℝ (Fin 2)

def chartDifferential (u : ChartPlane → Sphere) (y : ChartPlane) :
    ChartPlane →ₗ[ℝ] planeAt (u y) :=
  (identifyPlane (u y)).toLinearMap ∘ₗ (mfderiv 𝓘(ℝ, ChartPlane) (𝓡 2) u y).toLinearMap

def chartDensity (u : ChartPlane → Sphere) (y : ChartPlane) : ℝ :=
  surfaceJacobian (fderiv ℝ (fun x => (u x : Space)) y)

variable {u : ChartPlane → Sphere} {M : Sphere → Sphere}

theorem chartDensity_continuous (hu : ContMDiff 𝓘(ℝ, ChartPlane) (𝓡 2) 1 u) :
    Continuous (chartDensity u) := by
  have hc : ContDiff ℝ 1 (fun y => (u y : Space)) := (contMDiff_coe_sphere.comp hu).contDiff
  exact continuous_surfaceJacobian.comp (hc.continuous_fderiv one_ne_zero)

theorem chartDensity_eq_normDet (hu : ContMDiff 𝓘(ℝ, ChartPlane) (𝓡 2) 1 u)
    (y : ChartPlane) : chartDensity u y = (chartDifferential u y).normDet := by
  have h : (fderiv ℝ (fun x => (u x : Space)) y).toLinearMap =
      (planeAt (u y)).subtype ∘ₗ chartDifferential u y := by
    apply LinearMap.ext
    intro w
    have hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Space) (Subtype.val : Sphere → Space) (u y) :=
      (contMDiff_coe_sphere (m := 1) (u y)).mdifferentiableAt one_ne_zero
    have d := mfderiv_comp_apply y hg ((hu y).mdifferentiableAt one_ne_zero) w
    rw [mfderiv_eq_fderiv] at d
    exact d
  rw [chartDensity, surfaceJacobian_eq_normDet, h,
    LinearMap.normDet_comp_of_finrank_eq _ _ (by simp [planeAt_finrank]),
    LinearMap.normDet_subtype, one_mul]

theorem chartDifferential_comp (hM : ContMDiff (𝓡 2) (𝓡 2) 1 M)
    (hu : ContMDiff 𝓘(ℝ, ChartPlane) (𝓡 2) 1 u) (y : ChartPlane) :
    chartDifferential (M ∘ u) y = roundDifferential M (u y) ∘ₗ chartDifferential u y := by
  apply LinearMap.ext
  intro w
  have hd := mfderiv_comp_apply y ((hM (u y)).mdifferentiableAt one_ne_zero)
    ((hu y).mdifferentiableAt one_ne_zero) w
  change identifyPlane (M (u y)) _ = roundDifferential M (u y) (identifyPlane (u y) _)
  rw [roundDifferential_apply]
  exact congrArg (identifyPlane (M (u y))) hd

/-- Exact product of the two density factors on a common parameter domain. -/
theorem chartDensity_comp (hM : ContMDiff (𝓡 2) (𝓡 2) 1 M)
    (hu : ContMDiff 𝓘(ℝ, ChartPlane) (𝓡 2) 1 u) (y : ChartPlane) :
    chartDensity (M ∘ u) y = roundJacobian M (u y) * chartDensity u y := by
  rw [chartDensity_eq_normDet (hM.comp hu), chartDensity_eq_normDet hu,
    chartDifferential_comp hM hu]
  exact LinearMap.normDet_comp_of_finrank_eq (chartDifferential u y) (roundDifferential M (u y))
    (by simp [planeAt_finrank])

end Curvature.Angular
