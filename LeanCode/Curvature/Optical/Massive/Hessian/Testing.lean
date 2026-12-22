import Curvature.Optical.Massive.Hessian.Operators
import Curvature.Optical.Massive.Hessian.Frame

/-!
# Ordinary products and area testing

The two measures on the plane give the same distributional equalities.
On functions the multiplication map for distributions is ordinary
multiplication, including maps between different block spaces.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Optical.Massive.Hessian

open Sharp (X)
open Sobolev Sobolev.VectorDistribution
open Graph.Perturbation (test test_apply)

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem area_test (P : Plane) (u v : Dist W) :
    u = v ↔ ∀ φ : Test 2 ℂ, u.val (test P.density_smooth φ) = v.val (test P.density_smooth φ) := by
  refine ⟨by rintro rfl; exact fun _ => rfl, fun h => ?_⟩
  have he : Function.Bijective (test P.density_smooth) :=
    Initial.ForcedStrip.Norms.testProduct_bijective _
      (Planar.Multiplier.smooth P.density_smooth)
      (fun x => Complex.ofReal_ne_zero.mpr (P.density_pos x).ne')
  exact Subtype.ext (funext fun φ => by obtain ⟨ψ,rfl⟩ := he.surjective φ; exact h ψ)

variable [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [CompleteSpace W]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [CompleteSpace V]

theorem scalar_matrix_apply {m : X → ℝ} (hm : ContDiff ℝ ∞ m) (A : W →L[ℂ] V)
    {F : X → W} (hF : LocallyIntegrable F) (φ : Test 2 ℂ) :
    (scalar hm (matrix A (L1Loc.injection (L1Loc.ofFunction ℂ hF)))).val φ =
      ∫ x, φ x • (m x • A (F x)) := by
  rw [scalar_apply, matrix_apply, L1Loc.injection_ofFunction]
  have hi := hF.integrable_smul_left_of_hasCompactSupport
    (test hm φ).continuous (test hm φ).hasCompactSupport
  rw [← A.integral_comp_comm hi]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [map_smul, test_apply, mul_comm, mul_smul, ← IsScalarTower.algebraMap_smul ℂ (m x)]
  rfl

theorem scalar_matrix_ordinary {m : X → ℝ} (hm : ContDiff ℝ ∞ m) (A : W →L[ℂ] V)
    {F : X → W} (hF : LocallyIntegrable F) :
    ∃ h : LocallyIntegrable (fun x => m x • A (F x)),
      scalar hm (matrix A (L1Loc.injection (L1Loc.ofFunction ℂ hF))) =
        L1Loc.injection (L1Loc.ofFunction ℂ h) := by
  have hc : LocallyIntegrable (fun x => m x • A (F x)) :=
    locallyIntegrableOn_univ.mp <| LocallyIntegrableOn.continuousOn_smul
      isClosed_univ.isLocallyClosed (A.locallyIntegrableOn_comp (hF.locallyIntegrableOn _))
      hm.continuous.continuousOn
  refine ⟨hc, Subtype.ext (funext fun φ => ?_)⟩
  rw [scalar_matrix_apply, L1Loc.injection_ofFunction]

end Curvature.Optical.Massive.Hessian
