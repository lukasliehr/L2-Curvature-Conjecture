import Curvature.Optical.Massive.Graph.Perturbation.Tests
import Curvature.Optical.Massive.Graph.Pivot

/-!
# Continuity of the weak expression on the area pivot

Each smooth coefficient is moved onto the compact scalar test.
The resulting finite list of tests acts continuously on area L² via
the order zero Fourier realization. No global derivative bounds on
the coefficients occur here.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Graph

open Sharp (X)
open Sobolev Sobolev.VectorDistribution

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [r : NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {C₀ h η : ℝ} {D : Block W} {P : Small C₀ h η}


open Perturbation (test test_apply weighted_test)

omit [FiniteDimensional ℂ W] in
theorem test_matrix {b : X → ℝ} (hb : ContDiff ℝ ∞ b) (A : W →L[ℂ] W)
    (u : L1Loc 2 ℂ W) (φ : Test 2 ℂ) :
    (L1Loc.injection (multiply hb.continuous A u)).val φ =
      A ((L1Loc.injection u).val (test hb φ)) := by
  have hr : NormedSpace.restrictScalars ℝ ℂ W = r := NormedSpace.restrictScalars_eq ℝ ℂ
  subst r
  rw [L1Loc.injection_apply,L1Loc.injection_apply]
  have hi := u.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    (test hb φ).continuous (test hb φ).hasCompactSupport
  rw [← A.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [multiply_ae hb.continuous A u] with x hx
  rw [hx,map_smul,test_apply,mul_comm,mul_smul,Complex.coe_smul]

omit [FiniteDimensional ℂ W] in
theorem test_continuous (P : Small C₀ h η) (φ : Test 2 ℂ) :
    Continuous (fun z : Area P.toPlane W => (L1Loc.injection (localClass P.leaf z)).val φ) := by
  simp_rw [← zero_injection]
  exact (continuous_eval φ).comp ((complexInjection 0).continuous.comp (zero P).continuous)

omit [FiniteDimensional ℂ W] in
theorem weak_continuous (D : Block W) (P : Small C₀ h η) (i : Fin 2) (φ : Test 2 ℂ) :
    Continuous (fun z : Area P.toPlane W => (D.weakGrad P.toPlane i (localClass P.leaf z)).val φ) := by
  have hr : NormedSpace.restrictScalars ℝ ℂ W = r := NormedSpace.restrictScalars_eq ℝ ℂ
  subst r
  have hw (j : Fin 2) : Continuous (fun z : Area P.toPlane W =>
      (weightedAxis j (frame_entry P.toPlane i j) (localClass P.leaf z)).val φ) := by
    simp_rw [weighted_test]
    exact (test_continuous P (testD [axis j] (test (frame_entry P.toPlane i j) φ))).neg
  have hs : Continuous (fun z : Area P.toPlane W => (L1Loc.injection
      (multiply (spin_smooth P.toPlane i).continuous D.S (localClass P.leaf z))).val φ) := by
    simp_rw [test_matrix (spin_smooth P.toPlane i)]
    exact D.S.continuous.comp (test_continuous P _)
  simp only [Block.weakGrad,Fin.sum_univ_two,LinearMap.add_apply,LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe,Submodule.coe_add,Pi.add_apply]
  exact ((hw 0).add (hw 1)).add hs

theorem expr_continuous (D : Block W) (P : Small C₀ h η) :
    Continuous (fun z : Area P.toPlane W => D.weakExpr P.toPlane (localClass P.leaf z)) := by
  apply VectorDistribution.continuous_iff.mpr
  intro φ
  simp only [Block.weakExpr_eq,Fin.sum_univ_two,Submodule.coe_add,Pi.add_apply,post_apply]
  exact ((D.row 0).continuous.comp (weak_continuous D P 0 φ)).add
    ((D.row 1).continuous.comp (weak_continuous D P 1 φ))

end Curvature.Optical.Massive.Graph
