import Curvature.Optical.Massive.Graph.Inputs
import Curvature.Optical.Planar.Multiplier.Lists

/-!
# Multiplication of the chart derivatives by smooth scalar functions

The product-rule definition of `weightedAxis` coincides with feeding a
multiplied test into the distributional derivative. This makes the
negative-order multiplier theorem available without a regularity
hypothesis on the derivative's physical representative.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Graph.Perturbation

open Sharp (X)
open Sobolev Sobolev.VectorDistribution
open Initial.ForcedStrip.Norms (testProduct)
open Planar.Multiplier (coeff smooth)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {m : X → ℝ} (hm : ContDiff ℝ ∞ m)

def test (hm : ContDiff ℝ ∞ m) (φ : Test 2 ℂ) : Test 2 ℂ := testProduct (coeff m) (smooth hm) φ

theorem test_apply (φ : Test 2 ℂ) (x : X) : test hm φ x = (m x : ℂ) * φ x := rfl

theorem test_derivative (j : Fin 2) (φ : Test 2 ℂ) :
    testD [axis j] (test hm φ) = test hm (testD [axis j] φ) +
      test ((hm.fderiv_right (by simp)).clm_apply (contDiff_const (c := axis j))) φ := by
  ext x
  simp only [testD_cons, testD_nil, FunLike.coe_add, Pi.add_apply, test_apply]
  change fderiv ℝ (fun y => (coeff m y) * φ y) x (axis j) = _
  have he : fderiv ℝ (coeff m) x (axis j) = (fderiv ℝ m x (axis j) : ℂ) := by
    change fderiv ℝ (Complex.ofRealCLM ∘ m) x (axis j) = _
    rw [fderiv_comp _ Complex.ofRealCLM.differentiableAt (hm.differentiable (by simp) x),
      Complex.ofRealCLM.fderiv]
    rfl
  rw [fderiv_fun_mul ((smooth hm).differentiable (by simp) x)
    (φ.contDiff.differentiable (by simp) x), add_apply, smul_apply, smul_apply, he]
  simp only [coeff, smul_eq_mul, mul_comm]

theorem test_multiply (u : L1Loc 2 ℂ W) (φ : Test 2 ℂ) :
    (L1Loc.injection (multiply hm.continuous (.id ℂ W) u)).val φ =
      (L1Loc.injection u).val (test hm φ) := by
  rw [L1Loc.injection_apply, L1Loc.injection_apply]
  apply integral_congr_ae
  filter_upwards [multiply_ae hm.continuous (.id ℂ W) u] with x hx
  rw [hx, ContinuousLinearMap.id_apply, test_apply, mul_comm, mul_smul, Complex.coe_smul]

theorem weighted_test (j : Fin 2) (u : L1Loc 2 ℂ W) (φ : Test 2 ℂ) :
    (weightedAxis j hm u).val φ = (weakAxisL j u).val (test hm φ) := by
  have hd : IsDistribution (L1Loc.injection u).val := (L1Loc.injection u).property
  have hm' : ContDiff ℝ ∞ (fun x => fderiv ℝ m x (axis j)) :=
    (hm.fderiv_right (by simp)).clm_apply (contDiff_const (c := axis j))
  change -(L1Loc.injection (multiply hm.continuous (.id ℂ W) u)).val (testD [axis j] φ) -
    (L1Loc.injection (multiply hm'.continuous (.id ℂ W) u)).val φ =
      -(L1Loc.injection u).val (testD [axis j] (test hm φ))
  rw [test_multiply hm, test_multiply hm', test_derivative hm, hd.add]
  abel

theorem weighted_sub (j : Fin 2) (u : L1Loc 2 ℂ W) (b : ℝ) :
    weightedAxis j (hm.sub (contDiff_const (c := b))) u =
      weightedAxis j hm u - (b : ℂ) • weakAxisL j u := by
  refine Subtype.ext (funext fun φ => ?_)
  have he : test (hm.sub (contDiff_const (c := b))) φ = test hm φ + (-(b : ℂ)) • φ := by
    ext x
    simp [test_apply, add_mul, sub_eq_add_neg]
  have hd : IsDistribution (weakAxisL j u).val := (weakAxisL j u).property
  simp only [weighted_test, Submodule.coe_sub, Pi.sub_apply, Submodule.coe_smul, Pi.smul_apply]
  rw [he, hd.add, hd.smul, neg_smul, sub_eq_add_neg]

end Curvature.Optical.Massive.Graph.Perturbation
