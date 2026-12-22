import Curvature.Optical.Hodge.Operators.Core
import Curvature.Sobolev.VectorDistribution.Integral
import Curvature.Sobolev.Gradient

/-!
# Distributional derivatives of frame components

For `st:hodge:operators`, the gradient of the inverse is defined even
before it is known to be represented by an area L² field. Use the same
vector distributions as in the Fourier realization. No estimates on
derivatives of the metric are needed for testing on compact sets.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace Distributions
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sobolev Sobolev.VectorDistribution

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W]

private theorem test_axis_le (a : Fin 2) (φ : Test 2 ℂ) :
    testSup (testD [axis a] φ) ≤ testSize 1 φ := by
  have ha : Pi.single a 1 ∈ indices 2 1 := by simp
  rw [← List.perm_singleton.mp (single_coordinate_perm a).symm]
  exact Finset.single_le_sum (f := fun α => testSup (testD (coordinateDirections α) φ))
    (fun _ _ => testSup_nonneg _) ha

def weakAxis (a : Fin 2) (u : L1Loc 2 ℂ W) : Space 2 ℂ W := by
  refine ⟨fun φ => -(L1Loc.injection u).val (testD [axis a] φ),
    fun φ ψ => ?_,fun c φ => ?_,fun K hk => ?_⟩
  · have h : IsDistribution (L1Loc.injection u).val := (L1Loc.injection u).property
    simp only [testD,TestFunction.lineDerivOp_eq_lineDerivCLM ℂ,map_add,h.add,neg_add]
  · have h : IsDistribution (L1Loc.injection u).val := (L1Loc.injection u).property
    simp only [testD,TestFunction.lineDerivOp_eq_lineDerivCLM ℂ,map_smul,h.smul,smul_neg]
  · refine ⟨‖L1Loc.restrictions u ⟨K,hk⟩‖,norm_nonneg _,1,fun φ hs => ?_⟩
    rw [norm_neg]
    exact (u.integral_bound ⟨K,hk⟩ _ ((testD_support _ φ).trans hs)).trans
      (mul_le_mul_of_nonneg_left (test_axis_le a φ) (norm_nonneg _))

theorem weakAxis_apply (a : Fin 2) {u : X → W} (hu : LocallyIntegrable u) (φ : Test 2 ℂ) :
    (weakAxis a (L1Loc.ofFunction ℂ hu)).val φ = -(∫ x, fderiv ℝ φ x (axis a) • u x) := by
  change -(L1Loc.injection (L1Loc.ofFunction ℂ hu)).val (testD [axis a] φ) = _
  rw [L1Loc.injection_ofFunction]
  simp only [testD_cons,testD_nil]

theorem weakAxis_smooth (a : Fin 2) {u : X → W} (hu : ContDiff ℝ ∞ u) (φ : Test 2 ℂ) :
    (weakAxis a (L1Loc.ofFunction ℂ hu.continuous.locallyIntegrable)).val φ =
      ∫ x, φ x • fderiv ℝ u x (axis a) := by
  rw [weakAxis_apply]
  have hi := hu.continuous.locallyIntegrable (μ := volume)
  have hd : LocallyIntegrable (fun x => fderiv ℝ u x (axis a)) :=
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).locallyIntegrable
  let ht := testD [axis a] φ
  have hm := hi.integrable_smul_left_of_hasCompactSupport ht.continuous ht.hasCompactSupport
  simp only [ht,testD_cons,testD_nil] at hm
  exact (integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hm
    (hd.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport)
    (hi.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport)
    (fun x _ => φ.contDiff.differentiable (by simp) x)
    (fun x _ => hu.differentiable (by simp) x)).symm

def weakAxisL (a : Fin 2) : L1Loc 2 ℂ W →ₗ[ℂ] Space 2 ℂ W where
  toFun := weakAxis a
  map_add' u v := by
    refine Subtype.ext (funext fun φ => ?_)
    change -(L1Loc.injection (u+v)).val (testD [axis a] φ) =
      -(L1Loc.injection u).val (testD [axis a] φ) + -(L1Loc.injection v).val (testD [axis a] φ)
    rw [map_add,Submodule.coe_add,Pi.add_apply,neg_add]
  map_smul' c u := by
    refine Subtype.ext (funext fun φ => ?_)
    change -(L1Loc.injection (c • u)).val (testD [axis a] φ) =
      c • -(L1Loc.injection u).val (testD [axis a] φ)
    rw [map_smul,Submodule.coe_smul,Pi.smul_apply,smul_neg]

omit [IsScalarTower ℝ ℂ W] in
private theorem local_mul {b : X → ℝ} (hb : Continuous b) (A : W →L[ℂ] W)
    (u : L1Loc 2 ℂ W) : LocallyIntegrable (fun x => b x • A (u.repr x)) :=
  locallyIntegrableOn_univ.mp <| LocallyIntegrableOn.continuousOn_smul
    isClosed_univ.isLocallyClosed (A.locallyIntegrableOn_comp
      (u.locallyIntegrable.locallyIntegrableOn _)) hb.continuousOn

def multiply {b : X → ℝ} (hb : Continuous b) (A : W →L[ℂ] W) :
    L1Loc 2 ℂ W →ₗ[ℂ] L1Loc 2 ℂ W where
  toFun u := L1Loc.ofFunction ℂ (local_mul hb A u)
  map_add' u v := by
    apply L1Loc.ext
    refine (L1Loc.repr_ofFunction ℂ (local_mul hb A (u+v))).trans
      (EventuallyEq.trans ?_ (L1Loc.repr_add _ _).symm)
    filter_upwards [L1Loc.repr_add u v,L1Loc.repr_ofFunction ℂ (local_mul hb A u),
      L1Loc.repr_ofFunction ℂ (local_mul hb A v)] with x he hu hv
    simp only [Pi.add_apply,he,hu,hv,map_add,smul_add]
  map_smul' c u := by
    apply L1Loc.ext
    refine (L1Loc.repr_ofFunction ℂ (local_mul hb A (c • u))).trans
      (EventuallyEq.trans ?_ (L1Loc.repr_smul c _).symm)
    filter_upwards [L1Loc.repr_smul c u,L1Loc.repr_ofFunction ℂ (local_mul hb A u)] with x he hu
    simp only [Pi.smul_apply,he,hu,map_smul,smul_comm _ c]

theorem multiply_ae {b : X → ℝ} (hb : Continuous b) (A : W →L[ℂ] W) (u : L1Loc 2 ℂ W) :
    (multiply hb A u).repr =ᵐ[volume] fun x => b x • A (u.repr x) :=
  L1Loc.repr_ofFunction ℂ (local_mul hb A u)

theorem multiply_ofFunction {b : X → ℝ} (hb : Continuous b) (A : W →L[ℂ] W)
    {u : X → W} (hu : Continuous u) :
    multiply hb A (L1Loc.ofFunction ℂ hu.locallyIntegrable) =
      L1Loc.ofFunction ℂ (hb.smul (A.continuous.comp hu)).locallyIntegrable := by
  apply L1Loc.ext
  refine (multiply_ae hb A _).trans (EventuallyEq.trans ?_ (L1Loc.repr_ofFunction ℂ _).symm)
  filter_upwards [L1Loc.repr_ofFunction ℂ hu.locallyIntegrable] with x hx
  rw [hx]
  rfl

end Curvature.Optical.Massive
