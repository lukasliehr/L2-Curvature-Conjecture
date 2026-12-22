import Curvature.Optical.Massive.Commutator.Geometry
import Curvature.Sharp.Setting.Slices.Basic
import Curvature.Sobolev.OpenTests
import Curvature.Sobolev.Directional

/-!
# Compact testing on the open slab

Use real scalar tests, which work for both real and complex columns.
No regularity beyond local integrability is required to form the
input action. The algebra of differentiated and multiplied actions
is valid on every linear functional on these compact tests.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Optical.Massive.Commutator.Weak

open Sharp (X openSlab)
open Sobolev (testD testD_cons testD_nil)
open SectionCurl.Commutator (Base strip D D_smooth)

abbrev Test (s : ℝ) := 𝓓(openSlab s,ℝ)
abbrev Action (s : ℝ) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :=
  Test s →ₗ[ℝ] W

variable {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : ℝ} {m : Base → ℝ} {u : Base → W}

def ordinary (hu : LocallyIntegrableOn u (openSlab s) volume) : Action s W where
  toFun φ := ∫ x, φ x • u x
  map_add' φ ψ := by
    simp only [FunLike.coe_add,Pi.add_apply,add_smul]
    exact integral_add (Sobolev.integrable_test_smul hu φ) (Sobolev.integrable_test_smul hu ψ)
  map_smul' c φ := by
    simp only [FunLike.coe_smul,Pi.smul_apply,smul_assoc,integral_smul,RingHom.id_apply]

def post (S : W →L[ℝ] V) (F : Action s W) : Action s V := S.toLinearMap.comp F

def derivative (v : Base) (F : Action s W) : Action s W where
  toFun φ := -F (testD [v] φ)
  map_add' φ ψ := by
    simp only [testD,TestFunction.lineDerivOp_eq_lineDerivCLM ℝ,map_add,neg_add]
  map_smul' c φ := by
    simp only [testD,TestFunction.lineDerivOp_eq_lineDerivCLM ℝ,map_smul,smul_neg,RingHom.id_apply]

theorem derivative_apply (v : Base) (F : Action s W) (φ : Test s) :
    derivative v F φ = -F (testD [v] φ) := rfl

theorem derivative_add (v : Base) (F G : Action s W) :
    derivative v (F+G) = derivative v F + derivative v G := by
  ext φ
  simp only [derivative_apply, LinearMap.add_apply, neg_add]

theorem derivative_post (v : Base) (S : W →L[ℝ] V) (F : Action s W) :
    derivative v (post S F) = post S (derivative v F) := by
  ext φ
  exact (map_neg S (F (testD [v] φ))).symm

theorem mixed (v w : Base) (F : Action s W) :
    derivative v (derivative w F) = derivative w (derivative v F) := by
  apply LinearMap.ext
  intro φ
  simp only [derivative_apply, neg_neg, ← Sobolev.testD_append]
  apply congrArg F
  ext x
  have hc : ContDiffOn ℝ 2 φ univ :=
    (φ.contDiff.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn
  rw [← Sobolev.directional_testD, ← Sobolev.directional_testD]
  exact Sobolev.directional_perm isOpen_univ hc (by simp) (List.Perm.swap _ _ []) (mem_univ x)

local notation "U" => ClosedData.cylinder 0 s X

theorem subset : (openSlab s : Set Base) ⊆ U :=
  prod_mono Ioo_subset_Icc_self Subset.rfl

theorem test_ext {φ ψ : Test s} (h : EqOn φ ψ (openSlab s)) : φ = ψ := by
  ext x
  by_cases hx : x ∈ openSlab s
  · exact h hx
  exact (image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h))).trans
    (image_eq_zero_of_notMem_tsupport (fun h => hx (ψ.tsupport_subset h))).symm

theorem exists_mul (hm : ContDiffOn ℝ ∞ m U) (φ : Test s) :
    ∃! ψ : Test s, EqOn ψ (fun x => m x * φ x) (openSlab s) :=
  Sobolev.test_zero_extension ((hm.mono subset).mul φ.contDiff.contDiffOn)
    φ.hasCompactSupport φ.tsupport_subset fun x _ hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

def mulTest (hm : ContDiffOn ℝ ∞ m U) : Test s →ₗ[ℝ] Test s where
  toFun φ := (exists_mul hm φ).choose
  map_add' φ ψ := by
    refine test_ext fun x hx => ?_
    simp only [FunLike.coe_add, Pi.add_apply]
    rw [(exists_mul hm (φ+ψ)).choose_spec.1 hx, (exists_mul hm φ).choose_spec.1 hx,
      (exists_mul hm ψ).choose_spec.1 hx]
    simp [mul_add]
  map_smul' c φ := by
    refine test_ext fun x hx => ?_
    simp only [RingHom.id_apply,FunLike.coe_smul,Pi.smul_apply]
    rw [(exists_mul hm (c • φ)).choose_spec.1 hx, (exists_mul hm φ).choose_spec.1 hx]
    simp [mul_left_comm]

theorem mulTest_apply (hm : ContDiffOn ℝ ∞ m U) (φ : Test s) {x : Base} (hx : x ∈ openSlab s) :
    mulTest hm φ x = m x * φ x := (exists_mul hm φ).choose_spec.1 hx

def scalar (hm : ContDiffOn ℝ ∞ m U) (F : Action s W) : Action s W := F.comp (mulTest hm)

theorem scalar_apply (hm : ContDiffOn ℝ ∞ m U) (F : Action s W) (φ : Test s) :
    scalar hm F φ = F (mulTest hm φ) := rfl

theorem leibniz (hs : 0 < s) (hm : ContDiffOn ℝ ∞ m U) (v : Base) (F : Action s W) :
    derivative v (scalar hm F) =
      scalar hm (derivative v F) +
        scalar (D_smooth (J := Time.Domain.closedInterval hs) v hm) F := by
  let J := Time.Domain.closedInterval hs
  have he (φ : Test s) : testD [v] (mulTest hm φ) =
      mulTest hm (testD [v] φ) + mulTest (D_smooth (J := J) v hm) φ := by
    refine test_ext fun x hx => ?_
    have hn := (openSlab s).isOpen.mem_nhds hx
    have h : ⇑(mulTest hm φ) =ᶠ[𝓝 x] fun y => m y * φ y :=
      eventuallyEq_of_mem hn fun _ hy => mulTest_apply hm φ hy
    have hJ : strip J ∈ 𝓝 x := mem_of_superset hn subset
    have hd := (hm.contDiffAt (mem_of_superset hn subset)).differentiableAt (by simp)
    simp only [FunLike.coe_add,Pi.add_apply]
    rw [testD_cons, testD_nil,h.fderiv_eq, fderiv_fun_mul hd
      (φ.contDiff.differentiable (by simp) x),
      mulTest_apply hm _ hx, mulTest_apply (D_smooth (J := J) v hm) _ hx, testD_cons, testD_nil, D,
      fderivWithin_of_mem_nhds hJ,add_apply,smul_apply,smul_apply]
    simp only [smul_eq_mul, mul_comm]
  apply LinearMap.ext
  intro φ
  simp only [derivative_apply,scalar_apply,LinearMap.add_apply,he,map_add]
  abel

end Curvature.Optical.Massive.Commutator.Weak
