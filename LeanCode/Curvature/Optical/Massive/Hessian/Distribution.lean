import Curvature.Optical.Massive.Hessian.TestBounds

/-!
# Chart distribution calculus

These maps act on the whole space of vector distributions. They
are continuous for the testing topology. Smooth scalar coefficients
need only have bounds on each compact.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Optical.Massive.Hessian

open Sharp (X)
open Sobolev Sobolev.VectorDistribution
open Graph.Perturbation (test test_apply test_derivative)

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

abbrev Dist (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] := Space 2 ℂ W

def matrix (A : W →L[ℂ] V) : Dist W →L[ℂ] Dist V where
  toFun u := by
    have hu : IsDistribution u.val := u.property
    refine ⟨fun φ => A (u.val φ), fun φ ψ => ?_, fun c φ => ?_, fun K hK => ?_⟩
    · rw [hu.add,map_add]
    · rw [hu.smul,map_smul]
    obtain ⟨B,hB,k,hk⟩ := hu.bound K hK
    refine ⟨‖A‖*B,by positivity,k,fun φ hs => ?_⟩
    rw [mul_assoc]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hk φ hs) (norm_nonneg A))
  map_add' u v := Subtype.ext (funext fun φ => map_add A (u.val φ) (v.val φ))
  map_smul' c u := Subtype.ext (funext fun φ => map_smul A c (u.val φ))
  cont := VectorDistribution.continuous_iff.mpr fun φ =>
    A.continuous.comp (continuous_eval φ)

theorem matrix_apply (A : W →L[ℂ] V) (u : Dist W) (φ : Test 2 ℂ) :
    (matrix A u).val φ = A (u.val φ) := rfl

variable {m : X → ℝ}

def scalar (hm : ContDiff ℝ ∞ m) : Dist W →L[ℂ] Dist W where
  toFun u := by
    have hu : IsDistribution u.val := u.property
    refine ⟨fun φ => u.val (test hm φ), fun φ ψ => ?_, fun c φ => ?_, fun K hK => ?_⟩
    · rw [← hu.add]
      apply congrArg u.val
      ext x
      simp [test_apply,mul_add]
    · rw [← hu.smul]
      apply congrArg u.val
      ext x
      simp [test_apply,mul_left_comm]
    obtain ⟨B,hB,k,hk⟩ := hu.bound K hK
    obtain ⟨A,hA,hp⟩ := test_product_bound hm K hK k
    refine ⟨B*A,by positivity,k,fun φ hs => ?_⟩
    rw [mul_assoc]
    exact (hk _ ((test_support hm _).trans hs)).trans
      (mul_le_mul_of_nonneg_left (hp φ hs) hB)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := VectorDistribution.continuous_iff.mpr fun φ => continuous_eval (test hm φ)

theorem scalar_apply (hm : ContDiff ℝ ∞ m) (u : Dist W) (φ : Test 2 ℂ) :
    (scalar hm u).val φ = u.val (test hm φ) := rfl

def derivative (i : Fin 2) : Dist W →L[ℂ] Dist W where
  toFun u := by
    have hu : IsDistribution u.val := u.property
    refine ⟨fun φ => -u.val (testD [axis i] φ), fun φ ψ => ?_, fun c φ => ?_, fun K hK => ?_⟩
    · simp only [testD, TestFunction.lineDerivOp_eq_lineDerivCLM ℂ, map_add, hu.add, neg_add]
    · simp only [testD, TestFunction.lineDerivOp_eq_lineDerivCLM ℂ, map_smul, hu.smul, smul_neg]
    obtain ⟨B,hB,k,hk⟩ := hu.bound K hK
    refine ⟨B * count k, mul_nonneg hB (count_nonneg _),k+1,fun φ hs => ?_⟩
    rw [norm_neg,mul_assoc]
    exact (hk _ ((testD_support _ _).trans hs)).trans
      (mul_le_mul_of_nonneg_left (test_axis_bound i k φ) hB)
  map_add' u v := Subtype.ext (funext fun φ => neg_add (u.val (testD [axis i] φ)) _)
  map_smul' c u := Subtype.ext (funext fun φ => (smul_neg c (u.val (testD [axis i] φ))).symm)
  cont := VectorDistribution.continuous_iff.mpr fun φ => (continuous_eval (E := W) (testD [axis i] φ)).neg

theorem derivative_apply (i : Fin 2) (u : Dist W) (φ : Test 2 ℂ) :
    (derivative i u).val φ = -u.val (testD [axis i] φ) := rfl

theorem leibniz (hm : ContDiff ℝ ∞ m) (i : Fin 2) (u : Dist W) :
    derivative i (scalar hm u) = scalar hm (derivative i u) +
      scalar ((hm.fderiv_right (by simp)).clm_apply (contDiff_const (c := axis i))) u := by
  refine Subtype.ext (funext fun φ => ?_)
  have hu : IsDistribution u.val := u.property
  simp only [derivative_apply, scalar_apply, Submodule.coe_add, Pi.add_apply,
    test_derivative hm, hu.add]
  abel

theorem commute (i j : Fin 2) (u : Dist W) :
    derivative i (derivative j u) = derivative j (derivative i u) := by
  refine Subtype.ext (funext fun φ => ?_)
  simp only [derivative_apply, neg_neg, ← testD_append]
  apply congrArg u.val
  ext x
  have hc : ContDiffOn ℝ 2 φ univ :=
    (φ.contDiff.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn
  rw [← directional_testD, ← directional_testD]
  exact directional_perm isOpen_univ hc (by simp) (List.Perm.swap _ _ []) (mem_univ x)

end Curvature.Optical.Massive.Hessian
