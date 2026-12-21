import Curvature.Heat.PlaneDensity.Sections
import Curvature.Measure.Mollifier.Weak

/-!
# Multiplication of a fixed compact test by a complex scalar

Part 5, Lemma 22.11(5) (`st:heat-a:form-domain`). Split a smooth scalar
into real and imaginary parts before using the bundle connection. The
resulting derivative is a sum of scalar multiples of fixed form tests.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Heat.Plane.BundleData

open Sobolev

variable (B : BundleData) {φ : X → ℂ}

theorem leibniz_complex (hφ : ContDiff ℝ ∞ φ) {s : B.Section} (hs : B.SmoothOn s univ)
    (x v : X) :
    B.along (fun y => φ y • s y) x v =
      φ x • B.along s x v + fderiv ℝ φ x v • s x := by
  let a := fun x => (φ x).re
  let b := fun x => (φ x).im
  have ha : ContDiff ℝ ∞ a := Complex.reCLM.contDiff.comp hφ
  have hb : ContDiff ℝ ∞ b := Complex.imCLM.contDiff.comp hφ
  have h : (fun y => φ y • s y) = B.weight a s + Complex.I • B.weight b s := by
    funext y
    rw [Pi.add_apply, Pi.smul_apply, weight, weight, ← mul_smul,
      mul_comm Complex.I, ← add_smul, Complex.re_add_im]
  have hd := (hφ.differentiable (by simp) x).hasFDerivAt
  have hr : fderiv ℝ a x v = (fderiv ℝ φ x v).re :=
    DFunLike.congr_fun (Complex.reCLM.hasFDerivAt.comp x hd).fderiv v
  have hi : fderiv ℝ b x v = (fderiv ℝ φ x v).im :=
    DFunLike.congr_fun (Complex.imCLM.hasFDerivAt.comp x hd).fderiv v
  have har := B.smooth_weight ha.contDiffOn hs
  have hbi := B.smooth_weight hb.contDiffOn hs
  rw [h, B.along_add isOpen_univ (mem_univ _) har (hbi.smul _) v,
    B.along_smul isOpen_univ (mem_univ _) hbi,
    B.leibniz isOpen_univ (mem_univ _) ha.contDiffOn hs,
    B.leibniz isOpen_univ (mem_univ _) hb.contDiffOn hs, hr, hi, smul_add,
    ← mul_smul, ← mul_smul, mul_comm Complex.I, mul_comm Complex.I, add_add_add_comm,
    ← add_smul, ← add_smul, Complex.re_add_im, Complex.re_add_im]

namespace ScalarTest

def multiple (s : B.tests) (hφ : ContDiff ℝ ∞ φ) : B.tests := ⟨_, B.test_mul hφ s⟩

def formMultiple (z : B.formTests) (hφ : ContDiff ℝ ∞ φ) : B.formTests :=
  ⟨fun x => φ x • z.val x, fun i => B.test_mul hφ ⟨_, z.property i⟩⟩

/-- The coordinate covector with its single row equal to the fixed section. -/
def row (s : B.tests) (i : Fin 2) : B.formTests := by
  refine ⟨fun x j => if i = j then s.val x else 0, ?_⟩
  intro j
  by_cases h : i = j
  · simp only [if_pos h]
    exact s.property
  · simp only [if_neg h]
    exact B.tests.zero_mem

theorem derivative (s : B.tests) (hφ : ContDiff ℝ ∞ φ) :
    B.testDeriv (multiple B s hφ) =
      formMultiple B (B.testDeriv s) hφ +
        ∑ i, formMultiple B (row B s i) (directional_contDiff hφ [axis i]) := by
  apply Subtype.ext
  funext x j
  rw [Submodule.coe_add, Submodule.coe_sum, Pi.add_apply, Pi.add_apply,
    Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single j]
  · change B.along (fun y => φ y • s.val y) x (axis j) =
      φ x • B.along s.val x (axis j) + fderiv ℝ φ x (axis j) •
        (if j = j then s.val x else 0)
    rw [if_pos rfl, B.leibniz_complex hφ s.property.1]
  · intro i _ hij
    change directional [axis i] φ x • (if i = j then s.val x else 0) = 0
    rw [if_neg hij, smul_zero]
  · simp

end ScalarTest
end Curvature.Heat.Plane.BundleData
