import Curvature.Heat.Plane.TestClasses

/-!
# Recovering a coordinate component using a compact covector test

The metric column paired with the inverse matrix in the
one-form inner product extracts the desired slot. This uses
the actual integrated inner product of `st:heat-b:setting` (5).
-/

open Filter MeasureTheory Set Bundle Manifold
open scoped ENNReal Bundle ContDiff Topology Manifold ComplexConjugate
noncomputable section

namespace Curvature.Heat.Plane.BundleData

open Sobolev (axis)

variable (B : BundleData) {c : ℝ} (P : Comparable c)
    {z w : B.Form} {s : B.Section} {U : Set X}

def probe (i : Fin 2) (w : B.tests) : B.formTests :=
  ⟨fun x j => (P.matrix x j i : ℂ) • w.val x,
    fun j => B.test_weight (P.matrix_smooth j i) w.property⟩

theorem probe_value (i : Fin 2) (w : B.tests) (x : X) (j : Fin 2) :
    (B.probe P i w).val x j = (P.matrix x j i : ℂ) • w.val x := rfl

theorem probe_pair (i : Fin 2) (w : B.tests) (x : X) (z : Fin 2 → B.Fibre x) :
    P.formPair x z ((B.probe P i w).val x) = inner ℂ (w.val x) (z i) := by
  have he := Matrix.nonsing_inv_mul (P.matrix x) (isUnit_iff_ne_zero.mpr (P.det_pos x).ne')
  calc
    _ = ∑ j, (((P.matrix x)⁻¹ * P.matrix x) j i : ℂ) * inner ℂ (w.val x) (z j) := by
      simp only [Comparable.formPair,B.probe_value,inner_smul_left,Complex.conj_ofReal,
        Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,mul_assoc]
    _ = _ := by fin_cases i <;> simp [he,Matrix.one_apply]

theorem test_probe (i : Fin 2) (w : B.tests) (z : B.formTests) :
    inner ℂ (B.formTestClass P (B.probe P i w)) (B.formTestClass P z) =
      inner ℂ (B.testClass P w) (B.testClass P ⟨_,z.property i⟩) := by
  rw [(B.form_test_pair P z _).2,(B.test_pair P _ w).2]
  exact integral_congr_ae (Eventually.of_forall fun x => B.probe_pair P i w x (z.val x))

theorem exists_probe (i : Fin 2) (w : B.tests) :
    ∃ t : B.G P, ∀ z : B.formTests,
      inner ℂ t (B.formTestClass P z) =
        inner ℂ (B.testClass P w) (B.testClass P ⟨_,z.property i⟩) :=
  ⟨B.formTestClass P (B.probe P i w),B.test_probe P i w⟩

end Curvature.Heat.Plane.BundleData
