import Curvature.Heat.Setting.Induced.Basic
import Curvature.Heat.FormDomain

/-!
# The test graph on bundle-valued covectors

Use an orthonormal coframe on the old slot, retaining the new
derivative as the first coordinate in each bundle-valued one-form.
Thus the two-slot Hilbert target is a Hilbert sum of exactly two
copies of the original covector space.
-/

open Filter MeasureTheory Set Bundle
open scoped ENNReal InnerProductSpace ComplexConjugate Topology Manifold Bundle ContDiff
noncomputable section

namespace Curvature.Heat
attribute [local instance] InnerProductSpace.complexToReal

namespace Plane.BundleData
open Sobolev Complexified

set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
variable (B : BundleData) {c : ℝ} (P : Comparable c)


abbrev H₂ := Rows (B.G P)

def component (z : B.formTests) (i : Fin 2) : B.tests := ⟨_,z.property i⟩

theorem formTest_injective : Function.Injective (B.formTestClass P) := by
  intro z w he
  have hh := ((B.formCoords P).classOf_eq_iff (B.form_test_mem P 2 z) (B.form_test_mem P 2 w)).mp he
  apply Subtype.ext
  funext x i
  have ht : B.testClass P (B.component z i) = B.testClass P (B.component w i) :=
    (B.coords.classOf_eq_iff (B.test_mem P 2 _) (B.test_mem P 2 _)).mpr
      (hh.mono fun _ h => congrFun h i)
  exact congrArg (fun s : B.tests => s.val x) (B.test_injective P 2 ht)

def inducedColumn (j : Fin 2) : B.formTests →ₗ[ℂ] B.formTests where
  toFun z := ⟨fun x i => B.induced P z.val x i j,fun i => B.induced_test P z.property i j⟩
  map_add' z w := Subtype.ext (funext fun x => funext fun i =>
    B.induced_add P (z := z.val) (w := w.val) (fun k => (z.property k).1)
      (fun k => (w.property k).1) x i j)
  map_smul' a z := Subtype.ext (funext fun x => funext fun i =>
    B.induced_smul P (z := z.val) (fun k => (z.property k).1) a x i j)

def multiplyForm {f : X → ℝ} (hf : ContDiff ℝ ∞ f) : B.formTests →ₗ[ℂ] B.formTests where
  toFun z := ⟨fun x i => (f x : ℂ) • z.val x i,fun i => B.test_weight hf (z.property i)⟩
  map_add' z w := Subtype.ext (funext fun x => funext fun i =>
    smul_add (f x : ℂ) (z.val x i) (w.val x i))
  map_smul' a z := Subtype.ext (funext fun x => funext fun i =>
    smul_comm (f x : ℂ) a (z.val x i))

def readDerivative (a : Fin 2) : B.formTests →ₗ[ℂ] B.formTests :=
  ∑ j, (B.multiplyForm (P.read_smooth a j)).comp (B.inducedColumn P j)

theorem readDerivative_apply (a : Fin 2) (z : B.formTests) (x : X) (i : Fin 2) :
    (B.readDerivative P a z).val x i =
      ∑ j, (P.read x a j : ℂ) • B.induced P z.val x i j := by
  simp only [readDerivative,Fin.sum_univ_two,LinearMap.add_apply,LinearMap.comp_apply]
  rfl

def formGraph : TestGraph B.formTests (B.G P) (B.H₂ P) where
  val := B.formTestClass P
  grad := {
    toFun z := WithLp.toLp 2 fun a => B.formTestClass P (B.readDerivative P a z)
    map_add' z w := PiLp.ext fun a => by simp only [map_add,PiLp.add_apply]
    map_smul' a z := PiLp.ext fun i => by
      simp only [map_smul,RingHom.id_apply,PiLp.smul_apply] }

theorem formGraph_grad (z : B.formTests) (a : Fin 2) :
    (B.formGraph P).grad z a = B.formTestClass P (B.readDerivative P a z) := rfl

theorem formGraph_grad_ae (z : B.formTests) (a : Fin 2) :
    ⇑((B.formGraph P).grad z a) =ᵐ[P.μ]
      (B.formCoords P).encode (B.readDerivative P a z).val :=
  B.formTestClassLp_ae P 2 _

end Plane.BundleData
end Curvature.Heat
