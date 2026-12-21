import Curvature.Heat.Setting.Cotangent.Graph
import Curvature.Heat.Setting.Conjugation.Sections

/-!
# Real structure on the covector energy space

The Christoffel symbols and the coframe coefficients are real,
so the induced derivative on the original smooth bundle commutes
with conjugation, then so does the entire closed graph.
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


def tensorConj : Conjugation (B.H₂ P) := (B.covectorConj P).rows (Fin 2)

theorem induced_reflect (z : B.formTests) (x : X) (i j : Fin 2) :
    (Fibre.reflection (B.V x)).J (B.induced P z.val x i j) =
      B.induced P (B.reflectFormTest z).val x i j := by
  rw [induced,induced,map_sub,map_sum]
  refine congrArg₂ (· - ·) (B.cov_reflect (z.property j).1 x i).symm ?_
  exact Finset.sum_congr rfl fun _ _ => Fibre.reflection_real _ _ _

theorem readDerivative_reflect (a : Fin 2) (z : B.formTests) :
    B.reflectFormTest (B.readDerivative P a z) =
      B.readDerivative P a (B.reflectFormTest z) := by
  apply Subtype.ext
  funext x i
  change (Fibre.reflection (B.V x)).J ((B.readDerivative P a z).val x i) = _
  rw [B.readDerivative_apply,B.readDerivative_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    (Fibre.reflection_real _ _ _).trans (congrArg ((P.read x a j : ℂ) • ·)
      (B.induced_reflect P z x i j))

def covectorReflection : (B.formGraph P).Reflection where
  value := B.covectorConj P
  derivative := B.tensorConj P
  test := B.reflectFormTest
  val_eq := B.covectorConj_class P
  grad_eq z := by
    apply PiLp.ext
    intro a
    exact (B.covectorConj_class P (B.readDerivative P a z)).trans
      (congrArg (B.formTestClass P) (B.readDerivative_reflect P a z))

def realForm₁ : (B.formClosed P).Conjugation :=
  (B.covectorReflection P).closed (B.formTest_dense P 2 (by simp)) (B.formGraph_injective P)

abbrev realV₁ := ↥(B.realForm₁ P).form.fixed

theorem reflectFormTest_fixed (z : B.formTests) :
    B.reflectFormTest z = z ↔ ∀ x i, Fibre.imag (z.val x i) = 0 := by
  constructor
  · intro h x i
    exact (Fibre.reflection_fixed _ _).mp (congrArg (fun w : B.formTests => w.val x i) h)
  · intro h
    exact Subtype.ext (funext fun x => funext fun i => (Fibre.reflection_fixed _ _).mpr (h x i))

theorem real_forms_dense (u : B.realV₁ P) :
    ∃ r : ℕ → B.formTests, (∀ n x i, Fibre.imag ((r n).val x i) = 0) ∧
      Tendsto ((B.formGraph P).lift ∘ r) atTop (𝓝 u.val) := by
  obtain ⟨r,hr,ht⟩ := (B.covectorReflection P).real_dense (B.formTest_injective P) u
  exact ⟨r,fun n => (B.reflectFormTest_fixed _).mp (hr n),ht⟩

end Plane.BundleData
end Curvature.Heat
