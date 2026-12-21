import Curvature.Heat.Setting.Conjugation.Fibre
import Curvature.Heat.Setting.Conjugation.Graph
import Curvature.Heat.FormDomain

/-!
# Real sections and the real connection form

The closed plane form carries the conjugation induced by the
original real bundle. Its fixed tests are the actual smooth compact
sections with zero imaginary part. The fixed form domain is their
closure in the graph norm.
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


def sectionConj : Conjugation (B.H P) := B.conjugation.l2 P.μ

def covectorConj : Conjugation (B.G P) := B.formConjugation.l2 P.μ

theorem sectionConj_class (s : B.tests) :
    (B.sectionConj P).J (B.testClass P s) = B.testClass P (B.reflectTest s) := by
  apply Lp.ext
  have he := B.conjugation.onLp_ae (B.testClass P s)
  refine he.trans ?_
  filter_upwards [B.testClassLp_ae P 2 s,B.testClassLp_ae P 2 (B.reflectTest s)] with x hx hy
  rw [hx,hy]
  exact B.encode_reflect _ _

theorem covectorConj_class (s : B.formTests) :
    (B.covectorConj P).J (B.formTestClass P s) = B.formTestClass P (B.reflectFormTest s) := by
  apply Lp.ext
  have he := B.formConjugation.onLp_ae (B.formTestClass P s)
  refine he.trans ?_
  filter_upwards [B.formTestClassLp_ae P 2 s,B.formTestClassLp_ae P 2 (B.reflectFormTest s)]
    with x hx hy
  rw [hx,hy]
  exact B.encode_reflectForm P _ _

def reflectionData : (B.testGraph P).Reflection where
  value := B.sectionConj P
  derivative := B.covectorConj P
  test := B.reflectTest
  val_eq := B.sectionConj_class P
  grad_eq s := (B.covectorConj_class P (B.testDeriv s)).trans
    (congrArg (B.formTestClass P) (B.testDeriv_reflect s).symm)

def realForm : (B.closedForm P).Conjugation :=
  (B.reflectionData P).closed (B.test_dense P 2 (by simp)) (B.iota_injective P)

abbrev realH := ↥(B.sectionConj P).fixed
abbrev realG := ↥(B.covectorConj P).fixed
abbrev realV := ↥(B.realForm P).form.fixed

theorem reflectTest_fixed (s : B.tests) :
    B.reflectTest s = s ↔ B.im s.val = 0 := by
  constructor
  · intro h
    funext x
    exact (Fibre.reflection_fixed _ _).mp (congrArg (fun z : B.tests => z.val x) h)
  · intro h
    exact Subtype.ext (funext fun x => (Fibre.reflection_fixed _ _).mpr (congrFun h x))

theorem real_tests_dense (u : B.realV P) :
    ∃ r : ℕ → B.tests, (∀ n, B.im (r n).val = 0) ∧
      Tendsto ((B.testGraph P).lift ∘ r) atTop (𝓝 u.val) := by
  obtain ⟨r,hr,ht⟩ := (B.reflectionData P).real_dense (B.test_injective P 2) u
  exact ⟨r,fun n => (B.reflectTest_fixed _).mp (hr n),ht⟩

theorem gradient_fixed (u : B.realV P) :
    (B.testGraph P).gradient u.val ∈ (B.covectorConj P).fixed :=
  ((B.reflectionData P).gradient u.val).symm.trans
    (congrArg (B.testGraph P).gradient ((B.realForm P).form.fixed_apply u))

abbrev realGradient := (B.reflectionData P).realGradient

theorem gradient_energy (u : (B.testGraph P).Domain) :
    (B.closedForm P).q u u = ↑(‖(B.testGraph P).gradient u‖ ^ 2) := by
  rw [B.closedForm_energy,inner_self_eq_norm_sq_to_K]
  simp

end Plane.BundleData
end Curvature.Heat
