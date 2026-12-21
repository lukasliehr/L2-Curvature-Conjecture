import Curvature.Heat.Setting
import Curvature.Heat.WeakGradient

/-!
# Real adjoint tests for the connection graph

Real compact tests suffice for the weak characterization.
Conjugation fixes their values and their formal adjoints.
Every complex test is the sum of a projected real test and
i times another such test, with both projections in the core.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace ComplexConjugate Topology
noncomputable section

namespace Curvature.Heat
attribute [local instance] InnerProductSpace.complexToReal

namespace Conjugation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : Conjugation H)

theorem anti (a : ℂ) (u : H) : C.J (a • u) = (conj a) • C.J u := by
  apply ext_inner_left ℂ
  intro v
  obtain ⟨x,rfl⟩ := C.involutive.surjective v
  rw [C.inner,inner_smul_right,inner_smul_right,C.inner,map_mul]

theorem split_real (u : H) :
    u = C.realPart u + Complex.I • C.realPart ((-Complex.I) • u) := by
  rw [C.realPart_apply,C.realPart_apply,C.anti,map_neg,Complex.conj_I,neg_neg,
    smul_comm Complex.I (1/2:ℝ),smul_add Complex.I,← mul_smul,← mul_smul,mul_neg,
    Complex.I_mul_I,neg_neg,one_smul,neg_one_smul]
  module

theorem inner_real {x y : H} (hx : x ∈ C.fixed) (hy : y ∈ C.fixed) :
    ⟪x,y⟫_ℂ = (↑(⟪x,y⟫_ℂ).re : ℂ) := C.fixed_inner ⟨x,hx⟩ ⟨y,hy⟩

theorem complex_tests {G E : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A : H →L[ℂ] G) (B : H →L[ℂ] E)
    (w : G) (u : E) (x : H)
    (hr : ⟪A (C.realPart x),w⟫_ℂ = ⟪B (C.realPart x),u⟫_ℂ)
    (hi : ⟪A (C.realPart ((-Complex.I) • x)),w⟫_ℂ =
      ⟪B (C.realPart ((-Complex.I) • x)),u⟫_ℂ) : ⟪A x,w⟫_ℂ = ⟪B x,u⟫_ℂ := by
  rw [C.split_real x,map_add A,map_add B,map_smul A,map_smul B,
    inner_add_left,inner_add_left,inner_smul_left,inner_smul_left,hr,hi]

end Conjugation

namespace Plane.BundleData
variable (B : BundleData) {c : ℝ} (P : Comparable c)
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

def WeakReal (u : B.realH P) (w : B.realG P) : Prop :=
  ∀ z : B.formTests, B.reflectFormTest z = z →
    (⟪B.formTestClass P z,w.val⟫_ℂ).re = (⟪B.testClass P (B.adjoint P z),u.val⟫_ℂ).re

private theorem fixed_test {u : B.realH P} {w : B.realG P} (h : B.WeakReal P u w)
    (z : B.formTests) (hz : B.reflectFormTest z = z) :
    ⟪B.formTestClass P z,w.val⟫_ℂ = ⟪B.testClass P (B.adjoint P z),u.val⟫_ℂ := by
  have hv : B.formTestClass P z ∈ (B.covectorConj P).fixed :=
    (B.covectorConj_class P z).trans (congrArg (B.formTestClass P) hz)
  have he : (B.formGraph P).lift z ∈ (B.realForm₁ P).form.fixed :=
    ((B.covectorReflection P).lift z).trans (congrArg (B.formGraph P).lift hz)
  have ht := B.starGradient_fixed P ⟨_,he⟩
  have ht' : B.testClass P (B.adjoint P z) ∈ (B.sectionConj P).fixed := by
    rw [← B.starGradient_test]
    exact ht
  exact ((B.covectorConj P).inner_real hv w.property).trans ((congrArg Complex.ofReal
    (h z hz)).trans ((B.sectionConj P).inner_real ht' u.property).symm)

theorem weak_of_real {u : B.realH P} {w : B.realG P} (h : B.WeakReal P u w) :
    B.Weak P u.val w.val := by
  let T := B.formGraph P
  let A := B.covectorReflection P
  have hr (z : B.formTests) :
      ⟪T.iota (A.conjugation.realPart (T.lift z)),w.val⟫_ℂ =
      ⟪B.starGradient P (A.conjugation.realPart (T.lift z)),u.val⟫_ℂ := by
    obtain ⟨v,hv,he⟩ := A.real_lift (B.formTest_injective P) z
    rw [← he,B.starGradient_test]
    exact B.fixed_test P h _ hv
  intro z
  have hi := hr ((-Complex.I) • z)
  rw [map_smul] at hi
  rw [← B.starGradient_test]
  change ⟪T.iota (T.lift z),w.val⟫_ℂ = ⟪B.starGradient P (T.lift z),u.val⟫_ℂ
  exact A.conjugation.complex_tests T.iota (B.starGradient P) w.val u.val (T.lift z) (hr z) hi

theorem weak_real_domain {u : B.realH P} {w : B.realG P} (h : B.WeakReal P u w) :
    ∃ v : B.realV P, (B.testGraph P).iota v.val = u.val ∧
      (B.testGraph P).gradient v.val = w.val ∧ ‖v.val‖^2 = ‖u.val‖^2 + ‖w.val‖^2 := by
  obtain ⟨v,hv,hw⟩ := (B.weak_iff P _ _).mp (B.weak_of_real P h)
  have hf : v ∈ (B.realForm P).form.fixed := by
    apply B.iota_injective P
    exact ((B.reflectionData P).iota v).trans
      ((congrArg (B.sectionConj P).J hv).trans (((B.sectionConj P).mem_fixed.mp u.property).trans hv.symm))
  exact ⟨⟨v,hf⟩,hv,hw,by
    change ‖v‖^2 = _
    rw [(B.testGraph P).norm_sq,hv,hw]⟩

end Plane.BundleData
end Curvature.Heat
