import Curvature.Heat.Setting.Cotangent.Real

/-!
# Real energies and real representatives

Use the real part of the first-linear complex energy on the fixed
space. Every real covector class has a representative in the
original real fibres. The length formulas use exactly the same
coordinate norms at the two endpoint exponents.
-/

open Filter MeasureTheory Set Bundle
open scoped ENNReal InnerProductSpace ComplexConjugate Topology Manifold Bundle ContDiff
noncomputable section

namespace Curvature.Heat
attribute [local instance] InnerProductSpace.complexToReal

namespace ClosedForm.Conjugation

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {F : ClosedForm H V} (A : F.Conjugation)

def realEnergy (u v : A.form.fixed) := (F.q u.val v.val).re

theorem realEnergy_coe (u v : A.form.fixed) :
    ↑(A.realEnergy u v) = F.q u.val v.val := by
  have he : F.q u.val v.val =
      ((⟪v,u⟫_ℝ - ⟪A.iota v,A.iota u⟫_ℝ : ℝ) : ℂ) := by
    rw [ClosedForm.q,A.form.fixed_inner,Complex.ofReal_sub,← A.ambient.fixed_inner]
    rfl
  rw [realEnergy,he,Complex.ofReal_re]

theorem real_norm_sq (u : A.form.fixed) :
    ‖u‖ ^ 2 = ‖A.iota u‖ ^ 2 + A.realEnergy u u := F.norm_sq u.val

end ClosedForm.Conjugation

namespace Plane.BundleData
open Sobolev Complexified

set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
variable (B : BundleData) {c : ℝ} (P : Comparable c)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem norm_section_class (u : Lp B.ModelC p P.μ) :
    ‖u‖ = (eLpNorm (fun x => ‖B.coords.representative u x‖) p P.μ).toReal := by
  have he := B.section_norm P (B.coords.mem_representative u)
  rw [B.coords.classOf_representative] at he
  exact he

theorem norm_covector_class (u : Lp (Rows B.ModelC) p P.μ) :
    ‖u‖ = (eLpNorm (fun x => ‖P.orthogonal x (B.Fibre x)
      ((B.formCoords P).representative u x)‖) p P.μ).toReal := by
  have he := B.covector_norm P ((B.formCoords P).mem_representative u)
  rw [Coordinates.classOf_representative] at he
  exact he

theorem real_form_representative (u : B.realFormLp P p) :
    ∃ r : ∀ x, Fin 2 → B.V x, ∃ hr : (B.formCoords P).Mem p P.μ
      (fun x i => ofPair (r x i) 0), (B.formCoords P).classOf hr = u.val := by
  obtain ⟨z,hz,he⟩ := (B.formCoords P).exists_classOf u.val
  have hf : (B.formCoords P).classOf hz ∈ B.formConjugation.fixedLp P.μ p := he.symm ▸ u.property
  let r (x : X) (i : Fin 2) := realPart _ (z x i)
  let w : B.Form := fun x i => ofPair (r x i) 0
  have ha : ∀ᵐ x ∂P.μ, w x = z x := by
    filter_upwards [(B.fixed_form_class P hz).mp hf] with x hx
    exact funext fun i => (congrArg (ofPair (r x i)) (hx i).symm).trans (Fibre.assemble _)
  have hr : (B.formCoords P).Mem p P.μ w := by
    have hu := (B.form_mem_iff P p z).mp hz
    refine (B.form_mem_iff P p _).mpr ⟨?_,hu.2.ae_eq ?_⟩
    · have h₀ := (B.borel_of_smooth (B.smoothOn_zero univ)).2
      rw [B.im_zero] at h₀
      intro i
      change B.Borel (B.complex (fun x => r x i) 0)
      rw [Borel,B.re_complex,B.im_complex]
      exact ⟨(hu.1 i).1,h₀⟩
    · exact ha.mono fun x hx => congrArg (fun v => ‖P.orthogonal x (B.Fibre x) v‖) hx.symm
  exact ⟨r,hr,(((B.formCoords P).classOf_eq_iff hr hz).mpr ha).trans he⟩

end Plane.BundleData
end Curvature.Heat
