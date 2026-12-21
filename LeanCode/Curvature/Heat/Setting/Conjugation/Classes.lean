import Curvature.Heat.Setting.Conjugation.Sections
import Mathlib.Data.Real.ConjExponents

/-!
# Real section classes and the geometric Lᵖ sizes

Use one measurable orthonormal identification for all exponents.
A fixed section class admits a Borel representative from the
original real bundle. Its size, as for a complex section class,
is the Lᵖ size of the pointwise fibre length.
-/

open Filter MeasureTheory Set Bundle
open scoped ENNReal InnerProductSpace ComplexConjugate Topology Manifold Bundle ContDiff
noncomputable section

namespace Curvature.Heat
attribute [local instance] InnerProductSpace.complexToReal

namespace Plane
theorem dual_exponent {p : ℝ≥0∞} (hp : 1 ≤ p) :
    p⁻¹ + p.conjExponent⁻¹ = 1 ∧ ENNReal.conjExponent 1 = ⊤ ∧ ENNReal.conjExponent ⊤ = 1 := by
  haveI : ENNReal.HolderConjugate p p.conjExponent := .conjExponent hp
  exact ⟨by simpa using ENNReal.HolderTriple.inv_add_inv_eq_inv p p.conjExponent 1,
    by simp [ENNReal.conjExponent],by simp [ENNReal.conjExponent]⟩
end Plane

namespace Plane.BundleData
open Sobolev Complexified

set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
variable (B : BundleData) {c : ℝ} (P : Comparable c)


variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

abbrev realLp (p : ℝ≥0∞) [Fact (1 ≤ p)] := ↥(B.conjugation.fixedLp P.μ p)

abbrev realFormLp (p : ℝ≥0∞) [Fact (1 ≤ p)] := ↥(B.formConjugation.fixedLp P.μ p)

theorem section_norm {s : B.Section} (hs : B.coords.Mem p P.μ s) :
    ‖B.coords.classOf hs‖ = (eLpNorm (fun x => ‖s x‖) p P.μ).toReal := by
  rw [B.coords.classOf_norm]
  simp only [B.encode,LinearIsometryEquiv.norm_map]

theorem covector_norm {z : B.Form} (hz : (B.formCoords P).Mem p P.μ z) :
    ‖(B.formCoords P).classOf hz‖ =
      (eLpNorm (fun x => ‖P.orthogonal x (B.Fibre x) (z x)‖) p P.μ).toReal := by
  rw [(B.formCoords P).classOf_norm]
  simp only [B.form_encode_norm]

theorem fixed_class {s : B.Section} (hs : B.coords.Mem p P.μ s) :
    B.coords.classOf hs ∈ B.conjugation.fixedLp P.μ p ↔ ∀ᵐ x ∂P.μ, B.im s x = 0 := by
  rw [B.conjugation.mem_fixedLp]
  refine eventually_congr ?_
  filter_upwards [B.coords.classOf_ae hs] with x hx
  rw [hx,B.encode_reflect,B.encode,B.encode,(B.iso x).injective.eq_iff]
  exact Fibre.reflection_fixed _ _

theorem fixed_form_class {z : B.Form} (hz : (B.formCoords P).Mem p P.μ z) :
    (B.formCoords P).classOf hz ∈ B.formConjugation.fixedLp P.μ p ↔
      ∀ᵐ x ∂P.μ, ∀ i, Fibre.imag (z x i) = 0 := by
  rw [B.formConjugation.mem_fixedLp]
  refine eventually_congr ?_
  filter_upwards [(B.formCoords P).classOf_ae hz] with x hx
  rw [hx,B.encode_reflectForm]
  change ((B.formCoords P).iso x _ = (B.formCoords P).iso x _) ↔ _
  rw [((B.formCoords P).iso x).injective.eq_iff,funext_iff]
  exact forall_congr' fun i => Fibre.reflection_fixed _ _

theorem real_representative (u : B.realLp P p) :
    ∃ r : B.RealSection, ∃ hr : B.coords.Mem p P.μ (B.complex r 0),
      B.coords.classOf hr = u.val := by
  obtain ⟨s,hs,he⟩ := B.coords.exists_classOf u.val
  have hf : B.coords.classOf hs ∈ B.conjugation.fixedLp P.μ p := he.symm ▸ u.property
  have ha : ∀ᵐ x ∂P.μ, B.complex (B.re s) 0 x = s x := by
    filter_upwards [(B.fixed_class P hs).mp hf] with x hx
    exact (congrArg (ofPair (B.re s x)) hx.symm).trans (Fibre.assemble _)
  have hr : B.coords.Mem p P.μ (B.complex (B.re s) 0) := by
    have hu := (B.mem_iff P p s).mp hs
    refine (B.mem_iff P p _).mpr ⟨?_,hu.2.ae_eq ?_⟩
    · have h₀ := (B.borel_of_smooth (B.smoothOn_zero univ)).2
      rw [B.im_zero] at h₀
      rw [Borel,B.re_complex,B.im_complex]
      exact ⟨hu.1.1,h₀⟩
    · exact ha.mono fun _ hx => congrArg norm hx.symm
  exact ⟨B.re s,hr,((B.coords.classOf_eq_iff hr hs).mpr ha).trans he⟩

end Plane.BundleData
end Curvature.Heat
