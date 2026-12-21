import Curvature.Heat.PlaneScalar.Line
import Curvature.Heat.Plane.Connection
import Mathlib.Analysis.Distribution.TestFunction

/-!
# Scalar tests as sections of the complexified real line

Part 5, `st:heat-a:plane`. The real and imaginary projections are
intrinsic and do not depend on the chosen real orthonormal basis.
-/

open Filter MeasureTheory Set Bundle Manifold
open scoped Bundle ContDiff Distributions Manifold Topology
noncomputable section

namespace Curvature.Heat.PlaneScalar

open Plane (X BundleData)
open Sobolev (Complexified axis)
open Sobolev.Complexified

def scalar : BundleData where
  A := ℝ
  V := Line
  D := flat
  regular := regular
  compatible := compatible

def identify : ℂ ≃ₗᵢ[ℂ] Complexified ℝ where
  toFun z := ofPair z.re z.im
  invFun v := ⟨realPart ℝ v, Plane.Fibre.imag v⟩
  left_inv z := by simp
  right_inv v := by simp
  map_add' z w := by simp only [Complex.add_re,Complex.add_im,Plane.Fibre.add_pair]
  map_smul' c z := by
    simp only [RingHom.id_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Plane.Fibre.smul_pair]
  norm_map' z := by
    change ‖ofPair z.re z.im‖ = ‖z‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_ofPair_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq, sq]

abbrev Test := 𝓓((⊤ : TopologicalSpace.Opens X), ℂ)

def sectionOf (f : X → ℂ) : scalar.Section := fun x => identify (f x)

theorem real_section (f : X → ℂ) :
    scalar.re (sectionOf f) = Complex.reCLM ∘ f :=
  funext fun _ => realPart_ofPair _ _

theorem imag_section (f : X → ℂ) :
    scalar.im (sectionOf f) = Complex.imCLM ∘ f :=
  funext fun _ => Plane.Fibre.imag_ofPair _ _

set_option backward.isDefEq.respectTransparency false in
theorem smooth_section (f : X → ℂ) :
    scalar.SmoothOn (sectionOf f) univ ↔ ContDiff ℝ ∞ f := by
  simp only [Plane.BundleData.SmoothOn, real_section, imag_section, Plane.BundleData.RealSmooth, contMDiffOn_univ]
  constructor
  · rintro ⟨hr,hi⟩
    have hr' : ContDiff ℝ ∞ (Complex.reCLM ∘ f) :=
      contDiff_iff_contDiffAt.mpr fun x => smooth_iff.mp (hr x)
    have hi' : ContDiff ℝ ∞ (Complex.imCLM ∘ f) :=
      contDiff_iff_contDiffAt.mpr fun x => smooth_iff.mp (hi x)
    have h := (Complex.ofRealCLM.contDiff.comp hr').add
      ((Complex.ofRealCLM.contDiff.comp hi').mul (contDiff_const (c := Complex.I)))
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofRealCLM_apply,
      Complex.re_add_im] using h
  · intro hf
    exact ⟨fun _ => smooth_iff.mpr (Complex.reCLM.contDiff.comp hf).contDiffAt,
      fun _ => smooth_iff.mpr (Complex.imCLM.contDiff.comp hf).contDiffAt⟩

theorem supported_section (f : X → ℂ) :
    Plane.Supported (sectionOf f) ↔ HasCompactSupport f := by
  constructor
  · rintro ⟨K,hK,h⟩
    apply HasCompactSupport.of_support_subset_isCompact hK
    exact Function.support_subset_iff'.mpr fun x hx =>
      identify.injective ((h x hx).trans (map_zero identify).symm)
  · intro hf
    refine ⟨tsupport f,hf,fun x hx => ?_⟩
    change identify (f x) = 0
    rw [image_eq_zero_of_notMem_tsupport hx, map_zero]

def tests : Test ≃ₗ[ℂ] scalar.tests where
  toFun f := ⟨sectionOf f, (smooth_section _).mpr f.contDiff,
    (supported_section _).mpr f.hasCompactSupport⟩
  invFun s :=
    let f := fun x => identify.symm (s.val x)
    have he : sectionOf f = s.val := funext fun x => identify.apply_symm_apply _
    ⟨f, (smooth_section f).mp (he.symm ▸ s.property.1),
      (supported_section f).mp (he.symm ▸ s.property.2), Set.subset_univ _⟩
  left_inv f := by ext x; exact identify.symm_apply_apply _
  right_inv s := Subtype.ext (funext fun x => identify.apply_symm_apply _)
  map_add' f g := Subtype.ext (funext fun x => map_add identify (f x) (g x))
  map_smul' a f := Subtype.ext (funext fun x => map_smul identify a (f x))

theorem cov (f : Test) (x : X) (i : Fin 2) :
    scalar.cov (tests f).val x i = identify (fderiv ℝ f x (axis i)) := by
  have hd := (f.contDiff.differentiable (by simp)) x
  change ofPair (flat (scalar.re (sectionOf f)) x (axis i))
    (flat (scalar.im (sectionOf f)) x (axis i)) = _
  rw [real_section, imag_section, flat_apply, flat_apply,
    (Complex.reCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv,
    (Complex.imCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  rfl

end Curvature.Heat.PlaneScalar
