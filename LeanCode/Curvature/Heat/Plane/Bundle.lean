import Curvature.Heat.Plane.Classes
import Curvature.Heat.Plane.Fibre
import Curvature.Hilbert.Sections
import Curvature.Geometry.Current.Tensorial

/-!
# Smooth complex sections of a real metric bundle

Definition 22.10(2)–(3) (`st:heat-a:plane`). The metric and connection
live on a real vector bundle of arbitrary finite rank. The complex
section has two intrinsic real parts. Smoothness refers to these
sections of the original bundle, independently of any Borel frame.
-/

open Filter MeasureTheory Set Bundle Module
open scoped ENNReal Bundle ContDiff Manifold Topology
noncomputable section

namespace Curvature.Heat.Plane
open Sobolev Complexified Hilbert.Sections

local notation "I" => 𝓘(ℝ, X)

/-- Compact support for a dependent section. -/
def Supported {V : X → Type*} [∀ x, Zero (V x)] (s : ∀ x, V x) : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, s x = 0

namespace Supported
variable {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {s t : ∀ x, V x}

omit [∀ x, Module ℂ (V x)] in
theorem add (hs : Supported s) (ht : Supported t) : Supported (s + t) := by
  obtain ⟨K,hK,h⟩ := hs
  obtain ⟨L,hL,h'⟩ := ht
  exact ⟨K ∪ L,hK.union hL,fun x hx => by
    rw [Pi.add_apply,h x (fun y => hx (.inl y)),h' x (fun y => hx (.inr y)),zero_add]⟩

theorem smul (hs : Supported s) (a : ℂ) : Supported (a • s) := by
  obtain ⟨K,hK,h⟩ := hs
  exact ⟨K,hK,fun x hx => by rw [Pi.smul_apply,h x hx,smul_zero]⟩

end Supported

universe u v

-- The model and the actual fibres may live in distinct universes.
set_option linter.checkUnivs false in
/-- Smooth real metric bundle and compatible smooth real connection.
The metric on the base will be a separate argument. -/
structure BundleData where
  A : Type u
  [group : NormedAddCommGroup A]
  [space : NormedSpace ℝ A]
  [finite : FiniteDimensional ℝ A]
  V : X → Type v
  [total : TopologicalSpace (TotalSpace A V)]
  [groups : ∀ x, NormedAddCommGroup (V x)]
  [metrics : ∀ x, InnerProductSpace ℝ (V x)]
  [fibres : FiberBundle A V]
  [bundle : VectorBundle ℝ A V]
  [smooth : ContMDiffVectorBundle ∞ A V I]
  [riemannian : IsContMDiffRiemannianBundle I ∞ A V]
  D : CovariantDerivative I A V
  regular : Current.SmoothConnection D
  compatible : D.IsMetricCompatible

attribute [instance] BundleData.group BundleData.space BundleData.finite BundleData.total
  BundleData.groups BundleData.metrics BundleData.fibres BundleData.bundle BundleData.smooth
  BundleData.riemannian

namespace BundleData

variable (B : BundleData)

/-- Choose once, for all exponents and all base metrics. -/
def frame : Frame B.A B.V (finrank ℝ B.A) := Classical.choice (measurable_frame I (finBasis ℝ B.A))

instance fibreFinite (x : X) : FiniteDimensional ℝ (B.V x) :=
  (B.frame.iso x).symm.toLinearEquiv.finiteDimensional

abbrev Fibre (x : X) := Complexified (B.V x)
abbrev Section := ∀ x, B.Fibre x
abbrev Form := ∀ x, Fin 2 → B.Fibre x
abbrev RealSection := ∀ x, B.V x
abbrev ModelC := Complexified (Model (finrank ℝ B.A))

def re (s : B.Section) : B.RealSection := fun x => realPart _ (s x)
def im (s : B.Section) : B.RealSection := fun x => Fibre.imag (s x)
def complex (s t : B.RealSection) : B.Section := fun x => ofPair (s x) (t x)

@[simp] theorem re_complex (s t : B.RealSection) : B.re (B.complex s t) = s :=
  funext fun _ => realPart_ofPair _ _

@[simp] theorem im_complex (s t : B.RealSection) : B.im (B.complex s t) = t :=
  funext fun _ => Fibre.imag_ofPair _ _

@[simp] theorem complex_re_im (s : B.Section) : B.complex (B.re s) (B.im s) = s :=
  funext fun _ => Fibre.assemble _

@[simp] theorem re_zero : B.re 0 = 0 := funext fun _ => map_zero _
@[simp] theorem im_zero : B.im 0 = 0 := funext fun _ => Fibre.imag_zero

theorem re_add (s t : B.Section) : B.re (s + t) = B.re s + B.re t :=
  funext fun _ => map_add _ _ _

theorem im_add (s t : B.Section) : B.im (s + t) = B.im s + B.im t :=
  funext fun _ => Fibre.imag_add _ _

theorem re_smul (a : ℂ) (s : B.Section) :
    B.re (a • s) = a.re • B.re s - a.im • B.im s :=
  funext fun _ => Fibre.real_smul _ _

theorem im_smul (a : ℂ) (s : B.Section) :
    B.im (a • s) = a.re • B.im s + a.im • B.re s :=
  funext fun _ => Fibre.imag_smul _ _

abbrev RealSmooth (s : B.RealSection) (U : Set X) :=
  ContMDiffOn I ((I).prod 𝓘(ℝ,B.A)) ∞ (fun x => TotalSpace.mk' B.A x (s x)) U

def SmoothOn (s : B.Section) (U : Set X) : Prop :=
  B.RealSmooth (B.re s) U ∧ B.RealSmooth (B.im s) U

variable {B} {U : Set X} {s t : B.Section}

theorem SmoothOn.add (hs : B.SmoothOn s U) (ht : B.SmoothOn t U) : B.SmoothOn (s+t) U := by
  rw [SmoothOn,B.re_add,B.im_add]
  exact ⟨hs.1.add_section ht.1,hs.2.add_section ht.2⟩

theorem SmoothOn.smul (hs : B.SmoothOn s U) (a : ℂ) : B.SmoothOn (a • s) U := by
  rw [SmoothOn,B.re_smul,B.im_smul]
  have h (r : ℝ) : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (fun _ : X => r) U := contMDiffOn_const
  exact ⟨((h a.re).smul_section hs.1).sub_section ((h a.im).smul_section hs.2),
    ((h a.re).smul_section hs.2).add_section ((h a.im).smul_section hs.1)⟩

variable (B)

theorem smoothOn_zero (U : Set X) : B.SmoothOn 0 U := by
  rw [SmoothOn,B.re_zero,B.im_zero]
  exact ⟨contMDiffOn_zeroSection ℝ B.V,contMDiffOn_zeroSection ℝ B.V⟩

/-- The actual smooth compactly supported complex sections. -/
def tests : Submodule ℂ B.Section where
  carrier := {s | B.SmoothOn s univ ∧ Supported s}
  add_mem' hs ht := ⟨hs.1.add ht.1,hs.2.add ht.2⟩
  zero_mem' := ⟨B.smoothOn_zero _,∅,isCompact_empty,fun _ _ => rfl⟩
  smul_mem' a _ hs := ⟨hs.1.smul a,hs.2.smul a⟩

/-- Borel measurability in any smooth real trivialization, separately
on real and imaginary parts. See `Sections.measurableSection_iff`. -/
def Borel (s : B.Section) : Prop :=
  MeasurableSection B.A (B.re s) ∧ MeasurableSection B.A (B.im s)

theorem borel_of_smooth {s : B.Section} (hs : B.SmoothOn s univ) : B.Borel s :=
  ⟨of_continuous (contMDiffOn_univ.mp hs.1).continuous,
    of_continuous (contMDiffOn_univ.mp hs.2).continuous⟩

def iso (x : X) : B.Fibre x ≃ₗᵢ[ℂ] B.ModelC := Fibre.extend (B.frame.iso x)

def coords : Coordinates B.Fibre B.ModelC := ⟨fun x => (B.iso x).toLinearEquiv⟩

theorem encode (s : B.Section) (x : X) :
    B.coords.encode s x = B.iso x (s x) := rfl

theorem encode_eq (s : B.Section) :
    B.coords.encode s = fun x =>
      ofPair (B.frame.toCoords (B.re s) x) (B.frame.toCoords (B.im s) x) := rfl

theorem measurable_iff (s : B.Section) : Measurable (B.coords.encode s) ↔ B.Borel s := by
  rw [Borel,B.frame.measurable_iff,B.frame.measurable_iff,B.encode_eq]
  constructor
  · intro h
    have hr := (realPart (Model (finrank ℝ B.A))).continuous.measurable
    refine ⟨by simpa only [Function.comp_def,realPart_ofPair] using hr.comp h,?_⟩
    have hi := hr.comp (h.const_smul (-Complex.I))
    simpa only [Function.comp_def,Pi.smul_apply,Pi.neg_apply,neg_smul,I_smul_ofPair,map_neg,
      realPart_ofPair,neg_neg] using hi
  · rintro ⟨h₁,h₂⟩
    exact (embed.continuous.measurable.comp h₁).add
      ((embed.continuous.measurable.comp h₂).const_smul Complex.I)

end BundleData
end Curvature.Heat.Plane
