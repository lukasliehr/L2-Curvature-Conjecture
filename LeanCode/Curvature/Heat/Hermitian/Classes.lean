import Curvature.Hilbert.Sections
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Complex scalar multiplication on classes of bundle sections

For `st:fm039-1:closed-gradient-form`, keep the actual a.e. quotient
and complete norm of `Hilbert.Sections.L2` for the underlying real
metric. A real measurable frame need not respect multiplication by i.
We act on sections before taking their classes.
-/

open Filter MeasureTheory Bundle
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section

namespace Curvature.Heat.Hermitian

open Hilbert.Sections

attribute [local instance] InnerProductSpace.complexToReal

variable {M : Type*} [TopologicalSpace M]

/-- Jointly Borel orthonormal coordinates for the real part of the metric,
and the action of constant complex scalars on the total space. -/
structure Coordinates (A : Type*) (P : M → Type*) [TopologicalSpace (TotalSpace A P)]
    [∀ x, NormedAddCommGroup (P x)] [∀ x, InnerProductSpace ℂ (P x)] (m : ℕ) where
  frame : Frame A P m
  action : ∀ c : ℂ, @Measurable (TotalSpace A P) (TotalSpace A P) (borel _) (borel _)
    (fun z => TotalSpace.mk' A z.1 (c • z.2))

namespace Coordinates

variable {A : Type*} {P : M → Type*} [TopologicalSpace (TotalSpace A P)]
    [∀ x, NormedAddCommGroup (P x)] [∀ x, InnerProductSpace ℂ (P x)]
    {m : ℕ} (C : Coordinates A P m) [MeasurableSpace M] {μ : Measure M}
    {s t : ∀ x, P x}

include C in
theorem measurable_smul (c : ℂ) (hs : MeasurableSection A s) : MeasurableSection A (c • s) :=
  (C.action c).comp hs

include C in
theorem mem_smul (c : ℂ) (hs : MemL2 A μ s) : MemL2 A μ (c • s) := by
  refine ⟨C.measurable_smul c hs.1, ?_⟩
  rw [show (fun x => ‖(c • s) x‖) = ‖c‖ • (fun x => ‖s x‖) from funext fun _ => norm_smul _ _]
  exact hs.2.const_smul ‖c‖

/-- The same underlying real a.e. quotient, with a complex Hilbert structure. -/
def Space (μ : Measure M) := Hilbert.Sections.L2 C.frame μ

def classOf (hs : MemL2 A μ s) : C.Space μ := C.frame.classOf hs

theorem classOf_eq_iff (hs : MemL2 A μ s) (ht : MemL2 A μ t) :
    C.classOf hs = C.classOf ht ↔ ∀ᵐ x ∂μ, s x = t x := C.frame.classOf_eq_iff hs ht

theorem exists_classOf (q : C.Space μ) : ∃ s, ∃ hs : MemL2 A μ s, C.classOf hs = q :=
  C.frame.exists_classOf q

variable [OpensMeasurableSpace M]

instance (μ : Measure M) : NormedAddCommGroup (C.Space μ) :=
  inferInstanceAs (NormedAddCommGroup (Hilbert.Sections.L2 C.frame μ))

instance (μ : Measure M) : CompleteSpace (C.Space μ) :=
  inferInstanceAs (CompleteSpace (Hilbert.Sections.L2 C.frame μ))

def representative (q : C.Space μ) : ∀ x, P x :=
  Hilbert.Sections.L2.representative (U := C.frame) q

theorem mem_representative (q : C.Space μ) : MemL2 A μ (C.representative q) :=
  Hilbert.Sections.L2.mem_representative (U := C.frame) q

@[simp] theorem classOf_representative (q : C.Space μ) : C.classOf (C.mem_representative q) = q :=
  Hilbert.Sections.L2.classOf_representative (U := C.frame) q

theorem represents_iff (q : C.Space μ) (hs : MemL2 A μ s) :
    C.classOf hs = q ↔ ∀ᵐ x ∂μ, s x = C.representative q x :=
  Hilbert.Sections.L2.represents_iff (U := C.frame) q hs

theorem classOf_norm (hs : MemL2 A μ s) :
    ‖C.classOf hs‖ = (eLpNorm (fun x => ‖s x‖) 2 μ).toReal := C.frame.classOf_norm hs

@[simp] theorem classOf_zero (μ : Measure M) : C.classOf (C.frame.mem_zero μ) = 0 :=
  C.frame.classOf_zero μ

theorem classOf_add (hs : MemL2 A μ s) (ht : MemL2 A μ t) :
    C.classOf (C.frame.mem_add hs ht) = C.classOf hs + C.classOf ht :=
  C.frame.classOf_add hs ht

instance (μ : Measure M) : SMul ℂ (C.Space μ) where
  smul c q := C.classOf (C.mem_smul c (C.mem_representative q))

theorem classOf_smul (c : ℂ) (hs : MemL2 A μ s) :
    C.classOf (C.mem_smul c hs) = c • C.classOf hs :=
  (C.classOf_eq_iff _ _).mpr (((C.represents_iff _ hs).mp rfl).mono fun _ he =>
    congrArg (c • ·) he)

/-- The submodule of square-integrable Borel representatives. -/
def sections (μ : Measure M) : Submodule ℂ (∀ x, P x) where
  carrier := {s | MemL2 A μ s}
  zero_mem' := C.frame.mem_zero μ
  add_mem' := C.frame.mem_add
  smul_mem' c _ := C.mem_smul c

def toClass (μ : Measure M) : C.sections μ →+ C.Space μ where
  toFun s := C.classOf s.property
  map_zero' := C.classOf_zero μ
  map_add' s t := C.classOf_add s.property t.property

instance (μ : Measure M) : Module ℂ (C.Space μ) :=
  Function.Surjective.module ℂ (C.toClass μ)
    (fun q => ⟨⟨_, C.mem_representative q⟩, C.classOf_representative q⟩)
    (fun c s => C.classOf_smul c s.property)

instance (μ : Measure M) : NormedSpace ℂ (C.Space μ) where
  norm_smul_le c q := by
    obtain ⟨s,hs,rfl⟩ := C.exists_classOf q
    rw [← C.classOf_smul, C.classOf_norm, C.classOf_norm]
    have he : (fun x => ‖(c • s) x‖) = ‖c‖ • (fun x => ‖s x‖) :=
      funext fun _ => norm_smul _ _
    rw [he, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, norm_norm]

/-- Zero-dimensional fibres yield a zero section space for every measure. -/
theorem rank_zero (C : Coordinates A P 0) (μ : Measure M) : Subsingleton (C.Space μ) :=
  Hilbert.Sections.L2.rank_zero C.frame μ

end Coordinates
end Curvature.Heat.Hermitian
