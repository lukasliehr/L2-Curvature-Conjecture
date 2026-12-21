import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Measurable sections and orthonormal coordinates

For `st:fd006-1:bundle-data` and `st:fd006-1:measurable-frame`, keep
the ambient σ-algebra on the base distinct from its Borel σ-algebra.
The change of fibre coordinates is Borel in both directions, independently
of the measure later used to form classes.
-/

open Filter MeasureTheory Set Bundle
open scoped Bundle RealInnerProductSpace
noncomputable section

namespace Curvature.Hilbert.Sections

abbrev Model (m : ℕ) := EuclideanSpace ℝ (Fin m)

variable {M : Type*}

/-- The representative is a section of the actual bundle. Its total-space
map uses the given measurable structure on the base. -/
def MeasurableSection (F : Type*) {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [MeasurableSpace M] (s : ∀ x, V x) : Prop :=
  @Measurable M (TotalSpace F V) inferInstance (borel _)
    (fun x => TotalSpace.mk' F x (s x))

/-- The two maps are jointly Borel in the point and the fibre variable. -/
structure Frame (F : Type*) (V : M → Type*) [TopologicalSpace M]
    [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℝ (V x)] (m : ℕ) where
  iso : ∀ x, V x ≃ₗᵢ[ℝ] Model m
  forward : @Measurable (TotalSpace F V) (Model m) (borel _) inferInstance
    (fun z => iso z.1 z.2)
  inverse : @Measurable (M × Model m) (TotalSpace F V) (borel _) (borel _)
    (fun z => TotalSpace.mk' F z.1 ((iso z.1).symm z.2))

namespace Frame

variable {F : Type*} {V : M → Type*} [TopologicalSpace M]
    [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℝ (V x)] {m : ℕ} (U : Frame F V m)

def toCoords (s : ∀ x, V x) (x : M) : Model m := U.iso x (s x)

def fromCoords (f : M → Model m) (x : M) : V x := (U.iso x).symm (f x)

@[simp] theorem toCoords_fromCoords (f : M → Model m) : U.toCoords (U.fromCoords f) = f :=
  funext fun _ => LinearIsometryEquiv.apply_symm_apply _ _

@[simp] theorem fromCoords_toCoords (s : ∀ x, V x) : U.fromCoords (U.toCoords s) = s :=
  funext fun _ => LinearIsometryEquiv.symm_apply_apply _ _

variable [MeasurableSpace M]

theorem measurable_toCoords {s : ∀ x, V x} (hs : MeasurableSection F s) :
    Measurable (U.toCoords s) :=
  U.forward.comp hs

variable [OpensMeasurableSpace M]

theorem measurable_fromCoords {f : M → Model m} (hf : Measurable f) :
    MeasurableSection F (U.fromCoords f) := by
  have h : @Measurable M (M × Model m) inferInstance (borel _) (fun x => (x,f x)) :=
    (measurable_id.prodMk hf).mono le_rfl OpensMeasurableSpace.borel_le
  exact U.inverse.comp h

theorem measurable_iff (s : ∀ x, V x) :
    MeasurableSection F s ↔ Measurable (U.toCoords s) := by
  constructor
  · exact U.measurable_toCoords
  · intro h
    simpa using U.measurable_fromCoords h

omit [OpensMeasurableSpace M] in
include U in
theorem measurable_norm {s : ∀ x, V x} (hs : MeasurableSection F s) :
    Measurable (fun x => ‖s x‖) := by
  simpa only [toCoords, LinearIsometryEquiv.norm_map] using (U.measurable_toCoords hs).norm

end Frame
end Curvature.Hilbert.Sections
