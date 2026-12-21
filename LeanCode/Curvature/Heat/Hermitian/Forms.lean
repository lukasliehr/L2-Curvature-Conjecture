import Curvature.Heat.Hermitian.Bundle
import Curvature.Heat.Hermitian.Slots
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# The complex Hilbert space of bundle-valued covectors

For `st:fm039-1:closed-gradient-form`, realize L² of the hom bundle as
the Hilbert sum of the L² spaces of the measured slots. All classes lift
to actual sections and equality is precisely a.e. equality in the hom
fibres. The length in the measure condition is Hilbert–Schmidt.
-/

open Filter MeasureTheory Bundle Module Set
open scoped Bundle InnerProductSpace

noncomputable section

namespace Curvature.Heat.Hermitian

open Hilbert.Sections

variable {M E A : Type*} [TopologicalSpace M] {T P : M → Type*}
    [TopologicalSpace (TotalSpace E T)] [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [TopologicalSpace (TotalSpace A P)]
    [∀ x, NormedAddCommGroup (P x)] [∀ x, InnerProductSpace ℂ (P x)]
    {d m : ℕ} (C : Coordinates A P m) (U : Frame E T d)
    [MeasurableSpace M] {μ : Measure M} {Z W : Form T P}

variable (A) in
def MemForm (μ : Measure M) (Z : Form T P) : Prop :=
  ∀ i, MemL2 A μ (slot U Z i)

theorem MemForm.norm (hZ : MemForm A U μ Z) : MemLp (formNorm U Z) 2 μ :=
  (show MemLp (fun x => (WithLp.toLp 2 fun i => ‖slot U Z i x‖ : Model d)) 2 μ from
    memLp_piLp_iff.mpr fun i => (hZ i).2).norm

variable [OpensMeasurableSpace M]

attribute [local instance] InnerProductSpace.complexToReal in
include C in
theorem memForm_iff [SecondCountableTopology M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [FiberBundle E T] [VectorBundle ℝ E T] [FiberBundle A P] [VectorBundle ℝ A P] :
    MemForm A U μ Z ↔
      MeasurableSection (E →L[ℝ] A) Z ∧ MemLp (formNorm U Z) 2 μ := by
  rw [measurable_hom_iff U]
  refine ⟨fun h => ⟨fun i => (h i).1, h.norm U⟩, ?_⟩
  rintro ⟨hm,hn⟩ i
  refine ⟨hm i, hn.mono' (C.frame.measurable_norm (hm i)).aestronglyMeasurable ?_⟩
  exact .of_forall fun x => (norm_norm _).le.trans (slot_norm_le U Z i x)

namespace Coordinates

/-- Each slot is a section class with its full complex Hilbert structure. -/
abbrev FormSpace (d : ℕ) (μ : Measure M) := PiLp 2 (fun _ : Fin d => C.Space μ)

def formClassOf (hZ : MemForm A U μ Z) : C.FormSpace d μ :=
  WithLp.toLp 2 fun i => C.classOf (hZ i)

omit [OpensMeasurableSpace M] in
theorem formClassOf_eq_iff (hZ : MemForm A U μ Z) (hW : MemForm A U μ W) :
    C.formClassOf U hZ = C.formClassOf U hW ↔ ∀ᵐ x ∂μ, Z x = W x := by
  constructor
  · intro h
    have hh : ∀ i, ∀ᵐ x ∂μ, slot U Z i x = slot U W i x :=
      fun i => (C.classOf_eq_iff (hZ i) (hW i)).mp (congrArg (fun z : C.FormSpace d μ => z i) h)
    exact (ae_all_iff.mpr hh).mono fun x hx => form_ext U x hx
  · intro h
    exact PiLp.ext fun i => (C.classOf_eq_iff (hZ i) (hW i)).mpr
      (h.mono fun x hx => by rw [slot,slot,hx])

def formRepresentative (q : C.FormSpace d μ) : Form T P :=
  assemble U (fun i => C.representative (q i))

theorem mem_formRepresentative (q : C.FormSpace d μ) :
    MemForm A U μ (C.formRepresentative U q) := by
  intro i
  rw [formRepresentative,slot_assemble]
  exact C.mem_representative _

@[simp] theorem formClassOf_representative (q : C.FormSpace d μ) :
    C.formClassOf U (C.mem_formRepresentative U q) = q := by
  apply PiLp.ext
  intro i
  exact (C.represents_iff (q i) _).mpr
    (.of_forall fun x => by rw [formRepresentative,slot_assemble])

theorem form_represents_iff (q : C.FormSpace d μ) (hZ : MemForm A U μ Z) :
    C.formClassOf U hZ = q ↔ ∀ᵐ x ∂μ, Z x = C.formRepresentative U q x := by
  rw [← C.formClassOf_eq_iff U hZ (C.mem_formRepresentative U q), formClassOf_representative]

theorem formClassOf_add (hZ : MemForm A U μ Z) (hW : MemForm A U μ W)
    (h : MemForm A U μ (Z+W)) :
    C.formClassOf U h = C.formClassOf U hZ + C.formClassOf U hW :=
  PiLp.ext fun i => C.classOf_add (hZ i) (hW i)

theorem formClassOf_smul (c : ℂ) (hZ : MemForm A U μ Z) (h : MemForm A U μ (c • Z)) :
    C.formClassOf U h = c • C.formClassOf U hZ :=
  PiLp.ext fun i => C.classOf_smul c (hZ i)

/-- The integral is the geometric pairing, in either tangent frame by
`formPair_eq`. The two representatives are arbitrary. -/
theorem formClassOf_pairing (hZ : MemForm A U μ Z) (hW : MemForm A U μ W) :
    Integrable (formPair U Z W) μ ∧
    ⟪C.formClassOf U hW,C.formClassOf U hZ⟫_ℂ = ∫ x, formPair U Z W x ∂μ := by
  have hi (i : Fin d) (_ : i ∈ Finset.univ) := (C.classOf_pairing (hZ i) (hW i)).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [PiLp.inner_apply, show formPair U Z W =
    (fun x => ∑ i, ⟪slot U W i x,slot U Z i x⟫_ℂ) from rfl, integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i _ => (C.classOf_pairing (hZ i) (hW i)).2.1

theorem formClassOf_norm_sq (hZ : MemForm A U μ Z) :
    ‖C.formClassOf U hZ‖ ^ 2 = ∫ x, formNorm U Z x ^ 2 ∂μ := by
  obtain ⟨hi,h⟩ := C.formClassOf_pairing U hZ hZ
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h, ← integral_re hi]
  exact integral_congr_ae (.of_forall fun x => by simp only [formPair_self]; rfl)

theorem formClassOf_norm (hZ : MemForm A U μ Z) :
    ‖C.formClassOf U hZ‖ = (eLpNorm (formNorm U Z) 2 μ).toReal := by
  have hh := (hZ.norm U).coeFn_toLp.symm
  have he := (Hilbert.inner_pairing hh hh).2.1
  rw [real_inner_self_eq_norm_sq, Lp.norm_toLp] at he
  refine (sq_eq_sq₀ (norm_nonneg _) ENNReal.toReal_nonneg).mp ?_
  rw [C.formClassOf_norm_sq U, he]
  exact integral_congr_ae (.of_forall fun x => by simp only [real_inner_self_eq_norm_sq,
    Real.norm_of_nonneg (show 0 ≤ formNorm U Z x from norm_nonneg _)])

end Coordinates

/-- Equality in every actual covector fibre off a single null set. -/
def formSetoid (A : Type*) [TopologicalSpace (TotalSpace A P)] (μ : Measure M) :
    Setoid {Z : Form T P // MemForm A U μ Z} where
  r Z W := ∀ᵐ x ∂μ, Z.val x = W.val x
  iseqv := ⟨fun _ => .of_forall fun _ => rfl, fun h => h.mono fun _ he => he.symm,
    fun h k => (h.and k).mono fun _ he => he.1.trans he.2⟩

/-- Both directions of the identification with the measured Hilbert sum. -/
def Coordinates.formEquiv (μ : Measure M) :
    Quotient (formSetoid (P := P) U A μ) ≃ C.FormSpace d μ where
  toFun := Quotient.lift (fun Z => C.formClassOf U Z.property)
    (fun _ _ h => (C.formClassOf_eq_iff U _ _).mpr h)
  invFun q := Quotient.mk _ ⟨_, C.mem_formRepresentative U q⟩
  left_inv := by
    intro q
    refine Quotient.inductionOn q (fun Z => Quotient.sound ?_)
    exact ((C.form_represents_iff U _ Z.property).mp rfl).mono fun _ h => h.symm
  right_inv := C.formClassOf_representative U

end Curvature.Heat.Hermitian
