import Curvature.Green.Conventions.Completion

/-!
# Measured sections in finite rank

For `st:green:conventions` (1), use the existing measurable frame
of fibre isometries to realize section classes in the ordinary
Euclidean Lᵖ space. Every class has a measurable section representative
and the norm is the scalar norm of the fibre length.
-/

open Filter MeasureTheory Set Bundle
open scoped ENNReal
noncomputable section

namespace Curvature.Green

open Hilbert.Sections

variable {M F : Type*} [TopologicalSpace M] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [MeasurableSpace M] [OpensMeasurableSpace M] {m : ℕ} (U : Frame F V m)
    {μ : Measure M} {p : ℝ≥0∞} {s t : ∀ x, V x}

/-- Section length is computed in the actual fibre. -/
def SectionMemLp (F : Type*) [TopologicalSpace (TotalSpace F V)] (s : ∀ x, V x)
    (p : ℝ≥0∞) (μ : Measure M) : Prop :=
  MeasurableSection F s ∧ MemLp (fun x => ‖s x‖) p μ

omit [OpensMeasurableSpace M] in
theorem section_size (s : ∀ x, V x) (p : ℝ≥0∞) (μ : Measure M) :
    eLpNorm (U.toCoords s) p μ = eLpNorm (fun x => ‖s x‖) p μ := by
  rw [← eLpNorm_norm]
  simp only [U.norm_toCoords]

include U in
theorem section_mem_iff :
    SectionMemLp F s p μ ↔ Measurable (U.toCoords s) ∧ eLpNorm (U.toCoords s) p μ < ⊤ := by
  rw [U.measurable_iff s |>.symm,section_size]
  refine ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,?_⟩⟩
  exact ⟨(U.measurable_norm h.1).aestronglyMeasurable,h.2⟩

omit [OpensMeasurableSpace M] in
theorem section_mem (hs : SectionMemLp F s p μ) : MemLp (U.toCoords s) p μ :=
  ⟨(U.measurable_toCoords hs.1).aestronglyMeasurable,(section_size U s p μ).trans_lt hs.2.2⟩

def sectionClass (hs : SectionMemLp F s p μ) : Lp (Model m) p μ :=
  (section_mem U hs).toLp _

omit [OpensMeasurableSpace M] in
theorem sectionClass_eq (hs : SectionMemLp F s p μ) (ht : SectionMemLp F t p μ) :
    sectionClass U hs = sectionClass U ht ↔ ∀ᵐ x ∂μ, s x = t x :=
  ((section_mem U hs).toLp_eq_toLp_iff (section_mem U ht)).trans U.toCoords_ae_iff

omit [OpensMeasurableSpace M] in
theorem sectionClass_norm (hs : SectionMemLp F s p μ) :
    ‖sectionClass U hs‖ = (eLpNorm (fun x => ‖s x‖) p μ).toReal := by
  rw [sectionClass,Lp.norm_toLp,section_size]

theorem sectionClass_surjective (q : Lp (Model m) p μ) :
    ∃ s : ∀ x, V x, ∃ hs : SectionMemLp F s p μ, sectionClass U hs = q := by
  have hm : SectionMemLp F (U.fromCoords q) p μ := by
    rw [section_mem_iff U,U.toCoords_fromCoords]
    exact ⟨(Lp.stronglyMeasurable q).measurable,(Lp.memLp q).2⟩
  refine ⟨_,hm,?_⟩
  apply Lp.ext
  exact ((section_mem U hm).coeFn_toLp).trans (by rw [U.toCoords_fromCoords])

end Curvature.Green
