import Curvature.Sharp.Euclidean.Derivative
import Curvature.Sharp.Euclidean.Tuples
import Curvature.Sharp.Setting
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Bochner Sobolev slices

`st:fm025-2:bochner-sobolev`. For nonnegative order the map from the real
space `H^s` to L² is continuous and injective between Polish spaces, so it is
a measurable embedding. The L² slices of a jointly measurable list are
strongly measurable, hence so are its slices in `H^s`. An inadmissible slice
has the value zero.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Bochner.Slices

open Sharp (X slab)
open Sharp.Euclidean (realSize)
open Sobolev (L2Class Hs Complexified)
open Fourier.ProductL2 (slice)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {s T : ℝ}

section Embedding

private theorem target_separable (V : Type*) [NormedAddCommGroup V] [SeparableSpace V] :
    SeparableSpace (L2Class 2 V) := by
  letI : SeparableSpace (Lp ℝ 2 (volume : Measure X)) := (Fourier.separable_euclidean_L2 2 ℝ).1
  exact Fourier.ProductL2.separable volume V

variable (E) in
omit [FiniteDimensional ℝ E] in
private theorem space_separable (s : ℝ) : SeparableSpace (Hs s 2 (Complexified E)) := by
  letI : ProperSpace (Complexified E) := FiniteDimensional.proper ℂ (Complexified E)
  letI := target_separable (Complexified E)
  let L := (Hs.store s 2 (Complexified E)).symm
  exact L.surjective.denseRange.separableSpace L.continuous

variable (E) in
omit [FiniteDimensional ℝ E] in
theorem real_separable (s : ℝ) : SecondCountableTopology (Hs.realSpace s 2 E) := by
  letI := space_separable E s
  letI : SecondCountableTopology (Hs s 2 (Complexified E)) :=
    UniformSpace.secondCountable_of_separable _
  infer_instance

/-- The inclusion of the real space `H^s` in L² is a measurable embedding. -/
theorem embedding (hs : 0 ≤ s) :
    @MeasurableEmbedding _ _ (borel (Hs.realSpace s 2 E)) (borel (L2Class 2 E))
      (Hs.realPhysical hs) := by
  letI := real_separable E s
  letI : MeasurableSpace (Hs.realSpace s 2 E) := borel _
  letI : BorelSpace (Hs.realSpace s 2 E) := ⟨rfl⟩
  letI : MeasurableSpace (L2Class 2 E) := borel _
  letI : BorelSpace (L2Class 2 E) := ⟨rfl⟩
  exact (Hs.realPhysical hs).continuous.measurableEmbedding (Hs.realPhysical_injective hs)

/-- Strong measurability in L² of values in `H^s` gives strong measurability in `H^s`. -/
theorem lift_measurable {α : Type*} [MeasurableSpace α] {μ : Measure α} (hs : 0 ≤ s)
    {f : α → Hs.realSpace s 2 E}
    (hf : AEStronglyMeasurable (fun t => Hs.realPhysical hs (f t)) μ) :
    AEStronglyMeasurable f μ := by
  letI := real_separable E s
  letI : MeasurableSpace (Hs.realSpace s 2 E) := borel _
  letI : BorelSpace (Hs.realSpace s 2 E) := ⟨rfl⟩
  letI : MeasurableSpace (L2Class 2 E) := borel _
  letI : BorelSpace (L2Class 2 E) := ⟨rfl⟩
  exact ((embedding hs).aemeasurable_comp_iff.mp hf.aemeasurable).aestronglyMeasurable

end Embedding

/-- The plane function represents an element of the real space `H^s`. -/
def InSpace (hs : 0 ≤ s) (f : X → E) : Prop :=
  ∃ w : Hs.realSpace s 2 E, ⇑(Hs.realPhysical hs w) =ᵐ[volume] f

open scoped Classical in
/-- The slice in `H^s`, with the value zero on inadmissible slices. -/
def sobolevSlice (hs : 0 ≤ s) (u : ℝ × X → E) (t : ℝ) : Hs.realSpace s 2 E :=
  if h : InSpace hs (fun x => u (t,x)) then h.choose else 0

variable {hs : 0 ≤ s} {u : ℝ × X → E} {t : ℝ}

theorem slice_represents (h : InSpace hs fun x => u (t,x)) :
    ⇑(Hs.realPhysical hs (sobolevSlice hs u t)) =ᵐ[volume] fun x => u (t,x) := by
  rw [sobolevSlice,dif_pos h]
  exact h.choose_spec

theorem slice_outside (h : ¬InSpace hs fun x => u (t,x)) : sobolevSlice hs u t = 0 := dif_neg h

theorem slice_unique {w : Hs.realSpace s 2 E}
    (h : ⇑(Hs.realPhysical hs w) =ᵐ[volume] fun x => u (t,x)) : sobolevSlice hs u t = w :=
  Hs.realPhysical_injective hs (Lp.ext ((slice_represents ⟨w,h⟩).trans h.symm))

/-- On an admissible slice the extended norm of the L² class is the norm in `H^s`. -/
theorem slice_size (h : InSpace hs fun x => u (t,x)) :
    Hs.realPhysical hs (sobolevSlice hs u t) = slice volume u t ∧
      realSize s (slice volume u t) = ‖sobolevSlice hs u t‖ₑ := by
  have he : Hs.realPhysical hs (sobolevSlice hs u t) = slice volume u t :=
    (Fourier.ProductL2.slice_of_ae (slice_represents h).symm).symm
  exact ⟨he,by rw [← he,Sharp.Euclidean.realSize_physical]⟩

theorem slices_measurable (hu : AEStronglyMeasurable u (slab T)) :
    AEStronglyMeasurable (slice volume u) (Sharp.time T) := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  letI : SeparableSpace (Lp ℝ 2 (volume : Measure X)) := (Fourier.separable_euclidean_L2 2 ℝ).1
  exact (Fourier.ProductL2.stronglyMeasurable_slice volume
    hu.stronglyMeasurable_mk).aestronglyMeasurable.congr
      (Sharp.Euclidean.slice_congr hu.ae_eq_mk).symm

/-- `st:fm025-2:bochner-sobolev`. The slices are strongly measurable in `H^s`. With a finite
square integral they form an element of `L²(I;H^s)`, whose squared norm is this integral. -/
theorem bochner_sobolev (hs : 0 ≤ s) (hu : AEStronglyMeasurable u (slab T))
    (h : ∀ᵐ t ∂Sharp.time T, InSpace hs fun x => u (t,x)) :
    (∀ᵐ t ∂Sharp.time T,
      ⇑(Hs.realPhysical hs (sobolevSlice hs u t)) =ᵐ[volume] fun x => u (t,x)) ∧
    AEStronglyMeasurable (sobolevSlice hs u) (Sharp.time T) ∧
    (∫⁻ t, ‖sobolevSlice hs u t‖ₑ ^ 2 ∂Sharp.time T < ⊤ →
      ∃ hm : MemLp (sobolevSlice hs u) 2 (Sharp.time T),
        ‖hm.toLp _‖ₑ ^ 2 = ∫⁻ t, ‖sobolevSlice hs u t‖ₑ ^ 2 ∂Sharp.time T) := by
  have hm : AEStronglyMeasurable (sobolevSlice hs u) (Sharp.time T) :=
    lift_measurable hs ((slices_measurable hu).congr (h.mono fun t ht => (slice_size ht).1.symm))
  refine ⟨h.mono fun _ => slice_represents,hm,fun hf => ?_⟩
  rw [← Fourier.ProductL2.slice_square] at hf
  have hf' : eLpNorm (sobolevSlice hs u) 2 (Sharp.time T) < ⊤ :=
    lt_top_iff_ne_top.mpr fun he => by simp [he] at hf
  refine ⟨⟨hm,hf'⟩,?_⟩
  rw [Lp.enorm_toLp,Fourier.ProductL2.slice_square]

/-- Measurability of the extended norm `t ↦ ‖u(t)‖` in `H^s`. -/
theorem size_measurable (hs : 0 ≤ s) (hu : AEStronglyMeasurable u (slab T))
    (h : ∀ᵐ t ∂Sharp.time T, InSpace hs fun x => u (t,x)) :
    AEMeasurable (fun t => realSize s (slice volume u t)) (Sharp.time T) :=
  (bochner_sobolev hs hu h).2.1.enorm.congr (h.mono fun _ ht => (slice_size ht).2.symm)

end Curvature.Bochner.Slices
