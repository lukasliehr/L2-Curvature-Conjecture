import Curvature.Optical.Massive.Arrays.Time.Bulk
import Curvature.Optical.Massive.Arrays.Time.Map
import Curvature.Optical.Massive.Data.Slices

/-!
# Bulk bounds on jointly measurable list representatives

For `st:ff110-1:arrays` evaluate X₂ on the original joint functions.
The completed-time block maps agree almost everywhere with the maps
on any other choices of admissible spatial classes. Real-linear maps
on complex spaces are covered by restriction of scalars and
`complexX_eq_realX`.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal NNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.Arrays

open Sharp (X Cutoff realProject project)
open Sobolev (L2Class Gradient HasWeakGradient)
open Heat.Parameter (Time completed)
open Hodge (intervalMeasure)
open Fourier.ProductL2 (slice)

variable {s : ℝ} {M : ℝ≥0∞}
    {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ V] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {f : Time s × X → V} {m : Time s × X → ℝ} {g : Time s → X → Gradient 2 ℝ}
    (C : Cutoff) (D : V →L[ℝ] W)
    (hmj : AEStronglyMeasurable m ((intervalMeasure s).prod volume))
    (hm : ∀ t, MemLp (fun x => m (t,x)) ⊤ volume)
    (hf : AEStronglyMeasurable f ((intervalMeasure s).prod volume))
    (hv : ∀ᵐ t ∂intervalMeasure s, MemLp (fun x => f (t,x)) 2 volume)

include hmj hm hf hv

theorem bulk_map_measurable (j : ℕ) :
    StronglyMeasurable[completed s] (fun t => realProject C j (slice volume f t)) ∧
    StronglyMeasurable[completed s] (fun t =>
      realProject C j (slice volume (fun z => m z • f z) t)) ∧
    StronglyMeasurable[completed s] (fun t =>
      realProject C j (slice volume (fun z => D (m z • f z)) t)) := by
  have hu := Admissible.of_two hf hv
  have hp := hu.multiply_real hmj hm
  exact ⟨hu.real_project C j,hp.canonical.real_project C j,(hp.map D).canonical.real_project C j⟩

theorem bulk_map_Xq (hg : ∀ t, MemLp (g t) 2 volume)
    (hw : ∀ t, HasWeakGradient ⊤ (fun x => m (t,x)) (g t))
    (hM : ∀ t, Multiplier.size (fun x => m (t,x)) (g t) ≤ M) :
    Xq C .two (fun z => D (m z • f z)) ≤
      ENNReal.ofReal Multiplier.cost * ‖D‖ₑ * M * Xq C .two f := by
  have hu := Admissible.of_two hf hv
  obtain ⟨h,_,hb⟩ := bulk_map C D hmj hm hg hw hM hu
  rw [Xq_eq C h,Xq_eq C hu]
  exact hb

omit hmj hm hf hv in
theorem project_physical {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {a : ℝ} (ha : 0 ≤ a) (j : ℕ) (u : Sharp.H a E) :
    project C j (Sobolev.Hs.physical ha u) = Sharp.block C j u := by
  rw [← Sharp.block_l2]
  exact Sharp.block_congr C j ((Sharp.frequency_l2 _).trans (Sobolev.Hs.fourier_physical ha u))

omit hmj hm hf hv in
theorem realProject_physical {a : ℝ} (ha : 0 ≤ a) (j : ℕ) (u : Sobolev.Hs.realSpace a 2 V) :
    realProject C j (Sobolev.Hs.realPhysical ha u) = Sharp.realBlock C j u := by
  apply Sobolev.embedL2_injective
  rw [Sharp.embed_realProject,Sobolev.Hs.embedL2_realPhysical,Sharp.embed_realBlock,
    project_physical]

omit hmj hm hf hv in
/-- The positive-order bound in the joint representative notation. -/
theorem real_bulk_Xq {a : ℝ} (ha : 0 < a) {v : Time s → Sobolev.Hs.realSpace a 2 V}
    (h : StronglyMeasurable[completed s] v)
    (hu : Admissible .two f (fun t => Sobolev.Hs.realPhysical ha.le (v t))) :
    Xq C .two f ≤ ENNReal.ofReal (bulkCost a) * eLpNorm v 2 (intervalMeasure s) := by
  rw [Xq_eq C hu]
  simp only [realX,realProject_physical]
  exact (real_bulk C ha h).2

end Curvature.Optical.Massive.Arrays
