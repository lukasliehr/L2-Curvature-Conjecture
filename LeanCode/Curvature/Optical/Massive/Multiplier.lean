import Curvature.Optical.Massive.Multiplier.Sobolev
import Curvature.Optical.Massive.Multiplier.Time
import Curvature.Optical.Massive.Data.Slices

/-!
# Multipliers before time summation

Lemma 76.12 (`st:ff110-1:multiplier`). The universal constant
`cost` dominates both spatial bounds and the column sum. The
half-order products live in the original Sobolev spaces by
`real_product`, `complex_product` and `mixed_product`. The time
statements in `Multiplier.Time` preserve the chosen slice classes
and their completed-time measurability for both time modes.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.Multiplier

open Sharp (X Cutoff H hSize project kernelConstant realProject)
open Sharp.Euclidean (realSize)
open Sobolev (L2Class Gradient HasWeakGradient Complexified)
open Sobolev.Complexified (embed)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)

variable (C : Cutoff) {E : Type*} [NormedAddCommGroup E]

private theorem enlarge {b x : ℝ≥0∞} :
    ENNReal.ofReal (kernelConstant 1 ^ 2) * b * x ≤ ENNReal.ofReal cost * b * x :=
  mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal block_cost) _) _

section Complex
variable [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local instance : CompleteSpace E := FiniteDimensional.complete ℂ E

theorem complex_slice {m : X → ℂ} {g : X → Gradient 2 ℂ}
    (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume) (hw : HasWeakGradient ⊤ m g)
    {u v : L2Class 2 E} (he : ⇑v =ᵐ[volume] fun x => m x • u x) :
    hSize (1/2) (𝓕 v : L2Class 2 E) ≤
        ENNReal.ofReal cost * size m g * hSize (1/2) (𝓕 u : L2Class 2 E) ∧
    ∀ k, ‖project C k v‖ₑ ≤ ENNReal.ofReal cost * size m g *
      ∑' j, decay k j * ‖project C j u‖ₑ :=
  ⟨half_complex C hm hg hw he,fun k => (blocks_complex C hm hg hw he k).trans enlarge⟩

theorem real_complex_slice {m : X → ℝ} {g : X → Gradient 2 ℝ}
    (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume) (hw : HasWeakGradient ⊤ m g)
    {u v : L2Class 2 E} (he : ⇑v =ᵐ[volume] fun x => (m x : ℂ) • u x) :
    hSize (1/2) (𝓕 v : L2Class 2 E) ≤
        ENNReal.ofReal cost * size m g * hSize (1/2) (𝓕 u : L2Class 2 E) ∧
    ∀ k, ‖project C k v‖ₑ ≤ ENNReal.ofReal cost * size m g *
      ∑' j, decay k j * ‖project C j u‖ₑ :=
  ⟨half_real_complex C hm hg hw he,fun k =>
    (blocks_real_complex C hm hg hw he k).trans enlarge⟩

end Complex

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem real_slice {m : X → ℝ} {g : X → Gradient 2 ℝ}
    (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume) (hw : HasWeakGradient ⊤ m g)
    {u v : L2Class 2 E} (he : ⇑v =ᵐ[volume] fun x => m x • u x) :
    realSize (1/2) v ≤ ENNReal.ofReal cost * size m g * realSize (1/2) u ∧
    ∀ k, ‖realProject C k v‖ₑ ≤ ENNReal.ofReal cost * size m g *
      ∑' j, decay k j * ‖realProject C j u‖ₑ :=
  ⟨half_real C hm hg hw he,fun k => (blocks_real C hm hg hw he k).trans enlarge⟩

theorem mixed_slice {m : X → ℂ} {g : X → Gradient 2 ℂ}
    (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume) (hw : HasWeakGradient ⊤ m g)
    {u : L2Class 2 E} {v : L2Class 2 (Complexified E)}
    (he : ⇑v =ᵐ[volume] fun x => m x • embed (u x)) :
    hSize (1/2) (𝓕 v : L2Class 2 (Complexified E)) ≤
        ENNReal.ofReal cost * size m g * realSize (1/2) u ∧
    ∀ k, ‖project C k v‖ₑ ≤ ENNReal.ofReal cost * size m g *
      ∑' j, decay k j * ‖realProject C j u‖ₑ :=
  ⟨half_mixed C hm hg hw he,fun k => (blocks_mixed C hm hg hw he k).trans enlarge⟩

theorem Xq_real {s : ℝ} {q : Mode} {m : Time s × X → ℝ} {g : Time s → X → Gradient 2 ℝ}
    {f : Time s × X → E} {u : Time s → L2Class 2 E}
    (hmj : AEStronglyMeasurable m ((intervalMeasure s).prod volume))
    (hm : ∀ t, MemLp (fun x => m (t,x)) ⊤ volume)
    (hg : ∀ t, MemLp (g t) 2 volume)
    (hw : ∀ t, HasWeakGradient ⊤ (fun x => m (t,x)) (g t)) (hu : Admissible q f u) :
    Xq C q (fun z => m z • f z) ≤ ENNReal.ofReal cost * amplitude m g * Xq C q f := by
  obtain ⟨v,hv,_,_,hh⟩ := real_time C hmj hm hg hw hu
  rw [Xq_eq C hv,Xq_eq C hu]
  exact hh

end Real
end Curvature.Optical.Massive.Multiplier
