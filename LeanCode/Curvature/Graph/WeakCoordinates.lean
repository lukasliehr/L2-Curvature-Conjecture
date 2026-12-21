import Curvature.Graph.WeakCoordinates.Multi

/-!
# Weak Hessians under smooth changes of coordinates

`st:fm030-1:weak-coordinates` (part06.tex, lines 625–729).
The multi-index and ordered-derivative formulations are equivalent.
In particular, for both exponents 2 and 4, the formulas identify
the chosen weak derivatives almost everywhere on the open source.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Graph
open Sobolev
open Green (LocalLp)


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} {Ω : Opens X} {f g : X → E}
    {A : X → X →L[ℝ] E} {H : X → X →L[ℝ] X →L[ℝ] E}
    {P : OpenPartialHomeomorph X X} {η : X → ℝ} {K : Set X}
open Mixed
open Weighted (derivative coordinateDirections_unit)

def assemble (v : Fin 3 → E) : X →L[ℝ] E :=
  ∑ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (v i)

@[simp] theorem assemble_axis (v : Fin 3 → E) (j : Fin 3) : assemble v (axis j) = v j := by
  simp [assemble,axis,sum_apply,ite_smul]

def first (Ω : Opens X) (f : X → E) (x : X) : X →L[ℝ] E :=
  assemble fun i => derivative Ω (unitIndex i) f x

def second (Ω : Opens X) (f : X → E) (x : X) : X →L[ℝ] X →L[ℝ] E :=
  assemble fun i => assemble fun j => derivative Ω (unitIndex i + unitIndex j) f x

@[simp] theorem first_axis (i : Fin 3) (x : X) :
    first Ω f x (axis i) = derivative Ω (unitIndex i) f x := assemble_axis _ _

@[simp] theorem second_axis (i j : Fin 3) (x : X) :
    second Ω f x (axis i) (axis j) = derivative Ω (unitIndex i + unitIndex j) f x := by
  simp [second]

variable [CompleteSpace E]

theorem LocalW2.weakTwo (h : LocalW2 Ω p f) :
    WeakTwo Ω p f (first Ω f) (second Ω f) := by
  have h₀ := h.slot (α := 0) (by simp)
  have h₁ (i : Fin 3) := h.slot (α := unitIndex i) (by simp)
  have h₂ (i j : Fin 3) := h.slot (α := unitIndex i + unitIndex j) (by simp)
  refine ⟨⟨by simpa only [Weighted.derivative_zero] using h₀.1,fun i => ?_,fun i => ?_⟩,
    fun i j => ?_,fun i j => ?_⟩
  · simpa only [first_axis] using (h₁ i).1
  · simpa only [first_axis,HasWeakPartial,coordinateDirections_unit] using (h₁ i).2
  · simpa only [second_axis] using (h₂ i j).1
  · simp only [second_axis]
    exact HasWeakDeriv.perm (h₂ i j).2 (second_directions i j)

theorem localW2_iff : LocalW2 Ω p f ↔ ∃ A H, WeakTwo Ω p f A H :=
  ⟨fun h => ⟨_,_,h.weakTwo⟩,fun ⟨_,_,h⟩ => h.localW2⟩

theorem WeakTwo.representatives (h : WeakTwo Ω p f A H) :
    first Ω f =ᵐ[volume.restrict (Ω : Set X)] A ∧
    Graph.second Ω f =ᵐ[volume.restrict (Ω : Set X)] H :=
  ⟨h.localW2.weakTwo.toWeakOne.unique h.toWeakOne,h.localW2.weakTwo.unique h⟩

theorem LocalW2.mul (h : LocalW2 Ω p f) (hη : ContDiffOn ℝ ∞ η Ω) :
    LocalW2 Ω p (fun x => η x • f x) ∧
    first Ω (fun x => η x • f x) =ᵐ[volume.restrict (Ω : Set X)]
      productFirst η f (first Ω f) ∧
    second Ω (fun x => η x • f x) =ᵐ[volume.restrict (Ω : Set X)]
      productSecond η f (first Ω f) (second Ω f) := by
  have hv := h.weakTwo.mul hη
  exact ⟨hv.localW2,hv.representatives⟩

theorem LocalW2.comp (h : LocalW2 (tgt P) p f) (hp : 2 ≤ p)
    (hP : ContDiffOn ℝ ∞ P P.source) (hi : ContDiffOn ℝ 1 P.symm P.target) :
    LocalW2 (src P) p (f ∘ P) ∧
    first (src P) (f ∘ P) =ᵐ[volume.restrict P.source] compFirst P (first (tgt P) f) ∧
    second (src P) (f ∘ P) =ᵐ[volume.restrict P.source]
      compSecond P (first (tgt P) f) (second (tgt P) f) := by
  have hv := h.weakTwo.comp hp hP hi
  exact ⟨hv.localW2,hv.representatives⟩

theorem LocalW2.comp_classical (h : LocalW2 (tgt P) p f) (hp : 2 ≤ p)
    (hP : ContDiffOn ℝ ∞ P P.source) (hi : ContDiffOn ℝ 1 P.symm P.target)
    (hf : ContDiffOn ℝ 1 f P.target) :
    ContDiffOn ℝ 1 (f ∘ P) P.source ∧
    first (src P) (f ∘ P) =ᵐ[volume.restrict P.source] fderiv ℝ (f ∘ P) := by
  obtain ⟨hc,he⟩ := h.weakTwo.comp_classical hp hP hi hf
  exact ⟨hc,(h.comp hp hP hi).2.1.trans he⟩

end Curvature.Graph
