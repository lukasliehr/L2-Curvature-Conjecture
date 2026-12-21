import Curvature.Graph.WeakCoordinates.First

/-!
# Weak Hessians under a smooth change of labels

Multiply each transported derivative column by the corresponding
coordinate of the differential of the label map. Differentiating
these coefficients gives exactly the second term of the Hessian.

See `st:fm030-1:weak-coordinates`.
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

def compSecond (P : OpenPartialHomeomorph X X) (A : X → X →L[ℝ] E)
    (H : X → X →L[ℝ] X →L[ℝ] E) (x : X) : X →L[ℝ] X →L[ℝ] E :=
  let L := fderiv ℝ P x
  ((ContinuousLinearMap.compL ℝ X X E).flip L).comp ((H (P x)).comp L) +
    ((ContinuousLinearMap.compL ℝ X X E) (A (P x))).comp (fderiv ℝ (fderiv ℝ P) x)

theorem compSecond_apply (x v w : X) :
    compSecond P A H x v w = H (P x) (fderiv ℝ P x v) (fderiv ℝ P x w) +
      A (P x) (fderiv ℝ (fderiv ℝ P) x v w) := rfl

theorem entry_deriv (hP : ContDiffOn ℝ ∞ P P.source) {x : X} (hx : x ∈ P.source)
    (i j : Fin 3) (v : X) :
    fderiv ℝ (entry P i j) x v = fderiv ℝ (fderiv ℝ P) x v (axis i) j := by
  let π := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j
  have hd := ((hP.fderiv_of_isOpen P.open_source (m := ∞) (by simp)).contDiffAt
    (P.open_source.mem_nhds hx)).differentiableAt (by simp)
  have he := π.hasFDerivAt.comp x (hd.hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (axis i) x))
  change fderiv ℝ (π ∘ (fun y => fderiv ℝ P y (axis i))) x v = _
  rw [he.fderiv]
  simp [π]

theorem WeakTwo.comp [CompleteSpace E] (h : WeakTwo (tgt P) p f A H) (hp : 2 ≤ p)
    (hP : ContDiffOn ℝ ∞ P P.source) (hi : ContDiffOn ℝ 1 P.symm P.target) :
    WeakTwo (src P) p (f ∘ P) (compFirst P A) (compSecond P A H) := by
  refine of_columns (h.toWeakOne.comp hp hP hi) fun j => ?_
  have hh (k : Fin 3) := ((h.column k).comp hp hP hi).mul (entry_smooth hP j k)
  refine (WeakOne.sum hh).congr (fun x _ => (compFirst_sum P A j x).symm) ?_
  intro x hx
  apply ContinuousLinearMap.ext
  intro v
  simp only [sum_apply,productFirst_apply,Function.comp_apply,compFirst_apply,
    ContinuousLinearMap.flip_apply,compSecond_apply,entry_deriv hP hx,Finset.sum_add_distrib]
  exact congrArg₂ (· + ·)
    (applied_sum (H (P x) (fderiv ℝ P x v)) (fderiv ℝ P x (axis j))).symm
    (applied_sum (A (P x)) (fderiv ℝ (fderiv ℝ P) x v (axis j))).symm

theorem WeakTwo.comp_classical [CompleteSpace E] (h : WeakTwo (tgt P) p f A H) (hp : 2 ≤ p)
    (hP : ContDiffOn ℝ ∞ P P.source) (hi : ContDiffOn ℝ 1 P.symm P.target)
    (hf : ContDiffOn ℝ 1 f P.target) :
    ContDiffOn ℝ 1 (f ∘ P) P.source ∧
      compFirst P A =ᵐ[volume.restrict P.source] fderiv ℝ (f ∘ P) := by
  have hc := hf.comp (hP.of_le (by simp)) P.mapsTo
  exact ⟨hc,(h.comp hp hP hi).toWeakOne.unique (.classical hc)⟩

end Curvature.Graph
