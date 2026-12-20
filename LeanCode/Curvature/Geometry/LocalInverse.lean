import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
# Smooth inverses on open chart domains

Part 2, Lemma 10.5 (`st:xb-010:smooth-local-inverse`). Our maps are total representatives
of maps on the indicated open sets. In particular there is no regularity requirement outside
the open domain. Both inverse identities, openness, and the total inverse function are
packaged in an `OpenPartialHomeomorph`.
-/

open Set
open scoped ContDiff

namespace Curvature

variable {𝕂 : Type*} [RCLike 𝕂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]
  {O : Set E} {a : E} {k : ℕ∞ω}

/-- `f` is represented locally near `a` by a diffeomorphism between open sets.
Its source stays in the prescribed chart domain `O`. -/
def HasSmoothLocalInverse (𝕂 : Type*) [RCLike 𝕂] [NormedSpace 𝕂 E] [NormedSpace 𝕂 F]
    (k : ℕ∞ω) (f : E → F) (O : Set E) (a : E) : Prop :=
  ∃ e : OpenPartialHomeomorph E F, ⇑e = f ∧ a ∈ e.source ∧ e.source ⊆ O ∧
    ContDiffOn 𝕂 k e e.source ∧ ContDiffOn 𝕂 k e.symm e.target

/-- Lemma 10.5. The same inverse is smooth at every point of the open target.
The derivative need only be known to be invertible at `a`. -/
theorem smoothLocalInverse [CompleteSpace E] {f : E → F} (hO : IsOpen O) (ha : a ∈ O)
    (hf : ContDiffOn 𝕂 k f O) (hk : 1 ≤ k) {L : E ≃L[𝕂] F}
    (hL : fderiv 𝕂 f a = (L : E →L[𝕂] F)) : HasSmoothLocalInverse 𝕂 k f O a := by
  let W := O ∩ fderiv 𝕂 f ⁻¹' range ((↑) : (E ≃L[𝕂] F) → E →L[𝕂] F)
  have hW : IsOpen W :=
    (hf.continuousOn_fderiv_of_isOpen hO hk).isOpen_inter_preimage hO
      ContinuousLinearEquiv.isOpen
  have haW : a ∈ W := ⟨ha, L, hL.symm⟩
  have hk' : k ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hk
  have hfa := hf.contDiffAt (hO.mem_nhds ha)
  have hfa' : HasFDerivAt f (L : E →L[𝕂] F) a :=
    hL ▸ (hfa.differentiableAt hk').hasFDerivAt
  let P := hfa.toOpenPartialHomeomorph f hfa' hk'
  let e := P.restrOpen W hW
  have he : ⇑e = f := rfl
  have hs : e.source ⊆ W := inter_subset_right
  have hsO : e.source ⊆ O := hs.trans inter_subset_left
  refine ⟨e, he, ⟨hfa.mem_toOpenPartialHomeomorph_source hfa' hk', haW⟩, hsO,
    hf.mono hsO, ?_⟩
  apply e.open_target.contDiffOn_iff.mpr
  intro y hy
  have hx := e.map_target hy
  have hfx : ContDiffAt 𝕂 k e (e.symm y) := hf.contDiffAt (hO.mem_nhds (hsO hx))
  obtain ⟨L', hL'⟩ := (hs hx).2
  apply e.contDiffAt_symm (f₀' := L') hy _ hfx
  rw [hL']
  exact (hfx.differentiableAt hk').hasFDerivAt

/-- Finite-dimensional chart criterion of Lemma 10.5. This includes dimension zero. -/
theorem smoothLocalInverse_of_injective [FiniteDimensional 𝕂 E] {f : E → E}
    (hO : IsOpen O) (ha : a ∈ O) (hf : ContDiffOn 𝕂 k f O) (hk : 1 ≤ k)
    (hinj : Function.Injective (fderiv 𝕂 f a)) : HasSmoothLocalInverse 𝕂 k f O a := by
  letI := FiniteDimensional.complete 𝕂 E
  let L := LinearEquiv.ofInjectiveEndo (fderiv 𝕂 f a).toLinearMap hinj
  exact smoothLocalInverse hO ha hf hk (L := L.toContinuousLinearEquiv) rfl

/-- An invertible linear differential suffices in finite-dimensional charts. -/
theorem smoothLocalInverse_of_linearEquiv [FiniteDimensional 𝕂 E] {f : E → F}
    (hO : IsOpen O) (ha : a ∈ O) (hf : ContDiffOn 𝕂 k f O) (hk : 1 ≤ k)
    {L : E ≃ₗ[𝕂] F} (hL : (fderiv 𝕂 f a).toLinearMap = L.toLinearMap) :
    HasSmoothLocalInverse 𝕂 k f O a := by
  letI := FiniteDimensional.complete 𝕂 E
  letI : FiniteDimensional 𝕂 F := L.finiteDimensional
  apply smoothLocalInverse hO ha hf hk (L := L.toContinuousLinearEquiv)
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun hL x

/-- Determinant criterion of Lemma 10.5. -/
theorem smoothLocalInverse_of_det_ne_zero [FiniteDimensional 𝕂 E] {f : E → E}
    (hO : IsOpen O) (ha : a ∈ O) (hf : ContDiffOn 𝕂 k f O) (hk : 1 ≤ k)
    (hdet : (fderiv 𝕂 f a).det ≠ 0) : HasSmoothLocalInverse 𝕂 k f O a := by
  letI := FiniteDimensional.complete 𝕂 E
  apply smoothLocalInverse hO ha hf hk
    (L := (fderiv 𝕂 f a).toContinuousLinearEquivOfDetNeZero hdet)
  simp

end Curvature
