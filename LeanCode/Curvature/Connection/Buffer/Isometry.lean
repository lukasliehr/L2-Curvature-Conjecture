import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-!
# Detecting smoothness in a closed linear subspace

For Lemma 39.7 a smooth map into the ambient product of supremum
spaces, taking values in the closed jet subspace, is smooth in the
subspace norm. A derivative stays in the subspace by passage to the
limit in the directional difference quotients.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Connection.Buffer

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F}

theorem differentiable_lift (L : F →ₗᵢ[ℝ] G) (h : Differentiable ℝ (L ∘ f)) :
    Differentiable ℝ f := by
  intro x
  let D := fderiv ℝ (L ∘ f) x
  have hd : HasFDerivAt (L ∘ f) D x := (h x).hasFDerivAt
  have hp (v) : D v ∈ LinearMap.range L.toLinearMap := by
    have hc : IsClosed (Set.range L) := L.isometry.isClosedEmbedding.isClosed_range
    refine hc.mem_of_tendsto (hd.hasLineDerivAt v).tendsto_slope_zero
      (Eventually.of_forall fun t => ?_)
    exact ⟨t⁻¹ • (f (x + t • v) - f x),by simp⟩
  let D' := L.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (D.codRestrict _ hp)
  have he (v) : L (D' v) = D v :=
    congrArg Subtype.val (L.equivRange.apply_symm_apply (D.codRestrict _ hp v))
  refine ⟨D',?_⟩
  rw [hasFDerivAt_iff_tendsto] at hd ⊢
  refine hd.congr' (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← L.norm_map (f y - f x - D' (y-x)),map_sub L,map_sub L,he]
  rfl

universe u v w

private theorem finite_lift {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {F : Type (max u v)} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {G : Type (max u w)} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} (L : F →ₗᵢ[ℝ] G) (h : ContDiff ℝ k (L ∘ f)) :
    ContDiff ℝ k f := by
  induction k generalizing F G with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero] at h ⊢
    exact L.isometry.isEmbedding.continuous_iff.mpr h
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv] at h ⊢
    have hd := differentiable_lift L h.1
    refine ⟨hd,by simp,ih (L.postcomp : (E →L[ℝ] F) →ₗᵢ[ℝ] (E →L[ℝ] G)) ?_⟩
    have he : fderiv ℝ (L ∘ f) =
        (L.postcomp : (E →L[ℝ] F) →ₗᵢ[ℝ] (E →L[ℝ] G)) ∘ fderiv ℝ f :=
      funext fun x => (L.toContinuousLinearMap.hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv
    rw [← he]
    exact h.2.2

theorem smooth_lift (L : F →ₗᵢ[ℝ] G) (h : ContDiff ℝ ∞ (L ∘ f)) :
    ContDiff ℝ ∞ f := by
  rw [contDiff_infty_iff_fderiv] at h ⊢
  have hd := differentiable_lift L h.1
  refine ⟨hd,contDiff_infty.mpr fun k => finite_lift k
    (L.postcomp : (E →L[ℝ] F) →ₗᵢ[ℝ] (E →L[ℝ] G)) ?_⟩
  have he : fderiv ℝ (L ∘ f) =
      (L.postcomp : (E →L[ℝ] F) →ₗᵢ[ℝ] (E →L[ℝ] G)) ∘ fderiv ℝ f :=
    funext fun x => (L.toContinuousLinearMap.hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv
  rw [← he]
  exact contDiff_infty.mp h.2 k

end Curvature.Connection.Buffer
