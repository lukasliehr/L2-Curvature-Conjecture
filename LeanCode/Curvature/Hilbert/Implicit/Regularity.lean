import Curvature.Hilbert.Implicit.FixedPoint
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Smoothness of the quantitative branch

Steps 2 and 3 of Theorem 6.16 (`st:hilbert-a:implicit-ball`). The
branch is obtained first on the fixed closed ball. Continuity takes its
graph into the neighbourhood of local uniqueness, including at a boundary
value. All derivative estimates are made back in the sum norm.
-/

open Filter Metric Set
open scoped ContDiff Topology NNReal

noncomputable section

namespace Curvature.Hilbert.ImplicitBall

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : Domain X Y → Z} {L : Y ≃L[ℝ] Z} {P : Set X} {c : Y} {R q : ℝ}
    {k : ℕ∞ω} {M : ℕ → ℝ} {x : X} {s : X → Y}

namespace Bounds

variable (h : Bounds F L P c R q k M)
include h

theorem lipschitz (hs : ∀ t ∈ P, s t ∈ closedBall c R ∧ F (pair t (s t)) = 0) :
    LipschitzOnWith (K L q * M 1).toNNReal s P := by
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact (h.stability ha hb (hs _ ha).1 (hs _ hb).1 (hs _ ha).2 (hs _ hb).2).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))

variable [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]

theorem regularity (hs : ∀ t ∈ P, s t ∈ closedBall c R ∧ F (pair t (s t)) = 0) (hx : x ∈ P) :
    ContDiffAt ℝ k s x ∧ fderiv ℝ s x = -((Dy F x (s x)).inverse.comp (Dx F x (s x))) := by
  let e := (WithLp.prodContinuousLinearEquiv 1 ℝ X Y).symm.toContinuousLinearMap
  let u := (x, s x)
  have hc : ContinuousAt s x :=
    (h.lipschitz hs).continuousOn.continuousAt (h.openP.mem_nhds hx)
  have hsmooth := h.smooth x hx (s x) (hs x hx).1
  have hf : ContDiffAt ℝ k (F ∘ e) u := hsmooth.comp u e.contDiff.contDiffAt
  have hd : fderiv ℝ (F ∘ e) u = (fderiv ℝ F (pair x (s x))).comp e :=
    (((hsmooth.differentiableAt h.order_ne).hasFDerivAt).comp u e.hasFDerivAt).fderiv
  have hy : (fderiv ℝ (F ∘ e) u).comp (ContinuousLinearMap.inr ℝ X Y) = Dy F x (s x) := by
    rw [hd]; rfl
  have hx' : (fderiv ℝ (F ∘ e) u).comp (ContinuousLinearMap.inl ℝ X Y) = Dx F x (s x) := by
    rw [hd]; rfl
  have hi : ((fderiv ℝ (F ∘ e) u).comp (ContinuousLinearMap.inr ℝ X Y)).IsInvertible := by
    rw [hy]
    exact (h.partial_inverse hx (hs _ hx).1).1
  have hg : Tendsto (fun t => (t, s t)) (𝓝 x) (𝓝 u) := continuousAt_id.prodMk_nhds hc
  have he : s =ᶠ[𝓝 x] hf.implicitFunction h.order_ne hi := by
    filter_upwards [h.openP.mem_nhds hx,
      hg.eventually (hf.eventually_apply_eq_iff_implicitFunction h.order_ne hi)] with t ht hu
    exact (hu.mp ((hs t ht).2.trans (hs x hx).2.symm)).symm
  refine ⟨(hf.contDiffAt_implicitFunction h.order_ne hi).congr_of_eventuallyEq he, ?_⟩
  have hb := ((hf.hasStrictFDerivAt_implicitFunction h.order_ne hi).hasFDerivAt.congr_of_eventuallyEq he).fderiv
  rw [hy, hx'] at hb
  exact hb

theorem first_bound (hs : ∀ t ∈ P, s t ∈ closedBall c R ∧ F (pair t (s t)) = 0)
    (hx : x ∈ P) : ‖fderiv ℝ s x‖ ≤ K L q * M 1 := by
  rw [(h.regularity hs hx).2, norm_neg]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (h.partial_inverse hx (hs x hx).1).2 (h.dx_le hx (hs x hx).1)
      (norm_nonneg _) h.K_nonneg)

end Bounds

end Curvature.Hilbert.ImplicitBall
