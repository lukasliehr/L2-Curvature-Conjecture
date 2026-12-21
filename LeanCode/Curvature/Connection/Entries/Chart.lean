import Curvature.Geometry.Connection

/-!
# Tangential and normal parts of the derivative along an immersion

For `st:connection:entries` (b)–(c). The equality of the pullback with
the induced metric and orthogonality hold on the allowed side only.
In particular the immersion can have a boundary in its own chart and
can meet a boundary of the ambient manifold.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

open Chart
namespace Immersion

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {h : E → Form E} {G : F → Form F} {T : F → F}
    {U S : Set E} {V : Set F} {x : E}

/-- Difference of the two second derivatives of the inclusion. -/
def defect (f : E → F) (h : E → Form E) (G : F → Form F) (x u v : E) :=
  fderiv ℝ (fderiv ℝ f) x u v + christoffel G (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) -
    fderiv ℝ f x (christoffel h x u v)

structure At (f : E → F) (h : E → Form E) (G : F → Form F)
    (T : F → F) (U S : Set E) (V : Set F) (x : E) : Prop where
  source : IsMetricOn h U
  target : IsMetricOn G V
  src : x ∈ U
  tgt : f x ∈ V
  side : x ∈ S
  unique : UniqueDiffWithinAt ℝ S x
  smooth : ContDiffAt ℝ ∞ f x
  normal : DifferentiableAt ℝ T (f x)
  metric : ∀ y ∈ S, ∀ u v, h y u v = G (f y) (fderiv ℝ f y u) (fderiv ℝ f y v)
  ortho : ∀ y ∈ S, ∀ u, G (f y) (T (f y)) (fderiv ℝ f y u) = 0

namespace At
variable (P : At f h G T U S V x)

include P

theorem second (u v : E) :
    fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ f) x v u :=
  P.smooth.isSymmSndFDerivAt (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) u v

theorem symm (u v : E) : defect f h G x u v = defect f h G x v u := by
  rw [defect, defect, P.second u v, P.source.christoffel_symm P.src,
    P.target.christoffel_symm P.tgt]

theorem df : DifferentiableAt ℝ f x :=
  P.smooth.differentiableAt (by simp)

theorem ddf : DifferentiableAt ℝ (fderiv ℝ f) x :=
  (P.smooth.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)

theorem dg : DifferentiableAt ℝ G (f x) :=
  (P.target.smooth.contDiffAt (P.target.isOpen.mem_nhds P.tgt)).differentiableAt (by simp)

/-- Only tangent tests are needed for the connection of the induced metric. -/
theorem tangent (u v w : E) :
    G (f x) (defect f h G x u v) (fderiv ℝ f x w) = 0 := by
  have dh := ((P.source.smooth.contDiffAt
    (P.source.isOpen.mem_nhds P.src)).differentiableAt (by simp)).hasFDerivAt
  have H (a b c : E) : fderiv ℝ h x a b c =
      G (f x) (fderiv ℝ f x b) (fderiv ℝ (fderiv ℝ f) x a c) +
      (G (f x) (fderiv ℝ (fderiv ℝ f) x a b) (fderiv ℝ f x c) +
        fderiv ℝ G (f x) (fderiv ℝ f x a) (fderiv ℝ f x b) (fderiv ℝ f x c)) := by
    have hl := hasFDerivAt_eval (hasFDerivAt_eval dh b) c
    have hr := ((P.dg.hasFDerivAt.comp x P.df.hasFDerivAt).clm_apply
      (hasFDerivAt_eval P.ddf.hasFDerivAt b)).clm_apply
      (hasFDerivAt_eval P.ddf.hasFDerivAt c)
    exact DFunLike.congr_fun (hasFDerivAt_unique_on P.unique P.side hl hr
      (fun y hy => P.metric y hy b c)) a
  rw [defect, map_sub, sub_apply, map_add, add_apply, ← P.metric x P.side,
    P.source.christoffel_lower P.src, P.target.christoffel_lower P.tgt,
    H, H, H, P.second v u, P.second w u, P.second w v,
    P.target.symm _ P.tgt (fderiv ℝ f x v) (fderiv ℝ (fderiv ℝ f) x u w)]
  ring

theorem transverse (u v : E) :
    G (f x) (defect f h G x u v) (T (f x)) =
      - G (f x) (fderiv ℝ T (f x) (fderiv ℝ f x u) +
        christoffel G (f x) (fderiv ℝ f x u) (T (f x))) (fderiv ℝ f x v) := by
  have hd := ((P.dg.hasFDerivAt.comp x P.df.hasFDerivAt).clm_apply
    (P.normal.hasFDerivAt.comp x P.df.hasFDerivAt)).clm_apply
    (hasFDerivAt_eval P.ddf.hasFDerivAt v)
  have he := hasFDerivAt_unique_on P.unique P.side hd (hasFDerivAt_const (0:ℝ) x)
    (fun y hy => P.ortho y hy v)
  have hv := DFunLike.congr_fun he u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, add_apply,
    zero_apply, Function.comp_apply, P.target.compatible P.tgt] at hv
  rw [P.target.symm (f x) P.tgt, defect, map_sub, map_add, P.ortho _ P.side,
    sub_zero, map_add, add_apply]
  linarith only [hv]

end At
end Immersion
end Curvature.Connection
