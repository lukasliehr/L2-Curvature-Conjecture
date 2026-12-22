import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Bilinear products up to both ends of a closed interval

For `st:xb-038:bilinear-curves` use the continuous linear map
in each variable supplied by the quantitative bound.
-/

open Set

namespace Curvature

theorem bilinear_curves {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {a b M : ℝ} (hab : a < b)
    (B : E →ₗ[ℝ] F →ₗ[ℝ] G) (hB : ∀ x y, ‖B x y‖ ≤ M * ‖x‖ * ‖y‖)
    {u : ℝ → E} {v : ℝ → F} (hu : ContDiffOn ℝ 1 u (Icc a b))
    (hv : ContDiffOn ℝ 1 v (Icc a b)) :
    ContDiffOn ℝ 1 (fun t => B (u t) (v t)) (Icc a b) ∧
    ∀ t ∈ Icc a b, derivWithin (fun r => B (u r) (v r)) (Icc a b) t =
      B (derivWithin u (Icc a b) t) (v t) + B (u t) (derivWithin v (Icc a b) t) := by
  let L := B.mkContinuous₂ M hB
  refine ⟨(L.contDiff.comp_contDiffOn hu).clm_apply hv,fun t ht => ?_⟩
  have hd := L.hasFDerivAt.comp_hasDerivWithinAt t (hu.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  exact (hd.clm_apply (hv.differentiableOn one_ne_zero t ht).hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc hab t ht)

end Curvature
