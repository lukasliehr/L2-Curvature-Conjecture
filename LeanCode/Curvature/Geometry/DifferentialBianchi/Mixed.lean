import Curvature.Geometry.Bianchi

/-!
# Second Bianchi identity for the curvature endomorphism

For `sc:geometry:bianchi`, differentiate the curvature operator in
constant coordinate directions. The connection acts both on its
endomorphism indices and on its two curvature directions.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {U : Set E} {x : E}

/-- The first direction is the new derivative slot. The two curvature
directions follow, with the acted-upon vector supplied to the result. -/
def curvatureOpDerivative (g : E → Form E) (x u v w : E) : Lin E E :=
  let Γ := christoffel g
  let R := curvatureOp Γ
  fderiv ℝ R x u v w + (Γ x u).comp (R x v w) - (R x v w).comp (Γ x u) -
    R x (Γ x u v) w - R x v (Γ x u w)

theorem curvatureOp_swap (Γ : E → Lin E (Lin E E)) (x u v w : E) :
    curvatureOp Γ x u v w = -curvatureOp Γ x v u w := by
  rw [curvatureOp_apply, curvatureOp_apply, neg_sub]

namespace IsMetricOn
variable [CompleteSpace E] (hg : IsMetricOn g U) (hx : x ∈ U)

include hg hx

private theorem derivative_curvatureOp (u v w t : E) :
    let Γ := christoffel g
    let d := fderiv ℝ Γ
    fderiv ℝ (curvatureOp Γ) x u v w t =
      fderiv ℝ d x u v w t + (Γ x v (d x u w t) + d x u v (Γ x w t)) -
      (fderiv ℝ d x u w v t + (Γ x w (d x u v t) + d x u w (Γ x v t))) := by
  have hc := (hg.smooth_christoffel.contDiffAt (hg.isOpen.mem_nhds hx))
  have hd := (hc.differentiableAt (by simp)).hasFDerivAt
  have hdd := ((hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hR := ((contDiffOn_curvatureOp hg.isOpen hg.smooth_christoffel).contDiffAt
    (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hl := hasFDerivAt_eval (hasFDerivAt_eval (hasFDerivAt_eval hR.hasFDerivAt v) w) t
  have H (a b : E) := (hasFDerivAt_eval (hasFDerivAt_eval (hasFDerivAt_eval hdd a) b) t).add
    ((hasFDerivAt_eval hd a).clm_apply (hasFDerivAt_eval (hasFDerivAt_eval hd b) t))
  have he := hasFDerivAt_unique_on (hg.isOpen.uniqueDiffOn _ hx) hx hl
    ((H v w).sub (H w v)) (fun _ _ => rfl)
  exact DFunLike.congr_fun he u

private theorem second_bianchi_main (u v w t : E) :
    let Γ := christoffel g
    let R := curvatureOp Γ
    let B := fun a b c => fderiv ℝ R x a b c t + Γ x a (R x b c t) - R x b c (Γ x a t)
    B u v w + B v w u + B w u v = 0 := by
  have hsym (a b c : E) : fderiv ℝ (fderiv ℝ (christoffel g)) x a b c t =
      fderiv ℝ (fderiv ℝ (christoffel g)) x b a c t := by
    have hh := (hg.smooth_christoffel.contDiffAt (hg.isOpen.mem_nhds hx)).isSymmSndFDerivAt
      (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) a b
    exact DFunLike.congr_fun (DFunLike.congr_fun hh c) t
  dsimp only
  rw [hg.derivative_curvatureOp hx u v w t, hg.derivative_curvatureOp hx v w u t,
    hg.derivative_curvatureOp hx w u v t, hsym u v w, hsym u w v, hsym v w u]
  simp only [curvatureOp_apply,map_add,map_sub]
  abel

theorem second_bianchi_endomorphism (u v w : E) :
    curvatureOpDerivative g x u v w + curvatureOpDerivative g x v w u +
      curvatureOpDerivative g x w u v = 0 := by
  ext t
  let Γ := christoffel g
  have hm := hg.second_bianchi_main hx u v w t
  dsimp only at hm
  simp only [curvatureOpDerivative,add_apply,sub_apply,ContinuousLinearMap.comp_apply,zero_apply]
  rw [hg.christoffel_symm hx w u,hg.christoffel_symm hx v u,hg.christoffel_symm hx w v,
    curvatureOp_swap Γ x v (Γ x u w) t,curvatureOp_swap Γ x w (Γ x u v) t,
    curvatureOp_swap Γ x u (Γ x v w) t]
  unfold Γ
  abel_nf at hm ⊢
  exact hm

end IsMetricOn
end Curvature.Chart
