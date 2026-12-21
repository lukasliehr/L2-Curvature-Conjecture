import Curvature.Geometry.DifferentialBianchi.Mixed
import Curvature.Geometry.InverseMetric

/-!
# Lowering the curvature derivative

The covariant curvature jet of `sc:geometry:bianchi` is obtained by
lowering the output of the curvature derivative with the metric.
Pair exchange and both skew symmetries remain valid in the last four slots.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {U : Set E} {x : E}

def curvatureD (g : E → Form E) (x u v w z t : E) : ℝ :=
  curvatureJet g 1 x ![u,v,w,z,t]

def formD (g T : E → Form E) (x u v w : E) : ℝ :=
  covDeriv (christoffel g) (covTwo (E := E) ∘ T) x ![u,v,w]

theorem formD_apply {T : E → Form E} (ht : DifferentiableAt ℝ T x) (g : E → Form E)
    (u v w : E) :
    formD g T x u v w = fderiv ℝ T x u v w -
      (T x (christoffel g x u v) w + T x v (christoffel g x u w)) := by
  rw [formD, covDeriv_apply, ((covTwo (E := E)).hasFDerivAt.comp x ht.hasFDerivAt).fderiv,
    Fin.sum_univ_two]
  rfl

theorem formD_symm {T : E → Form E} (hU : IsOpen U) (hx : x ∈ U) (ht : DifferentiableAt ℝ T x)
    (hs : ∀ y ∈ U, ∀ v w, T y v w = T y w v) (g : E → Form E) (u v w : E) :
    formD g T x u v w = formD g T x u w v := by
  have he := hasFDerivAt_unique_on (hU.uniqueDiffOn _ hx) hx
    (hasFDerivAt_eval (hasFDerivAt_eval ht.hasFDerivAt v) w)
    (hasFDerivAt_eval (hasFDerivAt_eval ht.hasFDerivAt w) v)
    (fun _ hy => hs _ hy v w)
  have he' : fderiv ℝ T x u v w = fderiv ℝ T x u w v := DFunLike.congr_fun he u
  rw [formD_apply ht,formD_apply ht,he',hs _ hx (christoffel g x u v), hs _ hx v,add_comm]

namespace IsMetricOn
variable [CompleteSpace E] (hg : IsMetricOn g U) (hx : x ∈ U)

include hg hx

theorem curvatureD_apply (u v w z t : E) :
    let Γ := christoffel g x u
    curvatureD g x u v w z t = fderiv ℝ (fun y => curvatureValue g y v w z t) x u -
      ((curvatureValue g x (Γ v) w z t + curvatureValue g x v (Γ w) z t) +
        (curvatureValue g x v w (Γ z) t + curvatureValue g x v w z (Γ t))) := by
  have hd := ((hg.smooth_curvature.contDiffAt
    (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have he : fderiv ℝ (fun y => curvatureValue g y v w z t) x u =
      fderiv ℝ (curvature g) x u ![v,w,z,t] :=
    DFunLike.congr_fun (hd.continuousMultilinear_apply_const ![v,w,z,t]).fderiv u
  dsimp only
  rw [he,curvatureD,curvatureJet,covJet_succ,covJet_zero,covDeriv_apply,Fin.sum_univ_four]
  rw [add_assoc (_ + _)]
  rfl

theorem lower_curvatureD (u v w z t : E) :
    curvatureD g x u v w z t = g x (curvatureOpDerivative g x u v w t) z := by
  have hd := ((hg.smooth.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt
  have hR := ((contDiffOn_curvatureOp hg.isOpen hg.smooth_christoffel).contDiffAt
    (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hr := hasFDerivAt_eval (hasFDerivAt_eval (hasFDerivAt_eval hR.hasFDerivAt v) w) t
  have he : fderiv ℝ (fun y => curvatureValue g y v w z t) x u =
      g x (fderiv ℝ (curvatureOp (christoffel g)) x u v w t) z +
        fderiv ℝ g x u (curvatureOp (christoffel g) x v w t) z :=
    DFunLike.congr_fun (hasFDerivAt_eval (hd.clm_apply hr) z).fderiv u
  rw [hg.curvatureD_apply hx,he,hg.compatible hx]
  simp only [curvatureValue,curvatureOpDerivative,add_apply,sub_apply,
    ContinuousLinearMap.comp_apply,map_add,map_sub]
  abel

theorem second_bianchi (u v w z t : E) :
    curvatureD g x u v w z t + curvatureD g x v w u z t + curvatureD g x w u v z t = 0 := by
  have h := DFunLike.congr_fun (hg.second_bianchi_endomorphism hx u v w) t
  rw [hg.lower_curvatureD hx,hg.lower_curvatureD hx,hg.lower_curvatureD hx]
  simp only [add_apply,zero_apply] at h
  rw [← add_apply,← add_apply,← map_add,← map_add,h,map_zero,zero_apply]

theorem curvatureD_swap_first (u v w z t : E) :
    curvatureD g x u v w z t = -curvatureD g x u w v z t := by
  have he : (fun y => curvatureValue g y v w z t) = -(fun y => curvatureValue g y w v z t) :=
    funext fun _ => curvatureValue_swap_first _ _ _ _ _ _
  rw [hg.curvatureD_apply hx,hg.curvatureD_apply hx,he,fderiv_neg,neg_apply]
  rw [curvatureValue_swap_first g x (christoffel g x u v) w,
    curvatureValue_swap_first g x v (christoffel g x u w),
    curvatureValue_swap_first g x v w,curvatureValue_swap_first g x v w]
  abel

theorem curvatureD_exchange (u v w z t : E) :
    curvatureD g x u v w z t = curvatureD g x u z t v w := by
  have he : (fun y => curvatureValue g y v w z t) =ᶠ[𝓝 x]
      (fun y => curvatureValue g y z t v w) :=
    (hg.isOpen.eventually_mem hx).mono fun _ hy => hg.pair_symmetry hy _ _ _ _
  rw [hg.curvatureD_apply hx,hg.curvatureD_apply hx,he.fderiv_eq,
    hg.pair_symmetry hx (christoffel g x u v) w, hg.pair_symmetry hx v (christoffel g x u w),
    hg.pair_symmetry hx v w, hg.pair_symmetry hx v w]
  abel

theorem curvatureD_swap_last (u v w z t : E) :
    curvatureD g x u v w z t = -curvatureD g x u v w t z := by
  rw [hg.curvatureD_exchange hx,hg.curvatureD_swap_first hx,hg.curvatureD_exchange hx u t z]

end IsMetricOn
end Curvature.Chart
