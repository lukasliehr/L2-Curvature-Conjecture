import Curvature.Optical.Bootstrap.Blocks.Continuity.Form

/-!
# Strong continuity of the moving resolvent

For `st:fd112-2:blocks`, read the real form solution on the common H¹
space. Estimate its distance to any fixed solution by the dual norm
of the residual in the current leaf. No differentiability in time of
the solution, or uniform norm continuity of the form, is required.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.MovingForm

open Sharp.Frame (Leaf ListSpace multiply orderOne)
open scoped Sharp.Frame.Leaf
open Heat.Parameter (Joint Lists S op solution solution_value variational)
open Sobolev (Hs)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {I : Type*} [TopologicalSpace I] {K : ℝ} {r : ℕ} (P : Leaf K)

def rhs (u : Lists r) : Dual r :=
  (innerSL ℝ (multiply P.density_mem u)).comp (Hs.realPhysical zero_le_one)

theorem weighted_pair (u v : Lists r) :
    ⟪(P.read r).symm v,(P.read r).symm u⟫_ℝ = ⟪multiply P.density_mem u,v⟫_ℝ := by
  rw [real_inner_comm]
  refine (ContinuousLinearMap.adjoint_inner_left (P.read r).symm.toContinuousLinearMap
    v ((P.read r).symm u)).symm.trans ?_
  rw [P.unread_adjoint,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

theorem fixed_pair (u : Lists r) (v : Domain r) :
    ⟪((P.bundle r).realForm P.P).iota ((P.read₁ r).symm v),(S P r).symm u⟫_ℝ = rhs P u v := by
  have he := (P.include₁_apply r ((P.read₁ r).symm v)).symm.trans
    (congrArg (P.realIso r) (P.unread₁_apply r v))
  refine (congrArg (fun w => ⟪w,(S P r).symm u⟫_ℝ) he).trans ?_
  exact ((P.realIso r).inner_map_map ((P.read r).symm (Hs.realPhysical zero_le_one v))
    ((P.read r).symm u)).trans (weighted_pair P _ _)

def solve (u : Lists r) : Domain r :=
  P.read₁ r (solution ((P.bundle r).realForm P.P) ((S P r).symm u))

theorem solve_value (u : Lists r) :
    Hs.realPhysical zero_le_one (solve P u) = op P r Heat.coord u := by
  refine (P.read₁_apply r _).trans ?_
  exact congrArg (S P r) (solution_value ((P.bundle r).realForm P.P) ((S P r).symm u))

private theorem pull_eq {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (T : E ≃L[ℝ] V) (w : E) (v : V) :
    pull T (T w) v = ⟪T.symm v,w⟫_ℝ := by
  rw [pull_apply,T.symm_apply_apply,real_inner_comm]

theorem solve_equation (u : Lists r) : form P r (solve P u) = rhs P u := by
  apply ContinuousLinearMap.ext
  intro v
  refine (pull_eq (P.read₁ r) (solution ((P.bundle r).realForm P.P) ((S P r).symm u)) v).trans ?_
  exact (variational ((P.bundle r).realForm P.P) ((S P r).symm u)
    ((P.read₁ r).symm v)).trans (fixed_pair P u v)

theorem residual (u : Lists r) (v : Domain r) :
    ‖solve P u - v‖ ≤ orderOne K r ^ 2 * ‖rhs P u - form P r v‖ := by
  have he := coercive P (solve P u - v)
  rwa [map_sub,solve_equation] at he

variable {L : I → Leaf K} (h : Joint (K := fun _ => K) (M := fun _ => ENNReal.ofReal K) L)
    {u : I → Lists r} (hu : Continuous u)

private theorem continuous_residual {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    (z : I → V) (A : I → V → W) (d : I → W) (C : ℝ)
    (hc : ∀ v, Continuous (fun s => A s v)) (hd : Continuous d)
    (he : ∀ t, A t (z t) = d t)
    (hb : ∀ t v, ‖z t - v‖ ≤ C * ‖d t - A t v‖) : Continuous z := by
  refine continuous_of_bound (u := z) (B := fun t s => C * ‖d s - A s (z t)‖)
    (fun t => (hd.sub (hc (z t))).norm.const_mul C) ?_ (fun _ s => hb s _)
  intro t
  rw [he,sub_self,norm_zero,mul_zero]

include h hu

theorem rhs_path : Continuous (fun t => rhs (L t) (u t)) :=
  ((innerSL ℝ).continuous.comp (density_path h hu)).clm_comp continuous_const

theorem solve_path : Continuous (fun t => solve (L t) (u t)) :=
  continuous_residual (fun t => solve (L t) (u t)) (fun s => form (L s) r)
    (fun t => rhs (L t) (u t)) (orderOne K r ^ 2)
    (form_path h) (rhs_path h hu) (fun t => solve_equation (L t) (u t))
    (fun t => residual (L t) (u t))

theorem resolvent : Continuous (fun t => op (L t) r Heat.coord (u t)) := by
  simp_rw [← solve_value]
  exact (Hs.realPhysical zero_le_one).continuous.comp (solve_path h hu)

end Curvature.Optical.Massive.MovingForm
