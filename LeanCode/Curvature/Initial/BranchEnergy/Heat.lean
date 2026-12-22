import Curvature.Initial.BranchEnergy.Path

/-!
# Reduction to a zero-data heat equation
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.BranchEnergy
open PlanarHeat (I measure l2 mem)
open Sobolev (Hs)
open ForcedStrip.Norms (Horizontal)
open Parabolic (laplace)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 480000

abbrev negHalf : Strong →L[ℂ] Horizontal base := down base (by norm_num [base])
abbrev regular : Strong →L[ℂ] Horizontal (base+2) := down (base+2) (by norm_num [base])

namespace Path
variable {r : ℝ} (p q g : Path r)

def residual (t : ℝ) := negHalf (p.dt t) - Δ (p.val t)

theorem heat (hr : -2 < r) (ht : r ≤ 2) (hz : p.val (-2) = 0) :
    p.Z ≤ 12 * l2 r p.residual := by
  let i := Hs.lower (d := 2) (E := ℂ) (by linarith : base ≤ base+1)
  let j := Hs.lower (d := 2) (E := ℂ) (by linarith : base+1 ≤ base+2)
  let u := regular ∘ p.val
  let v := negHalf ∘ p.dt
  have hd (t) (h : t ∈ I r) : HasDerivWithinAt (i ∘ j ∘ u) (v t) (I r) t := by
    have he : i ∘ j ∘ u = negHalf ∘ p.val := by
      funext s
      simp only [i,j,u,Function.comp_apply,regular,down,Hs.lower_trans]
    rw [he]
    exact (negHalf.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (p.has t h)
  have hu : ContinuousOn u (I r) := regular.continuous.comp_continuousOn p.cont
  have hv : ContinuousOn v (I r) := negHalf.continuous.comp_continuousOn p.jet
  have he := PlanarHeat.estimate (Parabolic.HeatInverse.complexModel base 2)
    hr ht hu hv (by simp [u,hz]) hd
  have ht' : p.top (1/2) ≤ PlanarHeat.sup r (j ∘ u) := by
    refine sup_le hr.le fun t h => le_trans ?_
      (le_sup (j.continuous.comp_continuousOn hu) h)
    simp only [Function.comp_apply,j,u,regular,down,Hs.lower_trans]
    exact down_le _ _ (by norm_num [base]) _
  have hb : p.bulk 1 ≤ l2 r u :=
    l2_le hu fun t _ => down_le _ _ (by norm_num [base]) _
  have h₁ : l2 r (fun t => v t + (-laplace base 2 ℂ) (u t)) = l2 r p.residual := by
    apply congrArg (l2 r)
    funext t
    rw [residual,sub_eq_add_neg,neg_apply]
    rfl
  rw [h₁] at he
  refine le_trans ?_ he
  change p.top (1/2) + l2 r v + p.bulk 1 ≤ PlanarHeat.sup r (j ∘ u) + (l2 r u + l2 r v)
  linarith only [ht',hb]

theorem residual_bound (hr : -2 ≤ r)
    (h : ∀ t ∈ I r, p.residual t = negHalf (q.val t) + negHalf (g.val t) - negHalf (q.dt t)) :
    l2 r p.residual ≤ q.Z + g.bulk (-1/2) := by
  have hq := q.low_cont (-1/2)
  have hg := g.low_cont (-1/2)
  have he : l2 r p.residual ≤ l2 r ((negHalf ∘ q.val) + (negHalf ∘ g.val)) + q.rate (-1/2) := by
    refine l2_pair (hq.add hg) (q.low_jet (-1/2)) fun t ht => ?_
    rw [h t ht]
    exact norm_sub_le ..
  have ha : l2 r ((negHalf ∘ q.val) + (negHalf ∘ g.val)) ≤ q.bulk (-1/2) + g.bulk (-1/2) :=
    l2_pair hq hg fun _ _ => norm_add_le ..
  have hb : q.bulk (-1/2) ≤ q.bulk 1 :=
    l2_le (q.low_cont 1) fun _ _ => down_le _ _ (by norm_num) _
  unfold Z
  linarith only [he,ha,hb,q.top_nonneg hr (1/2)]

theorem reduction (hr : -2 < r) (ht : r ≤ 2)
    (hp : p.val (-2) = 0) (hq : q.val (-2) = 0)
    (h : ∀ t ∈ I r, p.residual t = negHalf (q.val t) - Δ (q.val t) + negHalf (g.val t)) :
    p.Z ≤ 13 * (q.Z + g.bulk (-1/2)) := by
  have hz : (p.sub q).val (-2) = 0 := by simp [sub,hp,hq]
  have he := (p.sub q).residual_bound q g hr.le (by
    intro t ht
    have hh := h t ht
    simp only [residual,sub,map_sub] at hh ⊢
    rw [show negHalf (p.dt t) = _ from sub_eq_iff_eq_add.mp hh]
    abel)
  linarith only [p.Z_split q hr.le,(p.sub q).heat hr ht hz,he,g.bulk_nonneg (-1/2)]

end Path
end Curvature.Initial.BranchEnergy
