import Curvature.Parabolic.Continuation.Barrier.Calculus
import Curvature.Parabolic.Continuation.Sobolev
import Curvature.Parabolic.Graph.CoefficientMap.Jet
import Curvature.Parabolic.Composition.Jet

/-!
# Uniform bounds on a compact strip

Only order four is used to bound the height correction, slope
and second spatial partials on a compact time interval. No
estimate is assumed near a missing endpoint.
-/

open Filter Metric Set
open scoped ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.Uniqueness

open Graph (Plane Label slope hessian)
open Sobolev (axis Hs embeddingConstant)
open Barrier (partialAt slope_entry hessian_entry partial_smooth partial_sub)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {a b t : ℝ} {J I : Set ℝ} (p : Path J) (q : Path I)

theorem slice (ht : t ∈ J) : ContDiff ℝ 2 (fun y => p.remainder (t,y)) :=
  by
    rw [p.remainder_eq (by decide : 2 ≤ 4) ht]
    exact Hs.realRepresentative_contDiff (k := 2) (by norm_num) _

theorem difference_slope (hp : t ∈ J) (hq : t ∈ I) (y : Plane) :
    slope (fun z => p.remainder z - q.remainder z) (t,y) =
      slope p.remainder (t,y) - slope q.remainder (t,y) := by
  have hc := slice p hp
  have hd := slice q hq
  apply PiLp.ext
  intro i
  rw [PiLp.sub_apply,slope_entry hc,slope_entry hd,
    slope_entry (hc.sub hd)]
  exact congrFun (partial_sub (hc.differentiable (by simp)) (hd.differentiable (by simp)) i) y

theorem difference_hessian (hp : t ∈ J) (hq : t ∈ I) (y : Plane) (i j : Fin 2) :
    hessian (fun z => p.remainder z - q.remainder z) (t,y) i j =
      hessian p.remainder (t,y) i j - hessian q.remainder (t,y) i j := by
  have hc := slice p hp
  have hd := slice q hq
  rw [hessian_entry hc,hessian_entry hd,hessian_entry (hc.sub hd),
    partial_sub (hc.differentiable (by simp)) (hd.differentiable (by simp)),
    partial_sub ((partial_smooth hc j).differentiable one_ne_zero)
      ((partial_smooth hd j).differentiable one_ne_zero)]

theorem path_bounds (hab : a < b) (hp : Icc a b ⊆ J) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a b, ∀ y, |p.remainder (t,y)| ≤ B ∧
       ‖slope p.remainder (t,y)‖ ≤ B ∧ ∀ i j, |hessian p.remainder (t,y) i j| ≤ B := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (p.smooth 4 a b hab hp).continuousOn
  have hm := (norm_nonneg _).trans (hM a (left_mem_Icc.mpr hab.le))
  refine ⟨(embeddingConstant 2 2).toReal * M,mul_nonneg ENNReal.toReal_nonneg hm,?_⟩
  intro t ht y
  let u := p.order 4 t
  have hj : (2:ℝ)+1 ≤ ((4:ℕ):ℝ) := by norm_num
  have hd : (2:ℝ)+2 ≤ ((4:ℕ):ℝ) := by norm_num
  have hu : (fun x => p.remainder (t,x)) = rep u := p.remainder_eq (by decide : 2 ≤ 4) (hp ht)
  let z := rep (jetOf hj u) y
  have hz : ‖z‖ ≤ (embeddingConstant 2 2).toReal * M :=
    (Hs.realRepresentative_bound (by norm_num) _ y).trans
      (mul_le_mul_of_nonneg_left ((jetOf_bound hj u).trans (hM t ht)) ENNReal.toReal_nonneg)
  have hc := slice p (hp ht)
  have h₀ : z 0 = p.remainder (t,y) :=
    (jetOf_value (by norm_num) hj u y).1.trans (congrFun hu y).symm
  have h₁ : slope p.remainder (t,y) = Graph.Coefficient.direction (0,y,z) := by
    apply PiLp.ext
    intro i
    rw [slope_entry hc,hu,Graph.Coefficient.direction_apply]
    exact ((jetOf_value (by norm_num) hj u y).2 i).symm
  rw [← h₀,h₁]
  refine ⟨(PiLp.norm_apply_le z 0).trans hz,(Graph.Coefficient.direction_bound _).trans hz,?_⟩
  intro i j
  have he : hessian p.remainder (t,y) i j = rep (D2Of hd u) y (i,j) := by
    rw [hessian_entry hc,hu,D2Of_value (by norm_num)]
    rw [hu] at hc
    exact (GeometryBackground.mixed_second hc.contDiffAt (axis i) (axis j)).1
  rw [he]
  refine (PiLp.norm_apply_le (rep (D2Of hd u) y) (i,j)).trans ?_
  exact (Hs.realRepresentative_bound (by norm_num) _ y).trans
    (mul_le_mul_of_nonneg_left ((D2Of_bound hd u).trans (hM t ht)) ENNReal.toReal_nonneg)

end Curvature.Parabolic.Continuation.Uniqueness
