import Curvature.Parabolic.Graph.Result

/-!
# A common geometric restart time

Proposition 20.19 (`sc:parabolic:geometric-reduction`). The construction
uses one duration for the whole family. In particular a constant family
over the zero-dimensional parameter space gives the individual assertion.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Graph.Reduction
open Sobolev (Domain Hs axis MultiIndex)
open Energy (μ Times realZero realEquation Square)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 6144
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 210000
attribute [local instance 2000] HeatInverse.normedZero

theorem split_trace (g h : RicciCoordinates.Mat 2) :
    (∑ i, h i i) + (∑ i, ∑ j, (g⁻¹ - 1) i j * h i j) = Graph.trace g h := by
  simp only [Graph.trace,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib,Matrix.one_apply,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  ring

namespace Family
variable {d : ℕ} (F : Family d)

theorem slope_value_at {l : Domain d} (hl : l ∈ F.Λ) (t : Times F.T) (y : Plane) :
    slope (F.height l) (t.val,y) = WithLp.toLp 2
      (fun i => fderiv ℝ (rep (F.lifted l t)) y (axis i)) :=
  PiLp.ext (F.spatial_value hl t y)

theorem equation_value {l : Domain d} (hl : l ∈ F.Λ) (t : Times F.T) (y : Plane) :
    1 + F.result.timeValue 1 (l,t.val,y) = rhs (F.g l) (F.k l) (F.height l) (t.val,y) := by
  rw [F.rate hl t y,Primitive.formula_zero F F.orbit hl t (u := F.lifted l t) rfl]
  simp_rw [← F.hessian_value hl t y,← F.slope_value_at hl t y]
  rw [leading,split_trace,lower,rhs,metric,source,Φ]
  have he : F.height l (t.val,y) = F.c + t.val + rep (F.lifted l t) y :=
    congrFun (F.slice hl t) y
  rw [he]
  dsimp only
  ring

theorem equation {l : Domain d} (hl : l ∈ F.Λ)
    {t : ℝ} (ht : t ∈ Icc 0 F.T) (y : Plane) :
    HasDerivWithinAt (fun s => F.height l (s,y))
      (rhs (F.g l) (F.k l) (F.height l) (t,y)) (Icc 0 F.T) t := by
  have he := (F.result.time_jet hl y).derivative 0 (by simp) t ht
  rw [← F.equation_value hl ⟨t,ht⟩ y]
  exact ((hasDerivAt_id' t).hasDerivWithinAt.const_add F.c).add he

theorem smooth_path {l : Domain d} (hl : l ∈ F.Λ) (j : ℕ) :
    ContDiffOn ℝ ∞ (F.result.sectionAt 0 j l) (Icc 0 F.T) :=
  (Time.contDiffOn_iff_jet (r := ⊤) (uniqueDiffOn_Icc F.T_pos)).mpr
    ⟨_,F.result.section_jet j hl⟩

theorem restart :
    0 < F.T ∧ F.T ≤ 1 ∧
    (∀ l ∈ F.Λ, ContDiffOn ℝ ∞ (F.height l) (strip (Icc 0 F.T)) ∧
      (∀ j, ContDiffOn ℝ ∞ (F.result.sectionAt 0 j l) (Icc 0 F.T)) ∧
      (∀ y, F.height l (0,y) = F.c + rep (F.v 6 l) y) ∧
      ∀ t ∈ Icc 0 F.T, ∀ y, HasDerivWithinAt (fun s => F.height l (s,y))
        (rhs (F.g l) (F.k l) (F.height l) (t,y)) (Icc 0 F.T) t) ∧
    (∀ j, ContDiffOn ℝ ∞ (F.result.V 0 j) F.Λ) ∧
    ContDiffOn ℝ ∞ F.result.value (Pointwise.strip 0 F.T F.Λ) ∧
    ∀ K, IsCompact K → K ⊆ F.Λ →
      ∀ {m : ℕ} (e : Fin m → Pointwise.Point (Domain d)) (α : MultiIndex m),
      ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ Pointwise.strip 0 F.T K,
        ‖Mixed.derivsWithin e α F.result.value (Pointwise.strip 0 F.T F.Λ) z‖ ≤ B :=
  ⟨F.T_pos,F.T_le,fun _ hl => ⟨F.height_smooth hl,F.smooth_path hl,F.initial hl,
    fun _ ht => F.equation hl ht⟩,F.result.smooth 0,F.result.joint,
    fun _ hk hs _ e α => (F.result.mixed hk hs e α).2⟩

end Family
end Curvature.Parabolic.Graph.Reduction
