import Curvature.Parabolic.Graph.Reduction
import Curvature.Parabolic.Coefficients.Forcing
import Curvature.Parabolic.Graph.PathForce

/-!
# Smooth dependence of the nonlinear forcing

The family uses one exterior disk for joint smoothness. Since
the exterior constant is zero, the resulting substitution agrees
with the one based at the shifted disk of the original radius.
Only the latter enters the quantitative estimates.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Graph.Reduction.Family
open Sobolev (Domain Hs)
open Energy (μ Times realZero realEquation Square)
open Coefficients (lap trace5 Q path5 lift6 applyTime embedTime matrixH scalarH Packed)
open Sobolev.Product (H4)
open SmoothGraph (Curve join joinL clock)
local notation "rep" => Hs.realRepresentative
attribute [local instance 2000] HeatInverse.normedZero
set_option synthInstance.maxSize 1536
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 720000


variable {d : ℕ} (F : Family d)
abbrev Param (d : ℕ) := Domain d × Plane
abbrev Correction := ↥(realZero F.T_pos 4 2)

abbrev correctionNorm {T : ℝ} (hT : 0 < T) : NormedSpace ℝ (realZero hT 4 2) :=
  HeatInverse.normedZero hT (realLower (by norm_num : (4:ℝ) ≤ 4+1) 2 ℝ)
    (realLower (by norm_num : (4:ℝ)+1 ≤ 4+2) 2 ℝ)

attribute [local instance 2500] correctionNorm

variable {T : ℝ} (hT : 0 < T)

abbrev pathAt := @PathForce.pathAt (Param d) ↥(realZero hT 4 2) _ (correctionNorm hT) T F.trace (path5 (hT := hT))

theorem pathAt_smooth :
    ContDiffOn ℝ ∞ (fun z : Param d × ↥(realZero hT 4 2) => F.pathAt hT z.1 z.2) (F.P ×ˢ univ) :=
  @PathForce.pathAt_smooth (Param d) ↥(realZero hT 4 2) _ _ _ (correctionNorm hT) T F.trace (path5 (hT := hT)) F.P F.trace_smooth

abbrev coeffPath := @PathForce.coeffPath (Param d) ↥(realZero hT 4 2) _ _ (correctionNorm hT) T F.trace (path5 (hT := hT)) F.subst

abbrev force := @PathForce.force (Param d) ↥(realZero hT 4 2) _ _ (correctionNorm hT) T hT F.trace (path5 (hT := hT)) (lift6 (hT := hT)) F.subst

theorem force_smooth :
    ContDiffOn ℝ ∞ (fun z : Param d × ↥(realZero hT 4 2) => F.force hT z.1 z.2) (F.P ×ˢ univ) :=
  @PathForce.force_smooth (Param d) ↥(realZero hT 4 2) _ _ _ (correctionNorm hT) T hT F.trace (path5 (hT := hT)) (lift6 (hT := hT))
    F.subst F.P F.open_P F.trace_smooth F.subst_smooth

theorem subst_eq {p : Param d} (hp : p ∈ F.P) (t : ℝ) (q : H4 Composition.Z) :
    F.subst ((p,t),q) = (F.data_at hp).subst t q := by
  apply Hs.realPhysical_injective (by norm_num)
  apply Lp.ext
  exact ((Hs.realRepresentative_ae (by norm_num) _ _).symm.trans
    (.of_forall fun x => (F.subst_apply hp t q x).trans
      ((F.data_at hp).subst_apply t q x).symm)).trans
        (Hs.realRepresentative_ae (by norm_num) _ _)

private theorem pair_at {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (v : E → H 6)
    (A : Y →L[ℝ] Curve T (H 5)) (G : (E × ℝ) × H4 Composition.Z → H4 Packed)
    {P : Set E} (hG : ContDiffOn ℝ ∞ G ((P ×ˢ univ) ×ˢ univ))
    (p : E) (hp : p ∈ P) (w : Y) (t : Times T) :
    PathForce.coeffPath v A G p w t = G ((p,t.val),Q (trace5 (v p) + A w t)) :=
  SmoothGraph.lift_apply hG.continuousOn (u := PathForce.inputPath v A p w)
    (fun _ => ⟨⟨hp,mem_univ _⟩,mem_univ _⟩) t

theorem coeffPath_eq {p : Param d} (hp : p ∈ F.P) (w : ↥(realZero hT 4 2)) :
    F.coeffPath hT p w = (F.data_at hp).pairPath (F.trace p) w := by
  refine ContinuousMap.ext fun t => ?_
  have he := @pair_at T (Param d) ↥(realZero hT 4 2) _ _ _ (correctionNorm hT)
    F.trace (path5 (hT := hT)) F.subst F.P F.subst_smooth p hp w t
  exact he.trans ((F.subst_eq hp t (Q (trace5 (F.trace p) + path5 (hT := hT) w t))).trans
    ((F.data_at hp).pairPath_apply (F.trace p) w t).symm)

theorem force_eq {p : Param d} (hp : p ∈ F.P) (w : ↥(realZero hT 4 2)) :
    F.force hT p w = (F.data_at hp).forcing (F.trace p) w := by
  let H := fun c : Curve T (H4 Packed) =>
    Lp.const 2 (μ T) (lap (F.trace p)) +
      applyTime hT principal (matrixH.compLeftContinuous ℝ (Times T) c)
        (Lp.const 2 (μ T) (F.trace p) + lift6 (hT := hT) w) +
      embedTime hT (scalarH.compLeftContinuous ℝ (Times T) c)
  exact congrArg H (F.coeffPath_eq hT hp w)

theorem force_ae {p : Param d} (hp : p ∈ F.P) (w : ↥(realZero hT 4 2)) :
    ∀ᵐ s ∂μ T, ∀ hs : s ∈ Icc 0 T,
      let c := F.subst ((p,s),Q (trace5 (F.trace p) + path5 (hT := hT) w ⟨s,hs⟩))
      F.force hT p w s = lap (F.trace p) + principal (matrixH c)
        (F.trace p + lift6 (hT := hT) w s) + scalarH c := by
  filter_upwards [(F.data_at hp).forcing_ae (F.trace p) w] with s h hs
  have he := F.subst_eq hp s (Q (trace5 (F.trace p) + path5 (hT := hT) w ⟨s,hs⟩))
  exact (congrArg (fun u : Square T (H 4) => u s) (F.force_eq hT hp w)).trans
    ((h hs).trans (congrArg (fun c => lap (F.trace p) + principal (matrixH c)
      (F.trace p + lift6 (hT := hT) w s) + scalarH c) he.symm))

end Curvature.Parabolic.Graph.Reduction.Family
