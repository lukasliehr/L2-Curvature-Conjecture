import Curvature.Parabolic.Graph.Corrections.Shift

/-!
# The translated primitive on the selected solution
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Graph.Reduction.Family
open Sobolev (Domain Hs)
open Energy (μ Times realZero realEquation Square)
open Coefficients (lap trace5 Q path5 lift6 CH)
open SmoothGraph (Curve)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 6144
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 480000
attribute [local instance 2500] correctionNorm
attribute [local instance 2000] HeatInverse.normedZero

variable {d : ℕ} (F : Family d)

def U (p : Param d) : Curve F.T (H 4) :=
  (realLower (by norm_num : (4:ℝ) ≤ 5) 2 ℝ).compLeftContinuous ℝ (Times F.T)
    (F.pathAt F.T_pos p (F.correction p))

private theorem along_smooth {E Y Z X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (M : Z →L[ℝ] X) (v : E → Y → Z) (u : E → Y) {P : Set E}
    (h : ContDiffOn ℝ ∞ (fun z : E × Y => v z.1 z.2) (P ×ˢ univ)) (hu : ContDiffOn ℝ ∞ u P) :
    ContDiffOn ℝ ∞ (fun p => M (v p (u p))) P :=
  M.contDiff.comp_contDiffOn
    (h.comp (contDiffOn_id.prodMk hu) fun _ hp => ⟨hp,mem_univ _⟩)

set_option maxHeartbeats 920000 in
private theorem smooth_along {T : ℝ} (hT : 0 < T) (ht : T ≤ 1) (w : Param d → realZero hT 4 2)
    (hw : Solve.Solution (hT := hT) (s := 4) (d := 2) ht F.P (F.force hT) w) :
    ContDiffOn ℝ ∞ (fun p => (realLower (by norm_num : (4:ℝ) ≤ 5) 2 ℝ).compLeftContinuous
      ℝ (Times T) (F.pathAt hT p (w p))) F.P :=
  @along_smooth (Param d) ↥(realZero hT 4 2) (Curve T (H 5)) (Curve T (H 4))
    _ _ _ (correctionNorm hT) _ _ _ _
    ((realLower (by norm_num : (4:ℝ) ≤ 5) 2 ℝ).compLeftContinuous ℝ (Times T))
    (F.pathAt hT) w F.P (F.pathAt_smooth hT) hw.smooth

theorem U_smooth : ContDiffOn ℝ ∞ F.U F.P :=
  F.smooth_along F.T_pos F.T_le F.correction F.solved

theorem U_value (p : Param d) (t : Times F.T) :
    rep (F.U p t) = rep (F.pathAt F.T_pos p (F.correction p) t) :=
  realLower_value (by norm_num) _ _

theorem translated : SmoothGraph.Translated F.Λ F.U := by
  intro p hp t y
  let w := F.correction (p.1,0)
  let g := fun v : H 6 => fun u : F.Correction => trace5 v + path5 (hT := F.T_pos) u t
  have he := (congrArg₂ g (F.trace_shift p) (F.shifted hp).symm).trans
    (Translate.trace_shift p.2 (F.trace (p.1,0)) w t)
  exact (congrFun (F.U_value p t) y).trans
    ((congrArg (fun z : H 5 => rep z y) he).trans
      ((Translation.value (by norm_num) p.2 _ y).trans
        (congrFun (F.U_value (p.1,0) t) (y+p.2)).symm))

theorem orbit : SmoothGraph.Spatial.Orbit F.Λ F.U :=
  SmoothGraph.Spatial.orbit_of_values F.U_smooth F.translated

theorem primitive :
    SmoothGraph.Primitive F.T_pos F.Λ F.U (Primitive.formula F.subst) :=
  Primitive.of_equation F.subst F.isOpen F.orbit F.trace F.correction
    (fun p => (F.force F.T_pos) p (F.correction p)) (fun _ _ _ => rfl)
    (fun _ hp => F.solved.equation hp) (fun _ hp => F.force_ae F.T_pos hp _)

end Curvature.Parabolic.Graph.Reduction.Family
