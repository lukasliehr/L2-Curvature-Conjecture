import Curvature.Initial.Propagation.History
import Curvature.Initial.Continuity.Continue.Estimate

/-!
# Excluding every finite maximal endpoint through time two

The available improvements persist up to every time strictly below
the endpoint. Each such time belongs to the prefix ending at its
maximum with minus one. This includes the affine part of the graph.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Propagation
open Parabolic
open Parabolic.Graph (Field Label Plane slope strip)
open Continuity (times box Incoming Prefix low high Bootstrap a)
open Parabolic.Continuation.Threshold (ε)
open Local (rotate)

variable {e C D CL CG : ℝ} {S : WithTop ℝ} {g k : Field} {Q : RicciCoordinates.Mat 3}

theorem point_slope (g : Field) (f dt : Label → ℝ) (w : Label) :
    ‖slope f w‖ ≤ SpatialBounds.pointError g f dt w := by
  refine le_trans (le_add_of_nonneg_left (show 0 ≤
    |RicciCoordinates.form (g (Graph.Φ f w)) (Graph.normal g f w) (Sobolev.axis (2:Fin 3)) - 1| +
    (∑ i : Fin 2, |RicciCoordinates.form (g (Graph.Φ f w)) (Graph.normal g f w)
      (Sobolev.axis i.castSucc)|) by positivity)) ?_
  exact le_trans (le_add_of_nonneg_right (abs_nonneg _))
    (le_trans (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_right (abs_nonneg _)))

theorem past (u : Incoming (rotate Q g) (rotate Q k) S)
    (hp : Continuity.Prepared C e g k) (hQ : NormalizedPrefix.Axes Q)
    (hr : Local.Maximal.Restart (rotate Q g) (rotate Q k))
    (hS : ((-1:ℝ):WithTop ℝ) < S) (hl : CL * e ≤ 1/8) (hg : CG * e ≤ ε/2)
    (H : ∀ t ∈ Icc (-1:ℝ) 2, (t:WithTop ℝ) < S → Result C e D CL CG g k Q u t) :
    ((2:ℝ):WithTop ℝ) < S := by
  cases S using WithTop.recTopCoe with
  | top => exact WithTop.coe_lt_top _
  | coe s =>
    apply WithTop.coe_lt_coe.mpr
    by_contra! hs
    have hs' := WithTop.coe_lt_coe.mp hS
    have hit (w : Label) (hw : w ∈ strip (Ico (-2) s)) :
        ‖slope u.solution.f w‖ ≤ ε/2 ∧ 7/8 ≤ a (rotate Q g) u.solution.f u.solution.dt w := by
      let t := max (-1) w.1
      have ht : t ∈ Icc (-1:ℝ) 2 :=
        ⟨le_max_left _ _,max_le (by norm_num) (hw.1.2.le.trans hs)⟩
      have ht' : (t:WithTop ℝ) < (s:WithTop ℝ) :=
        WithTop.coe_lt_coe.mpr (max_lt hs' hw.1.2)
      have hm : w ∈ box t := ⟨⟨hw.1.1,le_max_right _ _⟩,trivial⟩
      have hh := (H t ht ht').bounds.geometry
      exact ⟨(point_slope _ _ _ _).trans ((hh.pointwise _ hm).trans hg),
        by linarith only [(abs_le.mp ((hh.lapse _ hm).trans hl)).1]⟩
    exact Continuity.Continue.obstruction (hp.rotated hQ.orthogonal) hp.threshold u hr hs
      (fun w hw => (hit w hw).1) (fun w hw => (hit w hw).2)

end Curvature.Initial.Propagation
