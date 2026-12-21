import Curvature.Initial.Continuity.Geometry
import Curvature.Initial.Continuity.Image

/-!
# Hypotheses on the closed slab

For `st:fd067-1:graph-measures`, the interval has positive length.
No extension, initial height or equation is assumed.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.GraphMeasures
open Parabolic.Graph
open Continuity (times box region a rho dV)
open RicciCoordinates (form)

structure Data (b : ℝ) (g : Field) (f dt : Label → ℝ) : Prop where
  lower : -1 ≤ b
  upper : b ≤ 2
  metric : ContDiff ℝ ∞ g
  definite : ∀ x, (g x).PosDef
  bounds : ∀ x v, 1/2 * ‖v‖^2 ≤ form (g x) v v ∧ form (g x) v v ≤ 2 * ‖v‖^2
  smooth : ContDiffOn ℝ ∞ f (box b)
  derivative : ∀ t ∈ times b, ∀ y, HasDerivWithinAt (fun s => f (s,y)) (dt (t,y)) (times b) t
  positive : ∀ w ∈ box b, 0 < dt w
  tilt : ∀ w ∈ box b, ‖slope f w‖ ≤ 1
  lapse : ∀ w ∈ box b, 3/4 ≤ a g f dt w ∧ a g f dt w ≤ 5/4

namespace Data
variable {b : ℝ} {g : Field} {f dt : Label → ℝ} (h : Data b g f dt)

include h

theorem span : -2 < b := by linarith [h.lower]

theorem smooth_graph : ContDiffOn ℝ ∞ (Φ f) (box b) :=
  pointMap.contDiff.comp_contDiffOn (contDiffOn_snd.prodMk h.smooth)

theorem speed_eq {w : Label} (hw : w ∈ box b) :
    dt w = fderivWithin ℝ f (box b) w (1,0) := by
  have ht := ((hasDerivAt_id' w.1).prodMk (hasDerivAt_const w.1 w.2)).hasDerivWithinAt
    (s := times b)
  have hm : MapsTo (fun s => (s,w.2)) (times b) (box b) := fun _ hs => ⟨hs,trivial⟩
  have hd := (h.smooth.differentiableOn (by simp) w hw).hasFDerivWithinAt
  have hu := uniqueDiffOn_Icc h.span _ hw.1
  exact ((h.derivative w.1 hw.1 w.2).derivWithin hu).symm.trans
    ((hd.comp_hasDerivWithinAt w.1 ht hm).derivWithin hu)

theorem smooth_dt : ContDiffOn ℝ ∞ dt (box b) :=
  ((h.smooth.fderivWithin (Continuity.box_unique h.span) (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
    (contDiffOn_const (c := ((1:ℝ),(0:Plane))))).congr fun _ hw => h.speed_eq hw

theorem time : TimeRegular (times b) f dt where
  interval := ordConnected_Icc
  continuous := h.smooth_dt.continuousOn
  derivative := h.derivative
  singleton t ht := by
    have hu : (-2:ℝ) ∈ times b := left_mem_Icc.mpr h.span.le
    have hv : b ∈ times b := right_mem_Icc.mpr h.span.le
    rw [ht,Set.mem_singleton_iff] at hu hv
    exact False.elim (h.span.ne (hu.trans hv.symm))

theorem smooth_slope : ContDiffOn ℝ ∞ (slope f) (box b) :=
  (contDiffOn_piLp 2).mpr fun i => (Continuity.smooth_spatial h.span h.smooth i).1

theorem spatial {t : ℝ} (ht : t ∈ times b) : ContDiff ℝ ∞ (fun y => f (t,y)) :=
  contDiffOn_univ.mp (h.smooth.comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ _ => ⟨ht,trivial⟩))

end Data
end Curvature.Initial.GraphMeasures
