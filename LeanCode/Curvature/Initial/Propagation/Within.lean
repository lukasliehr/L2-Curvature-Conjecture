import Curvature.Initial.Propagation.Ambient

/-!
# Differentiability of the original closed-strip fields

The time interval supplied by a prefix can be longer than the
prefix itself. The speed is only assumed positive on the prefix.
For the first Cartesian derivatives at its endpoints, the relevant
functions need only be differentiable within the supplied interval.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Propagation
open Parabolic
open Parabolic.Graph (Field Label Ambient Φ)
open Continuity (frame length box Prefix cartesian box_mono gradA thetaExt projection)
open RicciCoordinates (form field)
open Sobolev (axis)
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {b : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label}
    (p : Prefix b f dt) (hd : Local.Prepared 1 g k)
include hd

theorem grad_within (hw : w ∈ box b) :
    DifferentiableWithinAt ℝ (gradA p.cap g f dt) (box p.cap) w := by
  have hm := box_mono p.le_cap hw
  have hi := p.smooth_inverse hd.metric hd.positive
  have ha := p.smooth_a hd.metric hd.positive
  have he (j : Fin 3) : ContDiffWithinAt ℝ ∞
      (cartesian p.cap f dt (Continuity.a g f dt) (axis j)) (box p.cap) w :=
    p.smooth_jet hw (ha w hm) [axis j]
  suffices hh : ContDiffWithinAt ℝ ∞ (gradA p.cap g f dt) (box p.cap) w from
    hh.differentiableWithinAt (by simp)
  apply (contDiffWithinAt_piLp 2).mpr
  intro i
  change ContDiffWithinAt ℝ ∞ (fun z => ∑ j, (g (Φ f z))⁻¹ i j *
    cartesian p.cap f dt (Continuity.a g f dt) (axis j) z) _ _
  exact ContDiffWithinAt.sum fun j _ =>
    (((RicciCoordinates.coord i j).contDiff.comp_contDiffOn hi) w hm).mul (he j)

theorem projection_smooth (v : Ambient) :
    ContDiffOn ℝ ∞ (fun z => projection g f z v) (box p.cap) := by
  have hm := (contDiffOn_univ.mp (RicciCoordinates.field_regular hd.metric.contDiffOn)).comp_contDiffOn
    p.graph_smooth
  have hn := p.smooth_normal hd.metric hd.positive
  exact contDiffOn_const.sub (((hm.clm_apply hn).clm_apply contDiffOn_const).smul hn)

theorem direction_smooth (hw : w ∈ box b) (v : Ambient) :
    ContDiffWithinAt ℝ ∞ (fun z => Continuity.direction f dt z (projection g f z v))
      (box p.cap) w := by
  have hm := box_mono p.le_cap hw
  have hp := projection_smooth p hd v
  exact (((p.smooth_dt w hm).inv (p.positive _ hw).ne').mul
    ((p.smooth_q.inner ℝ hp) w hm)).prodMk
      ((Graph.horizontal.contDiff.comp_contDiffOn hp) w hm)

theorem christ_smooth (v : Ambient) :
    ContDiffOn ℝ ∞ (fun z => Continuity.christ g f z (projection g f z v)
      (Graph.normal g f z)) (box p.cap) := by
  have he := Local.of_radius hd.toData
  have hc := (contDiffOn_univ.mp he.patch.chart.smooth_christoffel).comp_contDiffOn p.graph_smooth
  exact ((hc.clm_apply (projection_smooth p hd v)).clm_apply
    (p.smooth_normal hd.metric hd.positive)).congr fun z _ =>
      Graph.connection_eq_christoffel he.patch.metric₂ he.metric.contDiffOn (mem_univ (Φ f z)) _ _

theorem shape_within (hw : w ∈ box b) (u v : Ambient) :
    DifferentiableWithinAt ℝ (fun z => thetaExt p.cap g f dt z u v) (box p.cap) w := by
  have hm := box_mono p.le_cap hw
  have hn := p.smooth_normal hd.metric hd.positive
  have hf := (contDiffOn_univ.mp (RicciCoordinates.field_regular hd.metric.contDiffOn)).comp_contDiffOn
    p.graph_smooth
  have hc := (hn.fderivWithin (Continuity.box_unique p.cap_pos)
    (by simp : (∞:ℕ∞ω)+1 ≤ ∞)) w hm
  have ht := (hc.clm_apply (direction_smooth p hd hw u)).add (christ_smooth p hd u w hm)
  exact (((hf w hm).clm_apply ht).clm_apply (projection_smooth p hd v w hm)).differentiableWithinAt
    (by simp)

end Curvature.Initial.Propagation
