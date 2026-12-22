import Curvature.Optical.CutRows.Bridge

/-!
# Verifying the local curvature model through both caps

The within derivative along the cylinder agrees with the full
ambient derivative of any smooth representative. Consequently both
null second forms and both torsion forms have the indicated scalar
pairings on every nearby point of the fixed cut.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas CutAmbient CutRows CutLevel
open Tensor (oneFormEquiv)
open Chart (Form Lin)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c t v : ℝ} {d : ClosedData a c E M} {ht : t ∈ Icc a c}
    {χ : OpenPartialHomeomorph M E} {Q : Box E}

local notation "S" => 𝓘(ℝ,E)
local notation "Z" => ℝ × E
attribute [local instance] CutLevel.finite

namespace InBox

variable (h : d.InBox χ Q)
include h

theorem unit (ht : t ∈ Icc a c) (hJ : t ∈ Q.J) : Q.UnitAt t := by
  intro y hy
  have hh := h.target (t,y) ⟨hJ,hy⟩
  have hp : (t,χ.symm y) ∈ d.domain := ⟨mem ht,hh.2⟩
  have hv := d.VIn_unit h.chart hp (χ.map_target hh.1)
  have he : coords χ (t,χ.symm y) = (t,y) := Prod.ext rfl (χ.right_inv hh.1)
  rw [he] at hv
  have hz : (t,y) ∈ cylinder a c E ∩ Q.W := ⟨mem ht,hJ,hy⟩
  rw [h.spatial hz,(h.values hz).2.2.1]
  exact hv

theorem cov_eq {z : Z} (hz : z ∈ cylinder a c E ∩ Q.W)
    {G F : Z → Z} (hF : ContDiffOn ℝ ∞ F Q.W)
    (he : EqOn F G (cylinder a c E ∩ Q.W)) :
    d.covIn χ G z = D Q.g F z := by
  rw [covIn,in_box_deriv Q.isOpen hz hF he d.lt,← h.christoffel_eq hz,← he hz]
  rfl

theorem curvature_eq {p : ℝ × M} (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source)
    (hz : coords χ p ∈ Q.W) (u w x y : Tangent E p) :
    letI := tangent_finite S p.2
    Bel.value (d.cutCurvature p) u w x y = Chart.curvatureValue Q.g (coords χ p)
      (linear h.chart hx u) (linear h.chart hx w) (linear h.chart hx x) (linear h.chart hx y) := by
  letI := tangent_finite S p.2
  have hz' : coords χ p ∈ cylinder a c E ∩ Q.W := ⟨mem hp.1.1,hz⟩
  rw [d.cutCurvature_in_chart h.chart hp.1 hx,d.tensorIn_apply,
    d.curvatureOpIn_eq hz' Q.block.ambient h.ambient,← h.ambient hz']
  rfl

end InBox

namespace Cut

variable (K : d.Cut ht v) {A : (d.cutLevel ht).ChartAt}

def fields : Fields (d.cutLevel ht) v := ⟨K.chi,K.chiBar,K.kappa,K.zeta⟩

private theorem projected (q : (d.cutLevel ht).level v) (hx : q.val ∈ A.chart.source)
    (u : (d.cutLevel ht).tangent q) :
    d.projIn A.chart (atCut t A q) (axis A q u) = axis A q u := by
  have hp := d.cut_mem ht q
  have H := ((d.cutLiftIn ht q A.smooth hx).e u).property
  rw [d.cutLiftIn_apply] at H
  exact (d.projIn_eq A.smooth hp hx (axis A q u)).trans
    ((d.screenIn A.smooth hp hx).proj_eq H)

variable (h : d.InBox A.chart Q) (H : (d.cutLevel ht).Patch t A Q)
include h H

private theorem null_values (q : (d.cutLevel ht).level v) (hx : q.val ∈ A.chart.source)
    (hy : A.chart q.val ∈ Q.Y) (u w : (d.cutLevel ht).tangent q) :
    bilinear (K.chi q) u w = Q.second Q.L (atCut t A q) (axis A q u) (axis A q w) ∧
    bilinear (K.chiBar q) u w = Q.second Q.B (atCut t A q) (axis A q u) (axis A q w) := by
  letI := tangent_finite S q.val
  have hz : atCut t A q ∈ cylinder a c E ∩ Q.W := ⟨mem ht,H.time,hy⟩
  have hl := h.cov_eq hz Q.L_smooth
    (show EqOn Q.L (d.LIn A.chart) _ from fun _ hz => (h.values hz).2.2.2.2.1)
  have hb := h.cov_eq hz Q.B_smooth
    (show EqOn Q.B (d.BIn A.chart) _ from fun _ hz => (h.values hz).2.2.2.2.2.1)
  constructor
  · rw [bilinear_apply,chi,restrict,CutLevel.Lift.restrict_apply,value_two,
      d.chi_coordinates A.smooth (d.cut_mem ht q) hx,d.chiIn_apply]
    change d.metricIn A.chart (atCut t A q) (d.covIn A.chart (d.LIn A.chart) (atCut t A q)
      (d.projIn A.chart (atCut t A q) (axis A q u)))
      (d.projIn A.chart (atCut t A q) (axis A q w)) = _
    rw [projected q hx u,projected q hx w,hl,← h.ambient hz]
    rfl
  · rw [bilinear_apply,chiBar,restrict,CutLevel.Lift.restrict_apply,value_two,
      d.chiBar_coordinates A.smooth (d.cut_mem ht q) hx,d.chiBarIn_apply]
    change d.metricIn A.chart (atCut t A q) (d.covIn A.chart (d.BIn A.chart) (atCut t A q)
      (d.projIn A.chart (atCut t A q) (axis A q u)))
      (d.projIn A.chart (atCut t A q) (axis A q w)) = _
    rw [projected q hx u,projected q hx w,hb,← h.ambient hz]
    rfl

private theorem torsion_values (q : (d.cutLevel ht).level v) (hx : q.val ∈ A.chart.source)
    (hy : A.chart q.val ∈ Q.Y) (u : (d.cutLevel ht).tangent q) :
    oneFormEquiv _ (K.kappa q) u = Q.torsion (atCut t A q) (axis A q u) ∧
    oneFormEquiv _ (K.zeta q) u = (Q.torsion + Q.logD) (atCut t A q) (axis A q u) := by
  letI := tangent_finite S q.val
  have hz : atCut t A q ∈ cylinder a c E ∩ Q.W := ⟨mem ht,H.time,hy⟩
  have ht' := h.cov_eq hz Q.T_smooth
    (show EqOn Q.T (d.TIn A.chart) _ from fun _ hz => (h.values hz).2.2.2.1)
  have hk : d.kappaIn A.chart (atCut t A q) (axis A q u) =
      Q.torsion (atCut t A q) (axis A q u) := by
    rw [d.kappaIn_apply,ht',← h.ambient hz,← (h.values hz).2.2.1,projected q hx u]
    rfl
  constructor
  · rw [← value_one _ (fun _ => u),kappa,restrict,CutLevel.Lift.restrict_apply,value_one,
      d.kappa_coordinates A.smooth (d.cut_mem ht q) hx]
    exact hk
  · rw [← value_one _ (fun _ => u),zeta,restrict,CutLevel.Lift.restrict_apply,value_one,
      d.zeta_coordinates A.smooth (d.cut_mem ht q) hx]
    change d.zetaIn A.chart (atCut t A q) (axis A q u) = _
    have hl := in_box_deriv Q.isOpen hz Q.log_smooth
      (show EqOn (Real.log ∘ Q.b) (Real.log ∘ d.bIn A.chart) _ from
        fun _ hz => (h.values hz).2.2.2.2.2.2) d.lt
    rw [zetaIn,Pi.add_apply,add_apply,hk,dPIn,ContinuousLinearMap.comp_apply,hl,projected q hx u]
    rfl

theorem model (p : (d.cutLevel ht).level v) (hx : p.val ∈ A.chart.source)
    (hy : A.chart p.val ∈ Q.Y) :
    letI := tangent_finite S p.val
    CutRows.Model (realization p hx hy h H) (d.cutCurvature (t,p.val)) K.fields := by
  letI := tangent_finite S p.val
  let R := realization p hx hy h H
  have hz : atCut t A p ∈ cylinder a c E ∩ Q.W := ⟨mem ht,H.time,hy⟩
  have hp := d.cut_mem ht p
  refine ⟨h.unit ht H.time,?_,?_,h.curvature_eq hp hx hz.2,
    two_extends_of R (fun q hx hy u w => (K.null_values h H q hx hy u w).1),
    two_extends_of R (fun q hx hy u w => (K.null_values h H q hx hy u w).2),
    one_extends_of R (fun q hx hy u => (K.torsion_values h H q hx hy u).1),
    one_extends_of R (fun q hx hy u => (K.torsion_values h H q hx hy u).2)⟩
  · exact (d.linear_T (p := (t,p.val)) A.smooth hx).trans (h.values hz).2.2.2.1.symm
  · exact (d.linear_V A.smooth hp hx).trans (congrArg space (h.values hz).2.2.1.symm)

end Cut
end Curvature.Optical.ClosedData
