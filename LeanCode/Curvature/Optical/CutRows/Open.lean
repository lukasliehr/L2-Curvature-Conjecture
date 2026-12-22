import Curvature.Optical.CutRows.Bridge

/-!
# Verifying the local curvature model on the open optical domain

All optical quantities in the calculation are the original geometric
fields on the phase domain. The spatial and spacetime charts are fixed
throughout each neighbourhood. No global smoothness of U is required.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Negative

open NormalFoliation Atlas CutAmbient CutRows
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    {f : Negative a O} {t : I} {v : ℝ} {χ : OpenPartialHomeomorph M E} {Q : Box E}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "Z" => ℝ × E
attribute [local instance] CutLevel.finite

namespace InBox

variable (h : f.InBox t χ Q) {q : I × M}
include h

theorem metric_pair (hx : q ∈ (box t χ).source) (u w : TangentSpace A q) :
    a.metric q u w = Q.g (box t χ q)
      (differential (box_atlas t h.chart) hx u) (differential (box_atlas t h.chart) hx w) := by
  rw [h.ambient,coefficients_apply (box_atlas t h.chart) hx,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

theorem time_eq (hx : q ∈ (box t χ).source) :
    differential (box_atlas t h.chart) hx (a.T q) = Q.T (box t χ q) := by
  rw [a.T_coordinates t h.chart hx,Q.T_eq,h.lapse]

theorem unit (ht : t.val ∈ Q.J) : Q.UnitAt t := by
  intro y hy
  have hz : ((t:ℝ),y) ∈ Q.W := ⟨ht,hy⟩
  obtain ⟨q,hq,he⟩ := (box t χ).surjOn (h.target hz).1
  have hz' : box t χ q ∈ Q.W := he.symm ▸ hz
  have hp := h.domain (q := q) ⟨hz'.1,hq.2,hz'.2⟩
  have hh : a.metric q (f.V q) (f.V q) = 1 := f.phase.unit hp
  rw [h.metric_pair hq,← (h.values hq hz').2.1,he,Q.block.space_space hz] at hh
  exact hh

theorem cov_eq (hx : q ∈ (box t χ).source) (hz : box t χ q ∈ Q.W)
    {Y : TangentField (ℝ × E) (I × M)} {G : Z → Z}
    (hY : SmoothOn Y O) (he : ∀ q, ∀ hq : q ∈ (box t χ).source, box t χ q ∈ Q.W →
      differential (box_atlas t h.chart) hq (Y q) = G (box t χ q)) (x : TangentSpace A q) :
    differential (box_atlas t h.chart) hx (a.smooth.vectorDerivative Y q x) =
      D Q.g G (box t χ q) (differential (box_atlas t h.chart) hx x) := by
  have hp := h.domain (q := q) ⟨hz.1,hx.2,hz.2⟩
  have hw : vectorCoords (box t χ) Y =ᶠ[𝓝 (box t χ q)] G := by
    filter_upwards [Q.isOpen.mem_nhds hz] with z hZ
    obtain ⟨p,hp',rfl⟩ := (box t χ).surjOn (h.target hZ).1
    rw [vectorCoords_apply (box_atlas t h.chart) hp',he p hp' hZ]
  rw [a.smooth.vectorDerivative_inChart (box_atlas t h.chart) hx
    ((hY.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)),
    hw.fderiv_eq,he q hx hz,D_apply,h.ambient]

theorem log_deriv (hx : q ∈ (box t χ).source) (hz : box t χ q ∈ Q.W)
    (x : TangentSpace A q) :
    mvfderiv A (Real.log ∘ f.b) q x = Q.logD (box t χ q) (differential (box_atlas t h.chart) hx x) := by
  have he : Real.log ∘ f.b =ᶠ[𝓝 q] (Real.log ∘ Q.b) ∘ box t χ := by
    filter_upwards [(box t χ).open_source.mem_nhds hx,(box t χ).continuousAt hx
      |>.preimage_mem_nhds (Q.isOpen.mem_nhds hz)] with r hr hs
    exact (h.values hr hs).2.2.2.2.symm
  let X : TangentField (ℝ × E) (I × M) := fun _ => (x : ℝ × E)
  exact act_coord (box_atlas t h.chart) hx he
    ((Q.log_smooth.contDiffAt (Q.isOpen.mem_nhds hz)).differentiableAt (by simp)) X

end InBox

namespace Cut

variable (K : f.Cut t v) {X : (f.cutLevel t).ChartAt}

def fields : Fields (f.cutLevel t) v := ⟨K.chi,K.chiBar,K.kappa,K.zeta⟩

private theorem box_mem (q : (f.cutLevel t).level v) (hx : q.val ∈ X.chart.source) :
    (t,q.val) ∈ (box t X.chart).source := by rw [box_source]; exact ⟨mem_univ _,hx⟩

private theorem line (q : (f.cutLevel t).level v) (hx : q.val ∈ X.chart.source)
    (u : (f.cutLevel t).tangent q) :
    differential (box_atlas t X.smooth) (box_mem (X := X) q hx) ((f.cutLift t q).e u).val =
      axis X q u := by
  rw [f.cutLift_apply]
  exact box_deriv t X.smooth (box_mem (X := X) q hx) _

variable (h : f.InBox t X.chart Q) (H : (f.cutLevel t).Patch t X Q)
include h H

private theorem null_values (q : (f.cutLevel t).level v) (hx : q.val ∈ X.chart.source)
    (hy : X.chart q.val ∈ Q.Y) (u w : (f.cutLevel t).tangent q) :
    bilinear (K.chi q) u w = Q.second Q.L (atCut t X q) (axis X q u) (axis X q w) ∧
    bilinear (K.chiBar q) u w = Q.second Q.B (atCut t X q) (axis X q u) (axis X q w) := by
  letI := tangent_finite A (t,q.val)
  have hq := box_mem (X := X) q hx
  have hz : box t X.chart (t,q.val) ∈ Q.W := ⟨H.time,hy⟩
  let L := f.cutLift t q
  have hl := h.cov_eq hq hz f.phase.smooth_L
    (G := Q.L) (fun _ hx hz => (h.values hx hz).2.2.1.symm) (L.e u).val
  have hb := h.cov_eq hq hz f.phase.smooth_Lbar
    (G := Q.B) (fun _ hx hz => (h.values hx hz).2.2.2.1.symm) (L.e u).val
  constructor
  · rw [bilinear_apply,chi,restrict,CutLevel.Lift.restrict_apply,value_two]
    change bilinear (f.screen.second f.L (t,q.val)) (L.e u).val (L.e w).val = _
    rw [f.screen.second_apply,Screen.proj_eq _ (L.e u).property,Screen.proj_eq _ (L.e w).property,
      h.metric_pair hq]
    erw [hl,line (X := X) q hx u,line (X := X) q hx w]
    rfl
  · rw [bilinear_apply,chiBar,restrict,CutLevel.Lift.restrict_apply,value_two]
    change bilinear (f.screen.second f.B (t,q.val)) (L.e u).val (L.e w).val = _
    rw [f.screen.second_apply,Screen.proj_eq _ (L.e u).property,Screen.proj_eq _ (L.e w).property,
      h.metric_pair hq]
    erw [hb,line (X := X) q hx u,line (X := X) q hx w]
    rfl

private theorem torsion_values (q : (f.cutLevel t).level v) (hx : q.val ∈ X.chart.source)
    (hy : X.chart q.val ∈ Q.Y) (u : (f.cutLevel t).tangent q) :
    oneFormEquiv _ (K.kappa q) u = Q.torsion (atCut t X q) (axis X q u) ∧
    oneFormEquiv _ (K.zeta q) u = (Q.torsion + Q.logD) (atCut t X q) (axis X q u) := by
  letI := tangent_finite A (t,q.val)
  have hq := box_mem (X := X) q hx
  have hz : box t X.chart (t,q.val) ∈ Q.W := ⟨H.time,hy⟩
  let L := f.cutLift t q
  have hc := h.cov_eq hq hz a.T_smooth.contMDiffOn
    (G := Q.T) (fun _ hx _ => h.time_eq hx) (f.V (t,q.val))
  have hk : oneFormEquiv _ (f.kappa (t,q.val)) (L.e u).val =
      Q.torsion (atCut t X q) (axis X q u) := by
    rw [Negative.kappa,Pi.neg_apply,map_neg,LinearMap.neg_apply,f.screen.lower_apply,
      Screen.proj_eq _ (L.e u).property,h.metric_pair hq,SmoothMetric.cov,hc,
      ← (h.values hq hz).2.1]
    erw [line (X := X) q hx u]
    rfl
  constructor
  · rw [← value_one _ (fun _ => u),kappa,restrict,CutLevel.Lift.restrict_apply,value_one]
    exact hk
  · rw [← value_one _ (fun _ => u),zeta,restrict,CutLevel.Lift.restrict_apply,value_one]
    change oneFormEquiv _ (f.zeta (t,q.val)) (L.e u).val = _
    rw [f.zeta_apply,hk,h.log_deriv hq hz]
    erw [line (X := X) q hx u]
    rfl

theorem model (p : (f.cutLevel t).level v) (hx : p.val ∈ X.chart.source)
    (hy : X.chart p.val ∈ Q.Y) :
    letI := tangent_finite A (t,p.val)
    CutRows.Model (realization p hx hy h H) (a.smooth.curvatureTensor (t,p.val)) K.fields := by
  letI := tangent_finite A (t,p.val)
  let R := realization p hx hy h H
  have hz : box t X.chart (t,p.val) ∈ Q.W := ⟨H.time,hy⟩
  have hp := box_mem (X := X) p hx
  refine ⟨h.unit H.time,h.time_eq hp,(h.values hp hz).2.1.symm,?_,
    two_extends_of R (fun q hx hy u w => (K.null_values h H q hx hy u w).1),
    two_extends_of R (fun q hx hy u w => (K.null_values h H q hx hy u w).2),
    one_extends_of R (fun q hx hy u => (K.torsion_values h H q hx hy u).1),
    one_extends_of R (fun q hx hy u => (K.torsion_values h H q hx hy u).2)⟩
  intro u w x y
  rw [Negative.curvature_value,a.smooth.four_inChart (box_atlas t X.smooth) hp,h.ambient]
  rfl

end Cut
end Curvature.Optical.Negative
