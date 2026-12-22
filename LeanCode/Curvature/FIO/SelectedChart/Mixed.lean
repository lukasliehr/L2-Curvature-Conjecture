import Curvature.FIO.SelectedChart.Gradient
import Curvature.Initial.ScalarFreeze.Geometry

/-!
# Operator norm of the mixed matrix for both selected branches

Lemma `st:fd028-2:chart`. Symmetry of the total second derivative
exchanges the spatial and frequency slots. Euclidean duality then
gives equality of the mixed deviation norm with the chart deviation
norm, before the smallness estimate is imposed.
-/

open Filter Set Manifold Metric
open scoped ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.FIO.SelectedChart
open Angular (Sphere planeAt)
open Initial.PacketInput (Input Parameters)
open Initial.Bounds (Φ)
open Initial.Differentiate (unit unit_apply)
open Initial.Inversion (p)
open Optical.NormalData (plus minus)
open Branch (Sign homogeneous deviation mixed)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


variable {P : Parameters} {ε : ℝ} (D : Input P ε) (σ : Sign) {ξ : X}

theorem homogeneous_smooth :
    ContDiffOn ℝ ∞ (fun z : X × X => homogeneous (p D.u σ) z.1 z.2) Branch.Ω := by
  intro z hz
  have hh : ContMDiffAt 𝓘(ℝ,X × X) (ModelWithCorners.prod 𝓘(ℝ,X) (𝓡 2)) ∞
      (fun r : X × X => (r.1,unit r.2)) z :=
    contDiffAt_fst.contMDiffAt.prodMk ((Branch.smooth_unit hz.2).comp z contDiffAt_snd.contMDiffAt)
  exact ((contDiffAt_snd.norm ℝ (show z.2 ≠ 0 from hz.2)).mul
    (((D.phase.signed σ).smooth _).comp z hh).contDiffAt).contDiffWithinAt

theorem derivative_deviation (hξ : ξ ≠ 0) :
    (fun x => fderiv ℝ (deviation (p D.u σ) x) ξ) =
      Branch.identityForm ∘ (Φ D.u (direction σ ξ) - id) := by
  funext x
  have hc := (((D.phase.signed σ).angular x) _).comp ξ (Branch.smooth_unit hξ)
  have hd : DifferentiableAt ℝ (homogeneous (p D.u σ) x) ξ :=
    ((contDiffAt_id.norm ℝ hξ).mul hc.contDiffAt).differentiableAt (by simp)
  have he : deviation (p D.u σ) x = homogeneous (p D.u σ) x - innerSL ℝ x := rfl
  rw [he,fderiv_sub hd (innerSL ℝ x).differentiableAt,gradient_signed D σ x hξ,
    (innerSL ℝ x).fderiv,Function.comp_apply,Pi.sub_apply,id_eq,map_sub]
  rfl

theorem mixed_eq (x : X) (hξ : ξ ≠ 0) :
    (mixed (deviation (p D.u σ)) x ξ).flip = Branch.identityForm.comp
      (fderiv ℝ (Φ D.u (direction σ ξ)) x - ContinuousLinearMap.id ℝ X) := by
  have hs : ContDiffOn ℝ ∞ (fun z : X × X => deviation (p D.u σ) z.1 z.2) Branch.Ω :=
    (homogeneous_smooth D σ).sub (contDiffOn_fst.inner ℝ contDiffOn_snd)
  have hf : ContDiff ℝ 1 (Φ D.u (direction σ ξ)) := by
    obtain ⟨d,h⟩ := D.comparison.charts.1 (direction σ ξ)
    rw [← h]
    exact d.contMDiff.contDiff
  have hd := ((hf.differentiable one_ne_zero x).hasFDerivAt).sub (hasFDerivAt_id x)
  rw [mixed,← Branch.commute (f := deviation (p D.u σ)) hs x hξ,
    derivative_deviation D σ hξ,(Branch.identityForm.hasFDerivAt.comp x hd).fderiv]

theorem mixed_norm (x : X) (hξ : ξ ≠ 0) :
    ‖mixed (deviation (p D.u σ)) x ξ‖ =
      ‖fderiv ℝ (Φ D.u (direction σ ξ)) x - ContinuousLinearMap.id ℝ X‖ := by
  rw [← ContinuousLinearMap.opNorm_flip,mixed_eq D σ x hξ]
  exact ContinuousLinearMap.opNorm_linearIsometryEquiv_comp (InnerProductSpace.toDual ℝ X) _

theorem profile_le : Branch.profileNorm (p D.u) ≤ P.C * ε := by
  have hn : Sobolev.axis (0 : Fin 3) ≠ 0 := norm_ne_zero_iff.mp
    ((Sobolev.norm_axis _).trans_ne one_ne_zero)
  refine csSup_le ⟨_,plus,0,_,hn,rfl⟩ ?_
  rintro _ ⟨τ,x,η,hη,rfl⟩
  rw [mixed_norm D τ x hη]
  exact (D.comparison.derivative_le _ _).trans D.comparison.kappa_le

end Curvature.FIO.SelectedChart
