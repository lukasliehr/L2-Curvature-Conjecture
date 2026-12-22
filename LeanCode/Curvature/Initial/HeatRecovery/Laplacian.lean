import Curvature.Initial.PrefixLevels
import Curvature.Initial.ForcedStrip.Levels.Hessian

/-!
# Scalar Hessian and Laplacian in the prefix chart

For `st:fd067-2:heat-q`, identify the intrinsic Hessian of
a restricted scalar in the global horizontal chart of a graph
leaf. The metric trace is unchanged after this change of
coordinates. There is no restriction on the time parameter
other than membership in the open chart.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold
noncomputable section

namespace Curvature.Initial.HeatRecovery
open Parabolic
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open Sobolev (axis)
open Atlas

local notation "I" => 𝓘(ℝ,Ambient)
local notation "P" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {J : Set ℝ} {f : Label → ℝ} {g k : Field} {s : ℝ} (h : Graph.Rising J f)
    (d : Local.SmoothData g k) (hs : s ∈ J)
    {F : Ambient → ℝ} (hF : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ F (Graph.image J f))

def point (y : Plane) : PrefixLevels.level J f s :=
  ⟨Φ f (s,y),⟨(s,y),⟨hs,trivial⟩,rfl⟩,by
    rw [h.time.phase_apply h.positive 0 (show (s,y) ∈ Graph.strip J from ⟨hs,trivial⟩),zero_add]⟩

abbrev γ (g : Field) (f : Label → ℝ) (s : ℝ) :=
  field (fun y => Graph.metric g f (s,y))

local notation "D" => PrefixLevels.data h d
local notation "χ" => PrefixLevels.leafChart h (LocalLevels.Data.split (PrefixLevels.data h d)) hs

include h d hs

theorem point_source (y : Plane) : point h hs y ∈ (χ).source := by
  rw [PrefixLevels.leaf_source]
  trivial

theorem point_coord (y : Plane) : χ (point h hs y) = y := by
  rw [PrefixLevels.leaf_forward]
  exact Graph.horizontal_point _ _

theorem coefficients :
    letI := ((D).embedded s).charted
    Atlas.coefficients χ ((D).gamma s) = γ g f s :=
  PrefixLevels.coefficients_eq h hs D χ (PrefixLevels.leaf_atlas h _ d hs)
    (PrefixLevels.leaf_target h _ hs) (PrefixLevels.leaf_inverse h _ hs)

include hF

theorem chart_hessian (y : Plane) :
    letI := ((D).embedded s).charted
    let x := point h hs y
    let L := differential (PrefixLevels.leaf_atlas h (D).split d hs) (point_source h d hs y)
    ∀ v w : TangentSpace P x,
      Tensor.evaluate Fin.elim0 ![v,w] ((D).leafHessian s F x) =
        Chart.scalarHessian (γ g f s) (fun z => F (Φ f (s,z))) y (L v) (L w) := by
  letI := ((D).embedded s).charted
  letI := ((D).embedded s).manifold
  dsimp only
  intro v w
  let x := point h hs y
  let R := (D).riemannian s
  let A := F ∘ (Subtype.val : PrefixLevels.level J f s → Ambient)
  let Y := gradient P ((D).gamma s) A
  have ha := PrefixLevels.leaf_atlas h (D).split d hs
  have hx := point_source h d hs y
  let L := differential ha hx
  have hA : ContMDiff P 𝓘(ℝ,ℝ) ∞ A := contMDiffOn_univ.mp
    (hF.comp ((D).embedded s).inclusion_smooth.contMDiffOn (fun q _ => q.property.1))
  have hg := (Optical.smooth_gradient R.toSmoothMetric isOpen_univ hA.contMDiffOn).contMDiffAt
    (x := x) univ_mem
  have hd := R.toSmoothMetric.vectorDerivative_inChart ha hx (hg.mdifferentiableAt (by simp)) v
  let G := Atlas.coefficients χ ((D).gamma s)
  have he : vectorCoords χ Y =ᶠ[𝓝 (χ x)] Chart.scalarGradient G (A ∘ (χ).symm) := by
    filter_upwards [(χ).open_target.mem_nhds ((χ).map_source hx)] with z hz
    obtain ⟨q,hq,rfl⟩ := (χ).surjOn hz
    rw [vectorCoords_apply ha hq]
    exact Bochner.gradient_inChart R.toSmoothMetric ha hq hA
  have hY : L (Y x) = Chart.scalarGradient G (A ∘ (χ).symm) (χ x) :=
    Bochner.gradient_inChart R.toSmoothMetric ha hx hA
  have hm := R.toSmoothMetric.chart_metric ha
  change L (R.vectorDerivative Y x v) = fderiv ℝ (vectorCoords χ Y) (χ x) (L v) +
    Chart.christoffel G (χ x) (L v) (L (Y x)) at hd
  rw [he.fderiv_eq (𝕜 := ℝ),hY,hm.scalarGradient_deriv (Bochner.smooth_coords ha hA)
    ((χ).map_source hx)] at hd
  have hp := coefficients_apply ha hx ((D).gamma s) (L (R.vectorDerivative Y x v)) (L w)
  change G (χ x) (L (R.vectorDerivative Y x v)) (L w) =
    (D).gamma s x (L.symm (L (R.vectorDerivative Y x v))) (L.symm (L w)) at hp
  rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,hd,
    (hm.invertible _ ((χ).map_source hx)).self_apply_inverse] at hp
  have hv : A ∘ (χ).symm = fun z => F (Φ f (s,z)) :=
    funext fun _ => congrArg F (PrefixLevels.leaf_inverse h _ hs _)

  rw [coefficients h d hs,hv,point_coord h d hs] at hp
  rw [(D).leaf_hessian_value s hF]
  exact hp.symm

theorem leaf_laplace (y : Plane) :
    (D).leafLaplace s F (point h hs y) =
      Chart.scalarLaplace (γ g f s) (fun z => F (Φ f (s,z))) y := by
  letI := ((D).embedded s).charted
  letI := ((D).embedded s).manifold
  have ha := PrefixLevels.leaf_atlas h (D).split d hs
  have hx := point_source h d hs y
  let L := differential ha hx
  have hi := (((D).riemannian s).toSmoothMetric.chart_metric ha).invertible _ ((χ).map_source hx)
  rw [coefficients h d hs,point_coord h d hs] at hi
  refine ForcedStrip.Levels.trace_eq ((D).riemannian s) (point h hs y) L.toLinearEquiv
    ((D).leafHessian s F _) (γ g f s y) (Chart.scalarHessian (γ g f s)
      (fun z => F (Φ f (s,z))) y) hi ?_ (chart_hessian h d hs hF y)
  intro v w
  have hh := coefficients_apply ha hx ((D).gamma s) (L v) (L w)
  rw [coefficients h d hs,point_coord h d hs] at hh
  exact (hh.trans (by unfold L; rw [ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply])).symm

end Curvature.Initial.HeatRecovery
