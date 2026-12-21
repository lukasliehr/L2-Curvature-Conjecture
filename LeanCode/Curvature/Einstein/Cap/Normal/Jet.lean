import Curvature.Einstein.Cap.Normal.Values

/-!
# Time derivatives of the normal chart metric

At the cap the coordinate time lines have zero covariant acceleration.
Torsion freeness trades the remaining mixed derivatives for derivatives
of the normal along the inclusion. Metric compatibility then gives each
entry of the initial time derivative, including the zero mixed row.

See `st:einstein-b:cap-matching:same-side`.
-/

open Filter Module Set IsManifold Manifold
open scoped Matrix.Norms.L2Operator ContDiff Manifold Topology
noncomputable section

namespace Curvature.Einstein.Cap.Normal.ChartData

open Sobolev (axis)
open Registration.Gauge (jet_metric)

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)

variable {N M : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M]
    {ε : ℝ} {A : Face N M ε} {p : N} (c : ChartData A p) {x : X}

theorem acceleration_zero (hx : x ∈ c.Z.source) (ht : x 0 = 0) :
    Chart.christoffel (metric c.G) x (axis 0) (axis 0) = 0 := by
  have hd : fderiv ℝ (fderiv ℝ c.Z) x (axis 0) (axis 0) = acceleration A p c.H (spacePart x) := by
    have hs := c.smooth
    rw [c.expr] at hs ⊢
    exact poly_acceleration c.Z.open_source hs hx ht
  apply c.transport.injective hx
  rw [map_zero,c.transport.christoffel_map hx,hd,c.normal hx ht,c.face ht]
  exact neg_add_cancel _

theorem dt_time (hx : x ∈ c.Z.source) (ht : x 0 = 0) :
    (jet c.G x 0).val 0 0 = 0 := by
  rw [← jet_metric c.Z.open_source c.smooth_G hx,c.transport.source.compatible hx,
    c.acceleration_zero hx ht,map_zero,map_zero,zero_apply,zero_add]

theorem spatial_time (hx : x ∈ c.Z.source) (ht : x 0 = 0) (i : Fin 3) :
    fderiv ℝ (metric c.G) x (axis i.succ) (axis 0) (axis 0) = 0 := by
  have hd := ((c.transport.source.smooth.contDiffAt
    (c.Z.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have he := Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval hd (axis 0)) (axis 0)
  have hl : CanonicalData.sliceIn (spacePart x) = x := by
    rw [CanonicalData.sliceIn_apply,← ht,point_spacePart]
  have hv : (fun y => metric c.G y (axis 0) (axis 0)) ∘ CanonicalData.sliceIn
      =ᶠ[𝓝 (spacePart x)] fun _ => (-1:ℝ) := by
    filter_upwards [CanonicalData.sliceIn.continuous.continuousAt.preimage_mem_nhds
      (c.Z.open_source.mem_nhds (hl.symm ▸ hx))] with y hy
    rw [Function.comp_apply,metric_axis]
    exact c.time hy rfl
  have H := slice_derivative he.differentiableAt ht hv (axis i)
  rw [he.fderiv,← CanonicalData.sliceIn_apply,CanonicalData.sliceIn_axis,fderiv_const_apply] at H
  exact H

theorem dt_cross (hx : x ∈ c.Z.source) (ht : x 0 = 0) (i : Fin 3) :
    (jet c.G x 0).val 0 i.succ = 0 := by
  have H := c.spatial_time hx ht i
  have hg := c.transport.source
  rw [hg.compatible hx,hg.christoffel_symm hx (axis i.succ) (axis 0),
    hg.symm _ hx _ (axis 0)] at H
  rw [← jet_metric c.Z.open_source c.smooth_G hx,hg.compatible hx,c.acceleration_zero hx ht,
    map_zero,zero_apply,zero_add]
  exact (add_self_eq_zero.mp H)

variable [IsManifold S ∞ N]

theorem mixed (hx : x ∈ c.Z.source) (ht : x 0 = 0) (i : Fin 3) :
    fderiv ℝ c.Z x (Chart.christoffel (metric c.G) x (axis 0) (axis i.succ)) =
      -ε • chartD R (A.j p) (A.j (label p (spacePart x)))
        (Hypersurface.derivativeAlong S R A.metric.toSmoothMetric A.j A.T
          (label p (spacePart x)) (labelVector p (spacePart x) i)) := by
  have hc := c.at_label hx ht
  have hd : fderiv ℝ (fderiv ℝ c.Z) x (axis i.succ) (axis 0) =
      -ε • fderiv ℝ (unitVector A p) (spacePart x) (axis i) := by
    have hs := c.smooth
    rw [c.expr] at hs ⊢
    rw [← spacetime_space,spacetime_apply,polynomial,
      poly_mixed c.Z.open_source hs hx ht]
    unfold velocity
    rw [fderiv_fun_const_smul (unitVector_diff (c.labels x hx) hc.source),smul_apply]
  have he := A.spacelike.derivative_chart (label_diff (c.labels x hx)) hc (axis i)
  have hf : fderiv ℝ c.Z x (axis i.succ) =
      fderiv ℝ (position A p) (spacePart x) (axis i) := by
    rw [c.tangential_deriv hx ht,position_deriv (c.labels x hx) hc.source]
    rfl
  rw [c.transport.source.christoffel_symm hx,c.transport.christoffel_map hx,hd,
    c.normal hx ht,hf,c.face ht,map_smul,← smul_add]
  exact congrArg (fun z : X => -ε • z) he.symm

theorem mixed_pairing (hx : x ∈ c.Z.source) (ht : x 0 = 0) (i j : Fin 3) :
    metric c.G x (Chart.christoffel (metric c.G) x (axis 0) (axis i.succ)) (axis j.succ) =
      ε * component A.k p x i j := by
  have hc := c.at_label hx ht
  rw [c.transport.metric _ hx,c.mixed hx ht i,c.tangential_deriv hx ht j,
    c.face ht,map_smul (c.H _),smul_apply,smul_eq_mul,position,Function.comp_apply,
    Function.comp_apply,hc.eval hc.source hc.mem,component,Face.k,Hypersurface.secondForm_apply]
  ring

theorem dt_space (hx : x ∈ c.Z.source) (ht : x 0 = 0) (i j : Fin 3) :
    (jet c.G x 0).val i.succ j.succ =
      ε * (component A.k p x i j + component A.k p x j i) := by
  rw [← jet_metric c.Z.open_source c.smooth_G hx,c.transport.source.compatible hx,
    c.transport.source.symm _ hx (axis i.succ),c.mixed_pairing hx ht,c.mixed_pairing hx ht,mul_add]

end Curvature.Einstein.Cap.Normal.ChartData
