import Curvature.Initial.FluxDerivative.Constraints
import Curvature.Initial.LapseBridge.Basic
import Curvature.Initial.ForcedStrip.Forcing.Joint.Defects

/-!
# The scalar and momentum derivatives on the open extension

For `st:fd069-2:differentiated`, identify the defects before taking
derivatives. In the covector derivative the correction is the
connection applied to a constant Cartesian test vector.
-/

open Filter Module MeasureTheory Set IsManifold Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.FluxDerivative
open Parabolic.Graph (Field Ambient Label Plane Φ slope speed)
open RicciCoordinates (Mat form field)
open Continuity (times box frame length)
open Local (rotate)
open Sobolev (axis)
local notation "I" => 𝓘(ℝ,Ambient)
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open LapseBridge (g k U phase ambient tensor levels N chart k_regular smoothData)
open PrefixTilt.Model (fr ortho fr_apply)
open LocalLevels (Data)
open ForcedStrip.Forcing.Joint (constant smooth_constant)
variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)

theorem energy_eq (x : Ambient) : (levels H).energy (tensor H) x = Annulus.E (g H) (k H) x := by
  have hc : OpenPartialHomeomorph.refl Ambient ∈ maximalAtlas I ∞ Ambient :=
    chart_mem_maximalAtlas x
  have hh := (Hypersurface.traces_inChart (levels H).metric.toSmoothMetric hc
    (show x ∈ (OpenPartialHomeomorph.refl Ambient).source from trivial)).2
  rw [Temporal.Interior.coefficients_refl] at hh
  rw [Data.energy,scalar (smoothData H),hh,(levels H).form_norm (tensor H)
    (fr (chart H) x) (ortho (chart H) x)]
  simp only [DivCurl.blockNorm,Data.values₂,Matrix.of_apply,fr_apply,Continuity.tensorLength,
    Continuity.norm₂]
  rfl

variable {x : Ambient} (hx : x ∈ U H)
include hx

theorem k_derivative (v z t : Ambient) :
    Tensor.evaluate Fin.elim0 ![v,z,t]
      (Tensor.covariantDerivative (finBasis ℝ Ambient) (levels H).metric.toSmoothMetric
        (Tensor.ofFormField (tensor H)) x) =
        Chart.formD (field (g H)) (field (k H)) x v z t := by
  have hk := (contDiffOn_univ.mp
    (RicciCoordinates.field_regular (smoothData H).tensor.contDiffOn)).differentiable (by simp) x
  exact PrefixTilt.Model.form_derivative (chart H) hx (B := tensor H) hk (fun _ _ _ _ => rfl) v z t

theorem divK_eq (v : Ambient) :
    (levels H).divK (tensor H) x v = ⟪Annulus.J (g H) (k H) x,v⟫ := by
  rw [Data.divK,Data.divKTensor,(levels H).divergenceTensor_frame _ x _
    (fr (chart H) x) (ortho (chart H) x),momentum (smoothData H)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fr_apply]
  exact k_derivative H hx _ _ _

theorem constant_derivative (v z : Ambient) :
    (levels H).metric.vectorDerivative (constant z) x v =
      Chart.christoffel (field (g H)) x v z := by
  have hh := ((smooth_constant z (U H)).contMDiffAt ((levels H).open_set.mem_nhds hx)
    ).mdifferentiableAt (by simp)
  have he := PrefixTilt.Model.vector_eq (chart H) hx (X := constant z) (V := fun _ => z)
    hh (fun _ _ => rfl) v
  exact he.trans (by simp [Continuity.derivative])

theorem covJ_eq (v : Ambient) :
    Tensor.oneFormEquiv _ (Tensor.covAlong (finBasis ℝ Ambient)
      (levels H).metric.toSmoothMetric (N H) ((levels H).divKTensor (tensor H)) x) v =
        Annulus.covJ (g H) (k H) x (N H x) v := by
  have hd := Tensor.smooth_covariantDerivative (levels H).metric.toSmoothMetric
    (levels H).open_set (k_regular H)
  have hj : Tensor.RegularOn (finBasis ℝ Ambient) ∞ ((levels H).divKTensor (tensor H)) (U H) :=
    ((levels H).metric.toSmoothMetric.smooth_raiseSlot _ 0 (0 : Fin 2).succ hd).contract 0 0
  have he := Tensor.covAlong_oneForm (levels H).metric.toSmoothMetric (N H)
    (levels H).open_set hx hj (smooth_constant v (U H))
  let L : Ambient →L[ℝ] ℝ := form 1 v
  have hl (u : Ambient) : L u = ⟪u,v⟫ := (Parabolic.Graph.form_one v u).trans (real_inner_comm ..)
  have hu : (fun y => (levels H).divK (tensor H) y v) =ᶠ[𝓝 x]
      L ∘ Annulus.J (g H) (k H) := by
    filter_upwards [(levels H).open_set.eventually_mem hx] with y hy
    exact (divK_eq H hy v).trans (hl _).symm
  have hm := (L.hasFDerivAt.comp x
    ((smooth_momentum (smoothData H)).differentiable (by simp) x).hasFDerivAt).fderiv
  change _ = mvfderiv I (fun y => (levels H).divK (tensor H) y v) x (N H x) -
    (levels H).divK (tensor H) x ((levels H).metric.vectorDerivative (constant v) x (N H x)) at he
  rw [ForcedStrip.Levels.model_du,hu.fderiv_eq (𝕜 := ℝ),hm,constant_derivative H hx,
    divK_eq H hx,ContinuousLinearMap.comp_apply,hl] at he
  exact he

theorem divergence_eq (v : Ambient) :
    Tensor.oneFormEquiv _ ((levels H).divergenceTensor ((levels H).sourceTensor (tensor H)) x) v =
      (levels H).residual (tensor H) x v + Annulus.covJ (g H) (k H) x (N H x) v +
        (1/2:ℝ) * fderiv ℝ (Annulus.E (g H) (k H)) x v := by
  rw [Data.residual,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.coe_coe,covJ_eq H hx,funext (energy_eq H),ForcedStrip.Levels.model_du]
  ring

end Curvature.Initial.FluxDerivative
