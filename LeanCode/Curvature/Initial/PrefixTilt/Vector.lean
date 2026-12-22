import Curvature.Initial.PrefixTilt.Model

/-!
# Lapse gradient and projected second form in the open chart

For `st:PI-regx:forced-strip:tilt`, identify the Cartesian
representatives of the geometric derivatives on an open set,
so their restrictions and the derivatives of those restrictions
remain valid at the two original graph endpoints.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.PrefixTilt.Model
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix frame invRoot length)
open SpatialBounds (thetaSize)
open GraphExtension (plus U time)
open RicciCoordinates (Mat form field)
open Sobolev (axis classicalGradient)
open Atlas

local notation "I" => 𝓘(ℝ,Ambient)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {b c : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label} {x : Ambient}
    (h : GraphExtension.Chart g k b c (plus f))
local notation "N" => LocalLevels.normal (Local.ambient g) (time c (plus f))
local notation "a" => LocalLevels.lapse (Local.ambient g) (time c (plus f))

include h

theorem gradient_eq (hx : x ∈ U c (plus f)) :
    gradient I (Local.ambient g) a x = Propagation.gradient c g (plus f) x := by
  apply (level h).metric.nondegenerate x
  ext v
  rw [(level h).metric.gradient_pairing,mvfderiv,mfderiv_eq_fderiv]
  have he : a =ᶠ[𝓝 x] GraphExtension.lapse c g (plus f) :=
    (h.open_U.eventually_mem hx).mono fun _ hy => lapse_eq h hy
  let L := GraphExtension.lapse c g (plus f)
  change fderiv ℝ a x v = form (g x) (euclideanOperator (g x)⁻¹ (classicalGradient L x)) v
  rw [he.fderiv_eq,RicciCoordinates.form_symm (h.prepared.metric_symm x),
    Parabolic.Graph.form_inner,← euclideanOperator_mul,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (h.prepared.positive x).det_pos.ne'),euclideanOperator_one,
    real_inner_comm]
  change fderiv ℝ L x (v : Ambient) = ⟪classicalGradient L x,(v : Ambient)⟫
  rw [← Sobolev.sum_coord_axis (v : Ambient)]
  simp only [map_sum,map_smul,smul_eq_mul,inner_sum,real_inner_smul_right]
  exact Finset.sum_congr rfl fun i _ => by
    simp [classicalGradient,axis,EuclideanSpace.inner_single_right]

theorem vector_eq (hx : x ∈ U c (plus f))
    {X : ∀ p : Ambient, TangentSpace I p} {V : Ambient → Ambient}
    (hd : MDifferentiableAt I (I).tangent (T% X) x)
    (he : ∀ y ∈ U c (plus f), X y = V y) (v : Ambient) :
    (level h).metric.vectorDerivative X x v = Continuity.derivative g V x v := by
  let χ := OpenPartialHomeomorph.refl Ambient
  have hχ : χ ∈ maximalAtlas I ∞ Ambient := chart_mem_maximalAtlas x
  have hc (x : Ambient) : x ∈ χ.source := trivial
  have hid {x : Ambient} (r : TangentSpace I x) : differential hχ (hc x) r = (r : Ambient) := by
    change mfderiv I I (id : Ambient → Ambient) x r = _
    rw [mfderiv_id]
    rfl
  have hh : vectorCoords χ X =ᶠ[𝓝 x] V := by
    filter_upwards [h.open_U.eventually_mem hx] with y hy
    change vectorCoords χ X (χ y) = V y
    rw [vectorCoords_apply hχ (hc _),hid,he y hy]
  have H := (level h).metric.toSmoothMetric.vectorDerivative_inChart hχ (hc x) hd v
  rw [hid,hid,hid,Temporal.Interior.coefficients_refl,he x hx] at H
  exact H.trans (by
    change fderiv ℝ (vectorCoords χ X) x v + _ = _
    rw [hh.fderiv_eq]
    rfl)

theorem normal_derivative (hx : x ∈ U c (plus f)) (v : Ambient) :
    (level h).metric.vectorDerivative N x v = Propagation.normalDerivative c g (plus f) x v :=
  vector_eq h hx (((level h).smooth_normal.contMDiffAt
    (h.open_U.mem_nhds hx)).mdifferentiableAt (by simp)) (fun _ hy => normal_eq h hy) v

theorem gradient_derivative (hx : x ∈ U c (plus f)) (v : Ambient) :
    (level h).metric.vectorDerivative (gradient I (Local.ambient g) a) x v =
      Continuity.derivative g (Propagation.gradient c g (plus f)) x v :=
  vector_eq h hx (((Optical.smooth_gradient (level h).metric.toSmoothMetric h.open_U
    (level h).smooth_lapse).contMDiffAt (h.open_U.mem_nhds hx)).mdifferentiableAt
      (by simp)) (fun _ hy => gradient_eq h hy) v

theorem theta_eq (hx : x ∈ U c (plus f)) (v z : Ambient) :
    (level h).theta x v z = Propagation.shape c g (plus f) x v z := by
  rw [LocalLevels.Data.theta_apply,projection_eq h hx,projection_eq h hx,normal_derivative h hx]
  rfl

end Curvature.Initial.PrefixTilt.Model
