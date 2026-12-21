import Curvature.Initial.ForcedStrip.Levels
import Curvature.Initial.ForcedStrip.Angular.Mixed
import Curvature.Initial.ForcedStrip.VectorTrace.Geometry.Tensor
import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Normal

/-!
# The projected Riccati equation in fixed Cartesian slots

Lemma 49.23 (`st:initial-angular:first-T`). Use constant vector fields
to compare the covariant derivative of the geometric second form with
the derivative of its Cartesian array. Only the two input slots of the
equation are projected. The derivative direction is the actual normal.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstTheta.Riccati
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open VectorTrace (covTwo covTwoL covTwo_tensorD)
open VectorTrace.Elliptic (covTwo_theta)

local notation "I" => 𝓘(ℝ,Ambient)
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {x : Ambient}

local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "θ" => F.thetaArray g w
local notation "P" => F.projection g w x
local notation "Γ" => Chart.christoffel (field g) x

theorem curvature_eq {U : Set Ambient} {u : Ambient → ℝ}
    (D : LocalLevels.Data (Local.ambient g) U u) (x v z r t : Ambient) :
    D.metric.four x v z r t = Chart.curvatureValue (field g) x v z r t := by
  have ha : OpenPartialHomeomorph.refl Ambient ∈ maximalAtlas I ∞ Ambient :=
    chart_mem_maximalAtlas x
  have he := D.metric.toSmoothMetric.four_inChart ha
    (show x ∈ (OpenPartialHomeomorph.refl Ambient).source from trivial) v z r t
  rw [Levels.differential_refl,Levels.differential_refl,Levels.differential_refl,
    Levels.differential_refl,Temporal.Interior.coefficients_refl] at he
  exact he

include H

theorem theta_slope (hx : x ∈ F.inside w) (X Y Z : Ambient) :
    fderiv ℝ (fun y => F.theta g w y X Y) x Z =
      covTwo (fderivWithin ℝ θ (F.S w) x Z) X Y := by
  let L := (ContinuousLinearMap.apply ℝ ℝ Y).comp
    ((ContinuousLinearMap.apply ℝ (Ambient →L[ℝ] ℝ) X).comp covTwoL)
  have he : (fun y => F.theta g w y X Y) = L ∘ θ := by
    funext y
    change F.theta g w y X Y = covTwo (θ y) X Y
    rw [covTwo_theta]
    rfl
  have ht := ((H.inverse.joint_thetaArray H.ambient).restrict w).smooth
  have hf := (ht.contDiffAt (F.strip_mem w hx)).differentiableAt (by simp)
  rw [he,(L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv,fderivWithin_of_mem_nhds (F.strip_mem w hx)]
  rfl

theorem normalTheta_eq (hx : x ∈ F.inside w) (X Y : Ambient) :
    let E := H.open_extension (F.open_inside w) Subset.rfl
    E.data.normalTheta x X Y = covTwo (F.tensorN g w θ x) X Y := by
  intro E
  let D := E.data
  let B (v : Ambient) : TangentField Ambient Ambient := fun _ => v
  have hb (v) : SmoothOn (B v) (F.inside w) :=
    Levels.section_smooth (F.open_inside w) (V := fun _ => v) contDiffOn_const
  have hd (v) :
      D.metric.toSmoothMetric.cov (LocalLevels.normal (Local.ambient g) (fun y => F.u (y,w)))
        (B v) x = Γ (N x) v := by
    change E.data.metric.vectorDerivative (B v) x
      (LocalLevels.normal (Local.ambient g) (fun y => F.u (y,w)) x) = _
    rw [E.normal_eq hx hx.1,E.vectorD_eq hx hx.1 (hb v) (Y := fun _ => v)
      (fun _ _ => rfl),Phase.vectorD,fderivWithin_const_apply,zero_apply,zero_add]
  have he : (fun y => D.theta y (B X y) (B Y y)) =ᶠ[𝓝 x] fun y => F.theta g w y X Y :=
    ((F.open_inside w).eventually_mem hx).mono fun _ hy => E.theta_eq hy hy.1 X Y
  have h := D.normalTheta_action (F.open_inside w) Subset.rfl hx (hb X) (hb Y)
  rw [hd,hd,act,Levels.model_du,he.fderiv_eq (𝕜 := ℝ),E.normal_eq hx hx.1,
    theta_slope H hx,E.theta_eq hx hx.1,E.theta_eq hx hx.1] at h
  rw [Phase.tensorN,covTwo_tensorD,covTwo_theta]
  exact h

theorem tangent_riccati (hx : x ∈ F.inside w) {X Y : Ambient}
    (hx' : F.du w x X = 0) (hy' : F.du w x Y = 0) :
    covTwo (F.tensorN g w θ x) X Y + (a x)⁻¹ * F.hessianP g w a x X Y +
      F.thetaSq g w x X Y + Chart.curvatureValue (field g) x (N x) X (N x) Y = 0 := by
  let E := H.open_extension (F.open_inside w) Subset.rfl
  let u := fun y => F.u (y,w)
  let p : LocalLevels.level (F.inside w) u (u x) := ⟨x,hx,rfl⟩
  letI := (E.data.embedded (u x)).charted
  have ht (r : Ambient) : mvfderiv I u x r = F.du w x r :=
    E.differential hx hx.1 E.data.smooth E.agrees _
  obtain ⟨V,rfl⟩ := (E.data.tangent_iff (u x) p X).mpr ((ht _).trans hx')
  obtain ⟨Z,rfl⟩ := (E.data.tangent_iff (u x) p Y).mpr ((ht _).trans hy')
  have ha : EqOn (LocalLevels.lapse (Local.ambient g) u) a (F.inside w ∩ F.S w) :=
    fun _ hy => E.lapse_eq hy.1 hy.2
  have hh := E.data.riccati (u x) p V Z
  rw [normalTheta_eq H hx,E.lapse_eq hx hx.1,
    E.leafHessian_eq H.inverse p hx.1 E.data.smooth_lapse ha,
    E.thetaSq_eq hx hx.1 (E.data.incl (u x) p V) (E.data.incl (u x) p Z),
    curvature_eq E.data,E.normal_eq hx hx.1] at hh
  exact hh

theorem projected (hx : x ∈ F.inside w) (X Y : Ambient) :
    covTwo (F.tensorN g w θ x) (P X) (P Y) +
      (a x)⁻¹ * (F.hessian g w a x (P X) (P Y) - F.q g w x * F.theta g w x X Y) +
      F.thetaSq g w x X Y + Chart.curvatureValue (field g) x (N x) (P X) (N x) (P Y) = 0 := by
  have ht (v) := F.projected_tangent w H.ambient.data.positive H.inverse hx.1 v
  have hp (v) := F.projection_idem w x v (H.inverse.unit H.ambient.data.positive w hx.1)
  have he := tangent_riccati H hx (ht X) (ht Y)
  rw [H.hessian_tangent hx.1 ((H.inverse.joint_a H.ambient).restrict w) (ht X) (ht Y)]
  simp only [Phase.thetaSq,Phase.shape,Phase.vectorDP,Phase.theta,hp,Phase.q] at he ⊢
  linear_combination he

end Curvature.Initial.ForcedStrip.FirstTheta.Riccati
