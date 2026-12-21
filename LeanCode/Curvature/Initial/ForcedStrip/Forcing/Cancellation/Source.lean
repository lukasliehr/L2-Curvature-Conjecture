import Curvature.Initial.ForcedStrip.Forcing.Cancellation.Derivative
import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.Metric
import Curvature.Initial.ForcedStrip.VectorTrace.Continuity.Tensor

/-!
# Splitting the first lapse source before differentiation

For `st:initial-angular:r-forcing`, the derivative of k(N,W)
differentiates both vector slots. The connection corrections leave
the covariant derivative of k in the same combined tensor as Ricci.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open VectorTrace (covTwo)
open Low (kArray)

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} {f l : Ambient → ℝ} (H : Datum τ CL ε g k F) (d : Direction w)
    (hx : x ∈ F.inside w)

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "a" => F.a g w
local notation "v" => F.v w g d
local notation "p" => F.dP g w (F.a g w)
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "U" => F.vectorN g w W
local notation "Δ" => F.laplaceP g w
local notation "Dₙ" => F.nScalar g w
local notation "E" => F.laplaceP g w (F.a g w)
local notation "L" => (fun y => (F.a g w y)⁻¹)

include H

theorem combined_smooth (w : Sphere) :
    ContDiffOn ℝ ∞ (combined F g k w) (F.S w) := by
  have hk : Regular (F.S w) (kArray k) :=
    fun _ _ => ⟨univ,_,isOpen_univ,trivial,(FirstNormal.smooth_kArray H).contDiffOn,
      fun _ _ => rfl⟩
  have hn := ((H.inverse.joint_N H.ambient).restrict w).smooth
  have hd := VectorTrace.smooth_tensorD_along H hk hn
  have hr := contDiffOn_univ.mp (Local.of_radius H.ambient.data).patch.chart.smooth_ricci
  exact (VectorTrace.covTwoL.contDiff.comp_contDiffOn hd).add hr.contDiffOn

theorem J_smooth : ContDiffOn ℝ ∞ (J F g k w d) (F.S w) := by
  have ha := ((H.inverse.joint_a H.ambient).restrict w).smooth.inv
    (fun z hz => (H.inverse.a_pos H.ambient.data.positive w hz).ne')
  have hn := ((H.inverse.joint_N H.ambient).restrict w).smooth
  have hw := (H.inverse.regular_W H.ambient d).smooth
  have hq := (((H.inverse.joint_q H.ambient).restrict w).differential (F.unique w)).smooth
  have hk := ((H.joint_kNN.restrict w).differential (F.unique w)).smooth
  have ht := ((combined_smooth H w).clm_apply hn).clm_apply hw
  exact (((contDiffOn_const.mul ha).mul (hq.clm_apply hw)).add
    (hk.clm_apply hw)).add (contDiffOn_const.mul ht)

include hx

theorem N_kNW :
    Dₙ (F.kNW g k w d) x = covTwo (F.tensorN g w (kArray k) x) (N x) (W x) +
      form (k x) (F.alpha g w x) (W x) + form (k x) (N x) (U x) := by
  have hk := (contDiffOn_univ.mp
    (RicciCoordinates.field_regular H.ambient.data.tensor.contDiffOn)).differentiable (by simp) x
  have hn := (((H.inverse.joint_N H.ambient).restrict w).smooth.differentiableOn
    (by simp) _ hx.1).hasFDerivWithinAt
  have hw := ((H.inverse.regular_W H.ambient d).smooth.differentiableOn
    (by simp) _ hx.1).hasFDerivWithinAt
  have he := ((hk.hasFDerivAt.hasFDerivWithinAt.clm_apply hn).clm_apply hw).fderivWithin
    (F.unique w x hx.1)
  have hh := DFunLike.congr_fun he (N x)
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply] at hh
  rw [F.nScalar_eq H.ambient.data.positive]
  refine hh.trans ?_
  rw [Phase.tensorN,FirstNormal.derivative_kArray H hx.1,Chart.formD_apply hk,
    Phase.alpha,Phase.vectorN,Phase.vectorN,Phase.vectorD,Phase.vectorD]
  simp only [field,map_add,add_apply]
  ring

theorem L_v :
    F.L g w v x = -((a x)⁻¹)^2 * v x * E x + J F g k w d x + P F g k w d x := by
  rw [H.first_variation d hx,H.first_expanded d hx,H.first_normalK d hx,N_kNW H d hx,
    FirstNormal.W_lapse H d hx.1]
  simp only [J,P,h,combined,add_apply]
  ring

end Curvature.Initial.ForcedStrip.Forcing
