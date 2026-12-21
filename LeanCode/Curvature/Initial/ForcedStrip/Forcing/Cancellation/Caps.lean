import Curvature.Initial.ForcedStrip.Forcing.Cancellation
import Curvature.Initial.ForcedStrip.Forcing.First.Closed
import Curvature.Initial.ForcedStrip.Forcing.Joint.Caps

/-!
# The scalar forcing identities on both caps

For `st:initial-angular:r-forcing`, extend the two identities through
the actual graph faces. First identify the Laplacian with the divergence
of the projected gradient by continuity. The smoothness of P then
follows from the closed first lapse equation.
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

local notation "O" => F.S w
local notation "J₀" => J F g k w d
local notation "P₀" => P F g k w d

include H

theorem divP_dP_closed (hf : Regular O f) (hy : x ∈ O) :
    F.divP g w (F.dP g w f) x = Δ f x :=
  FirstNormal.closed_eq (divP_smooth H (VectorTrace.regular_dP H hf)).continuousOn
    (First.laplace_continuous H hf)
    (fun _ hz => divP_dP H hz (hf.smooth.mono (fun _ hm => hm.1))) hy

theorem laplace_smooth (hf : Regular O f) : ContDiffOn ℝ ∞ (Δ f) O :=
  (divP_smooth H (VectorTrace.regular_dP H hf)).congr
    (fun _ hy => (divP_dP_closed H hf hy).symm)

theorem P_smooth : ContDiffOn ℝ ∞ P₀ O := by
  have ha := (H.inverse.joint_a H.ambient).restrict w
  have hv := H.inverse.regular_v H.ambient d
  have hi := Joint.smooth_inv H w
  have hd := (Joint.smooth_n H hv.smooth).sub (hi.mul (laplace_smooth H hv))
  have he := ((hi.pow 2).mul hv.smooth).mul (laplace_smooth H ha)
  refine ((hd.add he).sub (J_smooth H d)).congr ?_
  intro y hy
  change P₀ y = F.L g w v y + First.principal F g w d y - J₀ y
  rw [First.L_eq H d hy]
  ring

theorem N_E_closed (hy : x ∈ O) :
    Dₙ E x = F.divP g w (F.dP g w q) x + (a x)⁻¹ * F.divP g w (flux F g w a) x -
      F.H g w x * E x + 2 * (a x)⁻¹ * form (g x) (p x) (F.dP g w q x) +
      (a x)⁻¹ * q x * E x := by
  have ha := (H.inverse.joint_a H.ambient).restrict w
  have hq := (H.inverse.joint_q H.ambient).restrict w
  have hp := (H.inverse.joint_dP_a H.ambient).restrict w
  have he := laplace_smooth H ha
  have hd := VectorTrace.regular_dP H hq
  have hi := First.inv_continuous H w
  have hh := ((H.inverse.joint_H H.ambient).restrict w).smooth.continuousOn
  have hg := ((H.ambient.joint_form F).restrict w).smooth.continuousOn
  have hf := (divP_smooth H (flux_regular H ha)).continuousOn
  have hu := he.continuousOn
  have ht := (hg.clm_apply hp.smooth.continuousOn).clm_apply hd.smooth.continuousOn
  refine FirstNormal.closed_eq (Joint.smooth_n H he).continuousOn
    (((((divP_smooth H hd).continuousOn.add (hi.mul hf)).sub (hh.mul hu)).add
      ((continuousOn_const.mul hi).mul ht)).add ((hi.mul hq.smooth.continuousOn).mul hu))
    ?_ hy
  exact fun _ hz => N_E H hz

theorem L_r_closed (hy : x ∈ O) :
    F.L g w r x =
      -((a x)⁻¹)^2 * (q x + a x * F.H g w x) * Δ v x +
      ((a x)⁻¹)^2 * F.divP g w (flux F g w v) x +
      2 * ((a x)⁻¹)^2 * form (g x) (p x) (F.dP g w r x) +
      2 * ((a x)⁻¹)^3 * q x * v x * E x - ((a x)⁻¹)^2 * v x * Dₙ E x +
      Dₙ J₀ x + Dₙ P₀ x := by
  have ha := (H.inverse.joint_a H.ambient).restrict w
  have hv := H.inverse.regular_v H.ambient d
  have hr := H.inverse.regular_r H.ambient d
  have hq := ((H.inverse.joint_q H.ambient).restrict w).smooth.continuousOn
  have hp := ((H.inverse.joint_dP_a H.ambient).restrict w).smooth.continuousOn
  have he := laplace_smooth H ha
  have hi := First.inv_continuous H w
  have hi₂ := hi.pow 2
  have hh := ((H.inverse.joint_H H.ambient).restrict w).smooth.continuousOn
  have hg := ((H.ambient.joint_form F).restrict w).smooth.continuousOn
  have hf := (divP_smooth H (flux_regular H hv)).continuousOn
  have ht := (hg.clm_apply hp).clm_apply (VectorTrace.regular_dP H hr).smooth.continuousOn
  have hu := hv.smooth.continuousOn
  have hz := ((hi₂.neg.mul (hq.add (ha.smooth.continuousOn.mul hh))).mul
    (First.laplace_continuous H hv)).add (hi₂.mul hf)
  refine FirstNormal.closed_eq (First.L_continuous H hr)
    (((((hz.add ((continuousOn_const.mul hi₂).mul ht)).add
      ((((continuousOn_const.mul (hi.pow 3)).mul hq).mul hu).mul he.continuousOn)).sub
      ((hi₂.mul hu).mul (Joint.smooth_n H he).continuousOn)).add
      (Joint.smooth_n H (J_smooth H d)).continuousOn).add
      (Joint.smooth_n H (P_smooth H d)).continuousOn)
    ?_ hy
  exact fun _ ht => L_r H d ht

end Curvature.Initial.ForcedStrip.Forcing
