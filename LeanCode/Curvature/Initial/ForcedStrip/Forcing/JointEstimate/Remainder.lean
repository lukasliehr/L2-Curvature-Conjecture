import Curvature.Initial.ForcedStrip.Forcing.JointEstimate.QFlux
import Curvature.Initial.ForcedStrip.Forcing.JointEstimate.StrongFlux

/-!
# Separating the products from the three divergences

Lemma 49.16 (`st:initial-angular:r-forcing`). In the normal derivative
of J the two coefficients multiplying Q are estimated by weak pairing.
The term involving the constraint defects has compact support. The
remaining smooth scalar only needs the first spatial norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (frame length dV times ricciLength)
open Low (vectorSize kArray)
open Norms (timeMeasure timeLp timeSup leafLp mixedLp magnitude leafH mixedH stripLp
  stripSup componentsH components mixedComponents)
open Phase (coordinate)
open FirstNormal.Bulk (Estimate W_continuous)
open VectorTrace.Elliptic (normal_length form_le linear_le)

set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} {s : ℝ} (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)

namespace JointEstimate

def remainder (F : Phase) (g k : Field) (w : Sphere) (d : Direction w) (x : Ambient) :=
  2 * (F.a g w x)⁻¹^2 * F.q g w x * fderivWithin ℝ (F.q g w) (F.S w) x (F.W w g d x) -
  2 * ((F.a g w x)⁻¹ * form (g x) (bracket F g w d x) (F.dP g w (F.q g w) x)) -
  F.divP g w (F.W w g d) x * F.nScalar g w (F.kNN g k w) x +
  fderivWithin ℝ (F.kNN g k w) (F.S w) x (bracket F g w d x) +
  2 * (jointResidual F g k w x (F.W w g d x) + jointCorrection F g k w d x)

local notation "S" => F.S w
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "a" => F.a g w
local notation "q" => F.q g w
local notation "Q" => F.nScalar g w (F.q g w)
local notation "p" => F.dP g w (F.a g w)
local notation "K" => F.kNN g k w
local notation "Y" => bracket F g w d
local notation "θ" => F.thetaArray g w
local notation "C" => ENNReal.ofReal CL
local notation "A" => ENNReal.ofReal (CL*ε)
local notation "δ" => ENNReal.ofReal ε
local notation "M" => F.M₁ w g d
local notation "B" => (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)
local notation "D" => ENNReal.ofReal (FirstNormal.derivativeCost CL)

local notation "R" => remainder F g k w d
local notation "E₀" => etaFlux F g k w d
local notation "J₀" => J F g k w d
local notation "U" => qFlux F g w d
local notation "V" => kFlux F g k w d

include H

theorem expansion (hx : x ∈ S) :
    F.nScalar g w J₀ x = R x + defects F g k w d x +
      F.divP g w V x - 2 * F.divP g w E₀ x - 2 * F.divP g w U x +
      2 * ((a x)⁻¹ * F.H₁ w g d x * Q x) -
      6 * ((a x)⁻¹^2 * h F g w d x * Q x) := by
  rw [N_J H d hx,show V = fun y => F.nScalar g w K y • W y from rfl,
    show U = fun y => Q y • ((a y)⁻¹ • W y) from rfl,defects,remainder]
  ring

theorem defects_smooth : ContDiffOn ℝ ∞ (defects F g k w d) S := by
  have hw := (H.inverse.regular_W H.ambient d).smooth
  have hn := ((H.inverse.joint_N H.ambient).restrict w).smooth
  have hc := (((H.ambient.joint_connection F).restrict w).smooth.clm_apply hn).clm_apply hw
  have hj := Joint.smooth_momentum H
  have hm := ((hj.fderiv_right (m := ∞) (by simp)).contDiffOn.clm_apply hn).inner ℝ hw
  have he := ((Joint.smooth_energy H).fderiv_right (m := ∞) (by simp)).contDiffOn.clm_apply hw
  exact (contDiffOn_const.mul (hm.sub (hj.contDiffOn.inner ℝ hc))).add he

theorem remainder_smooth : ContDiffOn ℝ ∞ R S := by
  have hx := (Joint.smooth_n H (J_smooth H d)).sub (defects_smooth H d)
  have hk := divP_smooth H (regular_kFlux H d)
  have he := divP_smooth H (Joint.regular_flux H d)
  have hu := divP_smooth H (regular_qFlux H d)
  have hl := Joint.smooth_inv H w
  have ht := (First.H₁_regular H d).smooth
  have hq := (regular_Q H w).smooth
  have hh : ContDiffOn ℝ ∞ (h F g w d) S :=
    ((((H.ambient.joint_form F).restrict w).apply (H.inverse.regular_W H.ambient d)).apply
      ((H.inverse.joint_dP_a H.ambient).restrict w)).smooth
  have h₂ := contDiffOn_const (s := S) (𝕜 := ℝ) (n := ∞) (c := (2:ℝ))
  have h₆ := contDiffOn_const (s := S) (𝕜 := ℝ) (n := ∞) (c := (6:ℝ))
  refine (((((hx.sub hk).add (h₂.mul he)).add (h₂.mul hu)).sub
    (h₂.mul ((hl.mul ht).mul hq))).add (h₆.mul (((hl.pow 2).mul hh).mul hq))).congr ?_
  intro x hz
  rw [expansion H d hz]
  ring

end JointEstimate
end Curvature.Initial.ForcedStrip.Forcing
