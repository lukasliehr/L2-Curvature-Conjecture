import Curvature.Initial.ForcedStrip.Forcing.Joint.Bounds

/-!
# Differentiating the combined first source

Lemma 49.16 (`st:initial-angular:r-forcing`), part 3. The scalar
bracket applies to both transport terms and the joint constraint
identity to the tensor term. The divergence terms and the two
differentiated constraint defects remain separate on the closed strip.
-/


open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} (H : Datum τ CL ε g k F) (d : Direction w)

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "a" => F.a g w
local notation "q" => F.q g w
local notation "K" => F.kNN g k w
local notation "Dₙ" => F.nScalar g w
local notation "S" => F.S w
local notation "Y" => bracket F g w d
local notation "Q" => F.nScalar g w (F.q g w)
local notation "Dₓ" => fderivWithin ℝ

include H

private theorem product_rule (hx : x ∈ S) {f l t : Ambient → ℝ}
    (hf : DifferentiableWithinAt ℝ f S x) (hl : DifferentiableWithinAt ℝ l S x)
    (ht : DifferentiableWithinAt ℝ t S x) :
    Dₙ (fun y => -2 * (a y)⁻¹ * f y + l y + 2 * t y) x =
      2 * (a x)⁻¹^2 * q x * f x - 2 * ((a x)⁻¹ * Dₙ f x) +
        Dₙ l x + 2 * Dₙ t x := by
  have ha := ((H.inverse.joint_a H.ambient).restrict w).smooth.differentiableOn
    (by simp) _ hx
  have hi := (hasDerivAt_inv (H.inverse.a_pos H.ambient.data.positive w hx).ne').comp_hasFDerivWithinAt x
    ha.hasFDerivWithinAt
  have hs := F.unique w x hx
  have hd : Dₓ (fun y => (a y)⁻¹) S x = -((a x)^2)⁻¹ • Dₓ a S x := hi.fderivWithin hs
  have hv : DifferentiableWithinAt ℝ (fun y => (a y)⁻¹) S x := hi.differentiableWithinAt
  have hu : DifferentiableWithinAt ℝ (fun y => -2 * (a y)⁻¹) S x :=
    (differentiableWithinAt_const _).mul hv
  have huf : DifferentiableWithinAt ℝ (fun y => -2 * (a y)⁻¹ * f y) S x := hu.mul hf
  have hr : DifferentiableWithinAt ℝ (fun y => -2 * (a y)⁻¹ * f y + l y) S x :=
    (hu.mul hf).add hl
  have hb : DifferentiableWithinAt ℝ (fun y => 2 * t y) S x := (differentiableWithinAt_const _).mul ht
  simp only [Phase.q,F.nScalar_eq H.ambient.data.positive]
  rw [fderivWithin_fun_add hs hr hb,
    fderivWithin_fun_add hs huf hl,fderivWithin_fun_mul hs hu hf,
    fderivWithin_fun_mul hs (differentiableWithinAt_const (2:ℝ)) ht,
    fderivWithin_fun_mul hs (differentiableWithinAt_const (-2:ℝ)) hv,
    hd]
  simp only [add_apply,smul_apply,smul_eq_mul,fderivWithin_const_apply,zero_apply,inv_pow]
  ring

theorem N_J (hx : x ∈ S) :
    Dₙ (J F g k w d) x =
      2 * (a x)⁻¹^2 * q x * Dₓ q S x (W x) -
      2 * (F.divP g w (fun y => Q y • ((a y)⁻¹ • W y)) x -
        ((a x)⁻¹ * F.H₁ w g d x - 3 * (a x)⁻¹^2 * h F g w d x) * Q x +
        (a x)⁻¹ * form (g x) (Y x) (F.dP g w q x)) +
      (F.divP g w (fun y => Dₙ K y • W y) x -
        F.divP g w W x * Dₙ K x + Dₓ K S x (Y x)) +
      2 * (-F.divP g w (etaFlux F g k w d) x + jointResidual F g k w x (W x) +
        jointCorrection F g k w d x + Annulus.covJ g k x (N x) (W x) +
        (1/2:ℝ) * fderiv ℝ (Annulus.E g k) x (W x)) := by
  have hq := Joint.smooth_W_action H d ((H.inverse.joint_q H.ambient).restrict w).smooth
  have hk : ContDiffOn ℝ ∞ (fun y => Dₓ K S y (W y)) S :=
    Joint.smooth_W_action H d (H.joint_kNN.restrict w).smooth
  have hn := ((H.inverse.joint_N H.ambient).restrict w).smooth
  have hw := (H.inverse.regular_W H.ambient d).smooth
  have ht := ((combined_smooth H w).clm_apply hn).clm_apply hw
  refine (product_rule H hx (hq.differentiableOn (by simp) _ hx)
    (hk.differentiableOn (by simp) _ hx) (ht.differentiableOn (by simp) _ hx)).trans ?_
  rw [L_N_Wq_closed H d hx,divP_LW_closed H d hx,N_WK_closed H d hx,N_combined_closed H d hx]

end Curvature.Initial.ForcedStrip.Forcing
