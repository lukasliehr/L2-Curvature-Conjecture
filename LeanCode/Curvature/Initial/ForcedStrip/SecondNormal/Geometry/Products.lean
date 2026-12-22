import Curvature.Initial.ForcedStrip.SecondNormal.Geometry.Basic

/-!
# Derivatives of the trace and the normal row

Lemma 49.26 (`st:initial-angular:Z-bounds`). Differentiate the
identities of the closed strip. The connection on a fixed test vector
cancels the correction in the derivative of the normal covector.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat form_symm)
open Continuity (frame length)
open VectorTrace VectorTrace.Elliptic
open Norms (magnitude)
open Low (vectorSize kArray)
open FirstNormal (outer outer_apply outer_length closed_eq)

set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

open FirstNormal (covTwo_product)

local notation "S" => F.S w
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "v₂" => F.secondLapse w g d
local notation "D" => F.T₁ w g d
local notation "T" => F.T₂ w g d
local notation "θ" => F.thetaArray g w
local notation "α" => F.alpha g w
local notation "α₁" => F.δα w g d 1
local notation "α₂" => F.δα w g d 2
local notation "L" => F.leafFrame g w
local notation "m" => normalForm F g w T
local notation "β" => B F g w d

local notation "K" => kArray k
local notation "Dₓ" => fderivWithin ℝ

include H

theorem h_derivative (hx : x ∈ S) (Y : Ambient) :
    Dₓ (VectorTrace.trace g T) S x Y =
      -Dₓ v₂ S x Y +
      2 * (covTwo (F.tensorD g w K x Y) (W x) (W x) +
        covTwo (K x) (F.vectorD g w W x Y) (W x) +
        covTwo (K x) (W x) (F.vectorD g w W x Y)) +
      2 * (covTwo (F.tensorD g w K x Y) (N x) (Z x) +
        covTwo (K x) (F.vectorD g w N x Y) (Z x) +
        covTwo (K x) (N x) (F.vectorD g w Z x Y)) := by
  let U := fun z => covTwo (K z) (W z) (W z)
  let V := fun z => covTwo (K z) (N z) (Z z)
  have hk := FirstNormal.Bulk.regular_k H w
  have hn := (H.inverse.joint_N H.ambient).restrict w
  have hw := H.inverse.regular_W H.ambient d
  have hz := H.inverse.regular_Z H.ambient d
  have hv := (H.inverse.regular_secondLapse H.ambient d).smooth.differentiableOn (by simp) _ hx
  have hu : Regular S U := ((hk.post covTwoL.contDiff).apply hw).apply hw
  have ht : Regular S V := ((hk.post covTwoL.contDiff).apply hn).apply hz
  have hu' := (hu.smooth.differentiableOn (by simp) _ hx).const_smul (2:ℝ)
  have ht' := (ht.smooth.differentiableOn (by simp) _ hx).const_smul (2:ℝ)
  have hh : EqOn (VectorTrace.trace g T) (-v₂ + (2:ℝ) • U + (2:ℝ) • V) S :=
    fun _ hy => h_eq H d hy
  have he := fderivWithin_congr (𝕜 := ℝ) hh (hh hx)
  have h₀ := F.unique w x hx
  rw [he,fderivWithin_add h₀ (hv.neg.add hu') ht',fderivWithin_add h₀ hv.neg hu',
    fderivWithin_neg h₀,fderivWithin_const_smul_field _ h₀,fderivWithin_const_smul_field _ h₀,
    add_apply,add_apply,neg_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  unfold U V
  rw [covTwo_product hk hw hw hx g,covTwo_product hk hn hz hx g]

theorem m_derivative (hx : x ∈ S) (Y V : Ambient) :
    covOne (F.tensorD g w m x Y) V =
      -2 * (covTwo (F.tensorD g w D x Y) (W x) V +
        covTwo (D x) (F.vectorD g w W x Y) V) -
      (covTwo (F.tensorD g w θ x Y) (Z x) V +
        covTwo (θ x) (F.vectorD g w Z x Y) V) := by
  let U := fun z => covTwo (D z) (W z) V
  let P := fun z => covTwo (θ z) (Z z) V
  let eval := (ContinuousLinearMap.apply ℝ ℝ V).comp covOneL
  have hm := regular_normalForm H (H.inverse.regular_T₂ H.ambient d)
  have ht := H.inverse.regular_T₁ H.ambient d
  have hθ := (H.inverse.joint_thetaArray H.ambient).restrict w
  have hw := H.inverse.regular_W H.ambient d
  have hz := H.inverse.regular_Z H.ambient d
  have hv := (JointRegular.constant (F := F) V).restrict w
  have hu : Regular S U := ((ht.post covTwoL.contDiff).apply hw).apply hv
  have hp : Regular S P := ((hθ.post covTwoL.contDiff).apply hz).apply hv
  have h₀ := F.unique w x hx
  have hd := (eval.hasFDerivAt.comp_hasFDerivWithinAt x
    (hm.smooth.differentiableOn (by simp) x hx).hasFDerivWithinAt).fderivWithin h₀
  have he : EqOn (eval ∘ m) ((-2:ℝ) • U - P) S := fun _ hy => m_eq H d hy V
  have hh := DFunLike.congr_fun (fderivWithin_congr (𝕜 := ℝ) he (he hx)) Y
  have hc : F.vectorD g w (fun _ => V) x Y = Chart.christoffel (field g) x Y V := by
    simp [Phase.vectorD]
  rw [hd,fderivWithin_sub h₀
    ((hu.smooth.differentiableOn (by simp) _ hx).const_smul (-2:ℝ))
    (hp.smooth.differentiableOn (by simp) _ hx),
    fderivWithin_const_smul_field _ h₀,sub_apply,smul_apply,smul_eq_mul] at hh
  unfold U P at hh
  rw [covTwo_product ht hw hv hx g,covTwo_product hθ hz hv hx g,hc] at hh
  change covOne (Dₓ m S x Y) V = _ at hh
  rw [covOne_tensorD,m_eq H d hx]
  linear_combination hh

theorem projected_column_le (hx : x ∈ S) (V : Ambient → Ambient) (i : Fin 2) :
    length (g x) (F.vectorD g w V x (L x i)) ≤ F.vectorPLength g w V x := by
  have ht := vectorD_length_le H hx (L x i) (F.frame_du w g H.inverse hx i) V
  rwa [leaf_length H hx,mul_one] at ht

end Curvature.Initial.ForcedStrip.SecondNormal
