import Curvature.Initial.ForcedStrip.Forcing.Products.Expansion
import Curvature.Initial.ForcedStrip.Forcing.Velocity.Identity

/-!
# Separating the three weak products in NP

Lemma 49.16 (`st:initial-angular:r-forcing`). Both terms from
differentiating the last slot of k(N,U) retain the coefficient 2.
Only the derivative of q in the trace term has coefficient -1.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat form_symm)
open Continuity (length frame)
open VectorTrace VectorTrace.Elliptic
open Norms (magnitude)
open Low (vectorSize kArray)
open LapseMultipliers (length_sq)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "W" => F.W w g d
local notation "v₁" => F.v w g d
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w
local notation "α" => F.alpha g w
local notation "p" => F.dP g w (F.a g w)
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "U" => F.vectorN g w W
local notation "Dₙ" => F.nScalar g w
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

def Pstrong (F : Phase) (g k : Field) (w : Sphere) (d : Direction w) (x : Ambient) :=
  Products.expanded (F := F) (g := g) (k := k) d x (remainder F g w d x)

include H

theorem P_normal (hx : x ∈ F.inside w) :
    Dₙ (P F g k w d) x = Pstrong F g k w d x +
      2 * (-form (g x) ((a x)⁻¹ • sharp (g x) (kArray k x) (N x)) (F.dP g w r x) +
        ((a x)⁻¹ * form (k x) (N x) (W x)) * Dₙ q x) -
      ((a x)⁻¹ * F.H₁ w g d x) * Dₙ q x := by
  let R := remainder F g w d x
  let u := F.vectorN g w U x
  have he : Products.rate F g w (kArray k) N U x u =
      Products.rate F g w (kArray k) N U x R +
      (-form (g x) ((a x)⁻¹ • sharp (g x) (kArray k x) (N x)) (F.dP g w r x) +
        ((a x)⁻¹ * form (k x) (N x) (W x)) * Dₙ q x) := by
    unfold u R Products.rate
    rw [velocity_eq H d hx.1,map_smul,smul_apply,smul_eq_mul,
      sharp_pair (H.ambient.data.positive x)]
    simp only [map_add,map_smul,smul_eq_mul,FirstNormal.covTwo_k,field]
    ring
  rw [Products.raw H d hx,Pstrong,Products.expanded,Products.expanded]
  unfold u R at he
  rw [he,Products.strong,Products.strong,mul_add (2:ℝ) (Products.rate F g w (kArray k) N U x _)]
  rw [← add_assoc]

end Curvature.Initial.ForcedStrip.Forcing
