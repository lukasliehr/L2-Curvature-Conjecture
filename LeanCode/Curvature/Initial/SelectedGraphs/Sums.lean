import Curvature.Initial.SelectedGraphs.Geometry

/-!
# The sums required for the auxiliary and physical fields
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedGraphs
open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient Label Plane)
open Inversion (Seed)
open SelectedStrip (Preparation)
open StripSelection (Frame phase)
open CutoffData (U R)
open NormalPacket (Member)
open ForcedStrip (Datum)
open SelectedCartesian (da dN dTheta)
open ShellPointwise (errors gradLength dPa)
open Continuity (dV)
open Bounds (GraphData)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Choices} {A : Setup c} {p : Parameters A} {P : Preparation p}
    {φ : CutoffData.Spatial} {D : CutoffInput p} {S : Member P D} {B : Frame}

open PacketInput (H2real)
open DiagonalCaps (H1real)
open SelectedCartesian (firstLength secondLength)
open SelectedTheta (thetaLength nablaThetaLength)
open Sobolev (classicalGradient)
open ForcedStrip.Low (symbolLength)

variable {u : Seed} {g h : Field} {ε L : ℝ}

def geometric (r : GraphData g u) (w : Sphere) :=
  eLpNorm (SelectedLog.mixed r.toRegular w (r.phase w).logA) 2 (dV g) +
    r.M w 2 (gradLength r.toRegular (r.phase w).logA) +
    eLpNorm (nablaThetaLength r.toRegular w) 2 (dV g) +
    eLpNorm (thetaLength r.toRegular w) 2 (dV g) +
    eLpNorm (gradLength r.toRegular (r.phase w).logA) 2 (dV g) +
    eLpNorm (gradLength r.toRegular (r.phase w).logA) 4 (dV g) +
    eLpNorm (thetaLength r.toRegular w) 4 (dV g) +
    eLpNorm (SelectedLog.angular r.toRegular w) 2 (dV g) +
    eLpNorm (firstLength r.cartesian (r.N w)) 4 (dV g) +
    eLpNorm (symbolLength g) 4 (dV g)

structure Directional (r : GraphData g u) (R : GraphData h u) (w : Sphere) (L ε : ℝ) : Prop where
  lapse : ∀ x, ENNReal.ofReal |r.a w x-1| + ‖da r.toRegular w x‖ₑ +
    eLpNorm (firstLength r.cartesian (r.N w)) 2 (dV g) +
    eLpNorm (secondLength r.cartesian (r.N w)) 2 (dV g) ≤ ENNReal.ofReal (L*ε)
  cartesian : H2real (fun x => r.N w x - w.val) +
    eLpNorm (classicalGradient (r.N w)) 4 volume ≤ ENNReal.ofReal (L*ε)
  normal : ∀ x, ‖r.N w x - w.val‖ + ‖dN r.toRegular w x‖ ≤ L*ε
  hessian : ∀ x, ShellPointwise.hessian r.toRegular w x ≤ L
  angular : H1real (da r.toRegular w) + H1real (dN r.toRegular w) +
    H1real (dTheta r.toRegular w) ≤ ENNReal.ofReal (L*ε)
  geometry : geometric r w ≤ ENNReal.ofReal (L*ε)
  physical : ∀ x, errors R.toRegular w x ≤ L*ε
  trace : H1real (classicalGradient (R.N w)) + H1real (dTheta R.toRegular w) +
    R.M w 2 (dPa R.toRegular w) ≤ ENNReal.ofReal (L*ε)

theorem sums (L ε : ℝ) :
    let b := ENNReal.ofReal (L*ε)
    let d := ENNReal.ofReal (16*L*ε)
    b+b ≤ d ∧ b+b+b ≤ d ∧ b+b+b+b ≤ d ∧ b+b+b+b+b+b+b+b+b+b ≤ d := by
  dsimp only
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16), ENNReal.ofReal_ofNat]
  generalize ENNReal.ofReal (L*ε) = b
  refine ⟨?_,?_,?_,?_⟩
  · exact (show b+b = 2*b by ring).trans_le (mul_le_mul_left (by norm_num) _)
  · exact (show b+b+b = 3*b by ring).trans_le (mul_le_mul_left (by norm_num) _)
  · exact (show b+b+b+b = 4*b by ring).trans_le (mul_le_mul_left (by norm_num) _)
  · exact (show b+b+b+b+b+b+b+b+b+b = 10*b by ring).trans_le (mul_le_mul_left (by norm_num) _)

end Curvature.Initial.SelectedGraphs
