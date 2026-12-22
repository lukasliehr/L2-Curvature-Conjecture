import Curvature.Initial.FarPacket.Pair
import Curvature.Initial.FarTransfer

/-!
# Restoring the profile size in Cartesian volume

The second normalized amplitude incorporates the density, while
the first uses only the profile itself. Both use the same spatial
operator normalization.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.FarPacket
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field Ambient)
open PacketInput (Parameters Input Word)
open Inversion (Seed Amplitude)
open WordDerivatives (amplitude)
open SmoothProfile (Sizes)
open ScalarAssembly (Partitions P1 P2 P3 P5 Tangent band width AngleSupport BallSupport cap K₁)
open Optical.NormalData (plus)
open Differentiate (normalization)
open DiagonalCaps (Side Caps)
open Bounds (Bounded)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {P : Parameters} {ε B c Λ : ℝ} (D : Input P ε) (W : Word)

open CompactPair (output)
open ScalarAssembly (rho pair)

variable (hb : Bounded (amplitude D W)) {A : Caps}

theorem left_eq (s : Side A) (f : s.inputs) :
    D.phase.T plus hb (s.includeInput f) =
      W.V ε • output s D.geometry (left D W).b.value f := by
  rw [CapSupply.normalized]
  funext x
  change output s D.geometry (amplitude D W) f x = (W.V ε : ℂ) * output s D.geometry (left D W).b.value f x
  rw [
    scale_output D s (fun _ => (W.V ε)⁻¹) (left D W).value]
  rw [Complex.ofReal_inv,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (pos D W).ne')]

theorem right_eq (s : Side A) (f : s.inputs) (x : Space) :
    (rho D.g x:ℂ) * D.phase.T plus hb (s.includeInput f) x =
      (W.V ε:ℂ) * output s D.geometry (right D W).b.value f x := by
  rw [CapSupply.normalized,
    scale_output D s (fun _ => (W.V ε)⁻¹) (right D W).value,
    Complex.ofReal_inv,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (pos D W).ne')]
  have he (z : Space × Sphere) :
      amplitude D (withρ W) z = (rho D.g z.1:ℂ) * amplitude D W z := by
    rw [amp_withρ,mul_comm]
  rw [scale_output D s (rho D.g) he]
  rfl

variable (N : Partitions) (T : DiagonalCaps.Pair A)
    (hs : P.C * ε ≤ N.margin / 64)
    (hd : N.margin ≤ ‖T.left.center.val + T.right.center.val‖)
    (hsep : A.c * A.scale ≤ N.margin * T.distance / 8)

def pairCost (P : Parameters) (W : Word) (Cn : ℝ) :=
  12 * Cn * profileCost P W ^ 2

include hs hd hsep in
theorem pair_bound {Cn : ℝ} (hc : 1 ≤ Cn)
    (hnear : NearSupply.Bound (params P W N B) Cn (NearSupply.separation (params P W N B)))
    (hB : A.C₀ = B) (hC : A.c = N.C) (f : T.left.inputs) (g : T.right.inputs) :
    ‖pair (D.phase.T plus hb (T.left.includeInput f))
      (D.phase.T plus hb (T.right.includeInput g))‖ ≤
      pairCost P W Cn * W.V ε * ε * K₁ A.Λ T.distance * ‖f.val‖ * ‖g.val‖ := by
  let Q := pairData D W N T hs hd hsep
  have ht := tests D W N T hs hd hsep hB hC
  have hh := (hnear Q ht (NearSupply.separated ht) f g).2.2
  have hk := FarTransfer.factor (P := Q) (V := W.V ε) rfl (W.size D.small) hc
  rw [FarTransfer.measure D (left_eq D W hb T.left f) (right_eq D W hb T.right g)]
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
  rw [← mul_assoc,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (norm_nonneg _)) (norm_nonneg _)

end Curvature.Initial.FarPacket
