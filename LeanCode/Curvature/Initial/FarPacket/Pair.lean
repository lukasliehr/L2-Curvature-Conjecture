import Curvature.Initial.FarPacket.Tests
import Curvature.Initial.FarGeometry
import Curvature.Initial.FarSkew

/-!
# Construction of both sides of the physical cap pair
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

variable (N : Partitions) {A : Caps} (T : DiagonalCaps.Pair A)
    (hs : P.C * ε ≤ N.margin / 64)
    (hd : N.margin ≤ ‖T.left.center.val + T.right.center.val‖)
    (hsep : A.c * A.scale ≤ N.margin * T.distance / 8)

theorem margin_mem (N : Partitions) : N.margin ∈ Ioc (0:ℝ) 1 := by
  refine ⟨N.margin_pos,?_⟩
  rw [Partitions.margin,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [N.threshold.2]⟩

def pairData : StructuredSymbol.Pair where
  G := D.geometry
  caps := A
  pair := T
  ε := ε
  C₁ := P.C
  Ctr := P.C
  c₀ := N.margin^2/64
  c₁ := N.margin^2/2048
  c₂ := 8
  ε_pos := D.small.1
  ε_le := D.small.2
  C₁_ge := P.one
  g2 := D.g2
  g3 := D.g3
  g4 := D.g4
  g5 := D.g5
  g6 := D.g6
  p3 := FarGeometry.p3 D T (margin_mem N) hs hd hsep
  b := (left D W).b
  c := (right D W).b
  D := profileCost P W
  E := E P W ε
  size := profile_one P W
  nonneg := div_nonneg (mul_nonneg (zero_le_one.trans (profile_one P W)) D.small.1.le)
    (pos D W).le
  S1_b := (left D W).first
  S1_c := (right D W).first
  S3_b := (left D W).third
  S3_c := (right D W).third
  metric_smooth := D.graph.metric.smooth
  phase_smooth := D.graph.smooth
  b_smooth := (left D W).smooth
  c_smooth := (right D W).smooth

theorem tests (hB : A.C₀ = B) (hc : A.c = N.C) :
    NearSupply.For (params P W N B) (pairData D W N T hs hd hsep) := by
  subst B
  refine ⟨?_,rfl,hc,rfl,rfl,rfl,rfl,rfl,rfl⟩
  change CapTests.Tests _ (K P W A.C₀ N.C) (CapSupply.coCost A.C₀ N.C) (N.margin/4)
  rw [← hc]
  refine ⟨E_le D W,K_one ..,zero_lt_one.trans_le (CapSupply.coCost_one ..),
    cap_one D W T.left,cap_one D W T.right,CapSupply.side_C2 D T.left,
    CapSupply.side_C2 D T.right,(left D W).test T.left,(right D W).test T.right,
    FarGeometry.hessian D,div_pos N.margin_pos (by norm_num),
    FarSkew.transverse D T.left T.right (margin_mem N) hs hd hsep,?_⟩
  have hh := FarSkew.transverse D T.right T.left (margin_mem N) hs
    (by rw [add_comm]; exact hd) (by rw [dist_comm]; exact hsep)
  rw [dist_comm] at hh
  exact hh

end Curvature.Initial.FarPacket
