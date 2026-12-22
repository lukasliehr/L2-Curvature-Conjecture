import Curvature.Initial.ScalarAssembly
import Curvature.Initial.DiagonalCaps

/-!
# Shared phase and graph for the scalar packet

Definition `st:fd085-1:inputs`, items (1) and (2). The scalar
comparison, the graph and the diagonal geometry use one metric
and one jointly smooth phase. The constants precede the input.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PacketInput
open Angular (Sphere Space planeAt)
open Inversion (Seed Sign p)
open Parabolic.Graph (Field Plane)
open Bounds (GraphData Profile State)
open ScalarAssembly (Phase Comparison)
open DiagonalCaps (Geometry)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


structure Parameters where
  C : ℝ
  ε₀ : ℝ
  one : 1 ≤ C
  range : ε₀ ∈ Ioc (0:ℝ) 1
  small : C * ε₀ ≤ 1/8

namespace Parameters
variable (P : Parameters)

theorem pos : 0 < P.C := zero_lt_one.trans_le P.one

def scalar : ScalarAssembly.Parameters :=
  ⟨3 * P.C,P.C,P.ε₀,mul_nonneg (by norm_num) P.pos.le,P.pos.le,P.range,
    P.small.trans (by norm_num)⟩

end Parameters

structure Base (P : Parameters) (ε : ℝ) where
  g : Field
  u : Seed
  graph : GraphData g u
  flat : ∀ x : Space, 3/2 ≤ ‖x‖ → g x = 1
  comparison : Comparison P.scalar ε (3/2) u
  determinant : ∀ (w : Sphere) (x : Space), 1/8 ≤ |(fderiv ℝ (Bounds.Φ u w) x).det|

namespace Base
variable {P : Parameters} {ε : ℝ} (D : Base P ε)
include D

theorem size : ε ∈ Ioc (0:ℝ) P.ε₀ := D.comparison.size
theorem small : ε ∈ Ioc (0:ℝ) 1 := ⟨D.size.1,D.size.2.trans P.range.2⟩
theorem bound : P.C * ε ≤ 1/8 :=
  (mul_le_mul_of_nonneg_left D.size.2 P.pos.le).trans P.small

theorem phase : Phase D.g D.u (3/2) := ⟨D.graph.toRegular,by norm_num,D.flat⟩

theorem prepared : Bounds.Prepared ε (3/2) D.g D.u :=
  D.phase.prepared D.small D.comparison.affine

def geometry : Geometry where
  R₀ := 3/2
  radius := by norm_num
  g := D.g
  u := D.u
  smooth_g := D.graph.metric.smooth.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  positive := D.graph.metric.positive
  elliptic := D.graph.comparable
  smooth := D.graph.smooth.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 4)
  regular w x := D.graph.regular x w
  flat := D.flat
  affine w x hx := sub_eq_zero.mp (D.comparison.affine x hx w)

theorem volume_eq : D.geometry.volumeG = Continuity.dV D.g := D.geometry.volume_eq

theorem same_phase (w : Sphere) : D.geometry.phase w = D.graph.phase w := rfl
theorem same_lapse (w : Sphere) : D.geometry.a w = D.graph.a w := rfl
theorem same_normal (w : Sphere) : D.geometry.N w = D.graph.N w := rfl
theorem same_theta (w : Sphere) : D.geometry.theta w = D.graph.theta w := rfl

theorem signed_exterior (σ : Sign) {x : Space} (hx : 3/2 ≤ ‖x‖) (w : Sphere) :
    p D.u σ (x,w) = ⟪x,w.val⟫ := Inversion.p_exterior D.prepared.data σ hx w

end Base

end Curvature.Initial.PacketInput
