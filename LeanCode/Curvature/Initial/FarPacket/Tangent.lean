import Curvature.Initial.FarPacket.Caps
import Curvature.Initial.FarPacket.Pairing
import Curvature.Initial.FarPacket.Single

/-!
# Separated estimates for the actual fine pieces

Both Cartesian outputs belong to L² by the single cap estimate.
Nonzero inputs have occupied angular supports, so the two cap
centers have the prescribed margin from antipodality.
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

variable (N : Partitions) {L : ℕ} {C Cn : ℝ} (hb : Bounded (amplitude D W))
    (hB : 2 ≤ B) (hL : level N ≤ L) (hs : P.C * ε ≤ N.margin / 64)
    (hc : 1 ≤ Cn)
    (hnear : NearSupply.Bound (params P W N B) Cn (NearSupply.separation (params P W N B)))
    (hcost : pairCost P W Cn ≤ C) (h₁ : P1 D.phase plus hb N B (C * W.V ε))

include hB hL hs hc hnear hcost h₁

theorem tangent (hΛ : 1 ≤ Λ) {f : Bounds.D} (hf : f ∈ band Λ B)
    (i j : N.Label (width hΛ))
    (ho : ¬ N.opposite i.1 j.1)
    (hd : (L:ℝ) * (width hΛ).val < N.separation _ i j) :
    Tangent D.phase plus hb Λ (N.separation _ i j) (C * W.V ε * ε)
      (N.piece (width hΛ) i f) (N.piece (width hΛ) j f) := by
  refine ⟨h₁.piece_mem hΛ hf i,h₁.piece_mem hΛ hf j,?_⟩
  by_cases hi : N.piece (width hΛ) i f = 0
  · simp [hi,ScalarAssembly.pair]
  by_cases hj : N.piece (width hΛ) j f = 0
  · simp [hj,ScalarAssembly.pair]
  have hmargin := N.coarse_centers (width hΛ) (width_gap hL hΛ hd).2.1 ho
    (occupied _ i f hi) (occupied _ j f hj)
  obtain ⟨A,T,hA,hB',hC,hi',hj',hgap,⟨F,hF⟩,⟨G,hG⟩⟩ := cap_inputs hB hL hΛ hd hf
  have he : N.margin ≤ ‖T.left.center.val + T.right.center.val‖ := by
    rw [hi',hj']
    exact hmargin
  have hdist : T.distance = N.separation _ i j := by
    rw [DiagonalCaps.Pair.distance,hi',hj']
    rfl
  have hh := pair_bound D W hb N T hs he hgap hc hnear hB' hC F G
  rw [hA,hdist] at hh
  rw [← hF,← hG]
  refine hh.trans ?_
  have hk := ScalarAssembly.Kernel.nonneg hΛ (show 0 ≤ N.separation _ i j from dist_nonneg)
  have he := D.small.1
  have hv := pos D W
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcost hv.le) he.le) hk)
        (norm_nonneg F.val)) (norm_nonneg G.val)

end Curvature.Initial.FarPacket
