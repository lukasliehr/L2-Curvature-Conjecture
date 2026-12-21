import Curvature.Initial.ForcedStrip.Forcing.Velocity.Identity
import Curvature.Initial.ForcedStrip.Forcing.Velocity.Bounds

/-!
# Pointwise estimate after the velocity cancellation

Lemma 49.16 (`st:initial-angular:r-forcing`), part 4. Every summand
of the pointwise bound has either a bounded multiplier with a single
second norm, or two fourth norms and possibly a bounded multiplier.
The r p terms have canceled identically.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Low (vectorSize)
open Norms (magnitude)
open Continuity (length)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

local notation "W" => F.W w g d
local notation "U" => F.vectorN g w W
local notation "p" => F.dP g w (F.a g w)
local notation "t" => F.dP g w (F.v w g d)
local notation "θ" => F.thetaArray g w

namespace Velocity

private theorem combine (D m M u z b A q v : ℝ)
    (hD : 0 ≤ D) (hm : 0 ≤ m) (hM : 0 ≤ M) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (hb : 0 ≤ b) (hA : 0 ≤ A) (hq : 0 ≤ q) (hv : 0 ≤ v) :
    D*M + m*u + (4*q*z + 2*(m*z) + 4*(b*z)) + (4*q^2*M + 2*q*u) +
      (4*q*(M*b) + 2*(u*b + M*A) + 2*(M*b)*(2*b)) +
      (16*q*v*b + 4*v*A) ≤
    32 * (M * (D + q^2 + q*b + A + b^2) + (m+q+b)*(u+z) + v*(q*b + A)) := by
  rw [← sub_nonneg]
  ring_nf
  positivity

end Velocity

include H

theorem remainder_le (hx : x ∈ F.S w) (ha : 1/2 ≤ F.a g w x) :
    vectorSize g (remainder F g w d) x ≤
      32 * (vectorSize g W x * (F.tensorDLength g w θ x + |F.q g w x|^2 +
          |F.q g w x| * vectorSize g p x + vectorSize g (F.vectorN g w p) x +
          vectorSize g p x ^ 2) +
        (magnitude g θ x + |F.q g w x| + vectorSize g p x) *
          (vectorSize g U x + vectorSize g t x) +
        |F.v w g d x| * (|F.q g w x| * vectorSize g p x + vectorSize g (F.vectorN g w p) x)) := by
  have hp := H.ambient.data.positive x
  rw [vectorSize,remainder]
  refine le_trans ?_ (Velocity.combine _ _ _ _ _ _ _ _ _ (Real.sqrt_nonneg _)
    (Norms.length_nonneg _ _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (abs_nonneg _) (abs_nonneg _))
  refine (FirstNormal.length_add hp ..).trans (add_le_add ?_ (Velocity.lapsePart_le H d hx ha))
  refine (FirstNormal.length_add hp ..).trans (add_le_add ?_ (Velocity.hPart_le H d hx ha))
  refine (FirstNormal.length_add hp ..).trans (add_le_add ?_ (Velocity.qPart_le H d hx ha))
  refine (FirstNormal.length_add hp ..).trans (add_le_add ?_ (Velocity.gradientPart_le H d hx ha))
  rw [FirstNormal.length_neg hp]
  exact Velocity.shapeRate_le H d hx

theorem remainder_continuous : ContinuousOn (remainder F g w d) (F.S w) := by
  have hl := ((H.inverse.joint_a H.ambient).restrict w).smooth.continuousOn.inv₀
    (fun z hz => (H.inverse.a_pos H.ambient.data.positive w hz).ne')
  have hd := (regular_vectorN H (regular_U H d)).smooth.continuousOn
  have ht := (VectorTrace.regular_dP H (H.inverse.regular_r H.ambient d)).smooth.continuousOn
  have hq := (H.inverse.regular_nScalar H.ambient
    ((H.inverse.joint_q H.ambient).restrict w)).smooth.continuousOn
  have hw := (H.inverse.regular_W H.ambient d).smooth.continuousOn
  refine (hd.sub ((hl.neg.smul ht).add ((hl.mul hq).smul hw))).congr ?_
  intro z hz
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply',Pi.neg_apply,Pi.mul_apply,Pi.inv_apply,
    velocity_eq H d hz,add_sub_cancel_left]

end Curvature.Initial.ForcedStrip.Forcing
