import Curvature.Initial.ForcedStrip.Forcing.ProductEstimate.Sup
import Curvature.Initial.ForcedStrip.Forcing.ProductEstimate.Algebra
import Curvature.Initial.ForcedStrip.Forcing.Cancellation.Caps

/-!
# Products in the first spatial norm after differentiating P

Lemma 49.16 (`st:initial-angular:r-forcing`). Subtract the three
weak terms and add back Nh before bounding by products. This gives
a smooth scalar on the closed strip with an estimate on the interior.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (times length)
open VectorTrace (covTwo sharp)
open Norms (magnitude stripLp leafLp mixedLp mixedH stripSup timeSup)
open Low (vectorSize kArray)
open FirstNormal.Bulk (Estimate W_continuous p_continuous theta_continuous full_tensor regular_k)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hs : CL*ε ≤ 1/2) (d : Direction w) {x : Ambient}

local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "W" => F.W w g d
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w
local notation "p" => F.dP g w (F.a g w)
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "U" => F.vectorN g w W
local notation "Dₙ" => F.nScalar g w
local notation "M" => F.M₁ w g d
local notation "A" => F.A₁ w g d
local notation "Y" => F.firstThetaSize w g d
local notation "B" => (M + A + Y)
local notation "Z" => ENNReal.ofReal (CL*ε)
local notation "δ" => ENNReal.ofReal ε
local notation "C" => ENNReal.ofReal CL
local notation "D" => ENNReal.ofReal (FirstNormal.derivativeCost CL)

namespace ProductEstimate

section
variable (F : Phase) (g k : Field) (w : Sphere) (d : Direction w) (x : Ambient)

def base :=
  F.tensorDLength g w (F.thetaArray g w) x + F.tensorDLength g w (kArray k) x +
    vectorSize g (F.vectorN g w (F.dP g w (F.a g w))) x + low F g k w x ^ 2

def varied :=
  vectorSize g (F.W w g d) x * base F g k w x + F.tensorDLength g w (F.T₁ w g d) x +
    vectorSize g (remainder F g w d) x

def row :=
  128 * (angular F g w d x * base F g k w x + low F g k w x * varied F g k w d x)

def correction :=
  let n := F.N g w x
  let l := (F.a g w x)⁻¹
  let Q := F.nScalar g w (F.q g w) x
  F.nScalar g w (P F g k w d) x + F.nScalar g w (h F g w d) x -
    2 * (-form (g x) (l • sharp (g x) (kArray k x) n) (F.dP g w (F.r w g d) x) +
      (l * form (k x) n (F.W w g d x)) * Q) +
    (l * F.H₁ w g d x) * Q

end

include H

theorem correction_eq (hx : x ∈ F.inside w) :
    correction F g k w d x = Pstrong F g k w d x + Dₙ (h F g w d) x := by
  unfold correction
  rw [P_normal H d hx]
  ring

theorem correction_smooth : ContDiffOn ℝ ∞ (correction F g k w d) (F.S w) := by
  have hn := (H.inverse.joint_N H.ambient).restrict w
  have hw := H.inverse.regular_W H.ambient d
  have hl := Joint.smooth_inv H w
  have hg := ((H.ambient.joint_form F).restrict w).smooth
  have hk := ((regular_k H w).post VectorTrace.covTwoL.contDiff).apply hn
  have hK := ((H.ambient.joint_inverse F).restrict w).apply hk
  have hr := VectorTrace.regular_dP H (H.inverse.regular_r H.ambient d)
  have hq := Joint.smooth_n H ((H.inverse.joint_q H.ambient).restrict w).smooth
  have hh := Joint.smooth_n H (regular_h H d).smooth
  have h₁ := (hg.clm_apply (hl.smul hK.smooth)).clm_apply hr.smooth
  have h₂ := (hl.mul (hk.apply hw).smooth).mul hq
  have h₃ := (hl.mul (First.H₁_regular H d).smooth).mul hq
  exact (((Joint.smooth_n H (P_smooth H d)).add hh).sub
    (contDiffOn_const.mul (h₁.neg.add h₂))).add h₃

include hs in
theorem pointwise (hx : x ∈ F.inside w) : |correction F g k w d x| ≤ row F g k w d x := by
  have hp := H.ambient.data.positive x
  have ha := Volume.half H w hs x hx.1
  have hi : |(a x)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr (H.inverse.a_pos H.ambient.data.positive w hx.1))]
    exact FirstNormal.inv_bound ha
  have hi' : |-((a x)⁻¹)^2 * q x| ≤ 4 * |q x| := by
    rw [abs_mul,abs_neg,abs_pow]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (abs_nonneg _) hi 2).trans_eq (by norm_num)) (abs_nonneg _)
  have he := Products.rate_le H hx.1 (kArray k) N U (remainder F g w d x)
  rw [show vectorSize g N x = 1 from VectorTrace.Elliptic.normal_length H hx.1,mul_one,mul_one] at he
  have hh := (abs_add_le ..).trans (add_le_add (VectorTrace.Elliptic.form_le hp (U x) (p x))
    (VectorTrace.Elliptic.form_le hp (W x) (F.vectorN g w p x)))
  rw [correction_eq H d hx,h_normal H d hx.1]
  refine (cost_bound hi hi' (First.h_le H d x)
    (VectorTrace.Elliptic.covTwo_le hp (θ x) (W x) (p x))
    (First.mean_first_le H d hx.1) (First.mean_le H w x) hh
    (Products.rate_le H hx.1 θ W p (F.vectorN g w p x))
    (Products.normal_tr_le H hx.1 T) (Products.normal_tr_le H hx.1 θ)
    (Products.normal_pair_le H hx.1 θ T)
    (Products.rate_le H hx.1 (kArray k) (F.alpha g w) W (U x)) he).trans ?_
  exact group (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Norms.length_nonneg _ _)
    (abs_nonneg _) (Norms.length_nonneg _ _) (Real.sqrt_nonneg _) (Norms.length_nonneg _ _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (FirstNormal.alpha_le H hx.1 ha) (normal_alpha_le H hx.1 ha)

theorem pointwise_closed (hsmall : CL*ε ≤ 1/2) (hc : ContinuousOn (row F g k w d) (F.S w))
    (hx : x ∈ F.S w) : |correction F g k w d x| ≤ row F g k w d x := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (F.inside_dense w hx)
  have hi : F.inside w ⊆ F.S w := fun _ hz => hz.1
  have h₁ := (correction_smooth H d).continuousOn.abs
  exact le_of_tendsto_of_tendsto ((h₁ x hx).mono hi) ((hc x hx).mono hi)
    (eventually_mem_nhdsWithin.mono fun _ hz => pointwise H hsmall d hz)

end ProductEstimate
end Curvature.Initial.ForcedStrip.Forcing
