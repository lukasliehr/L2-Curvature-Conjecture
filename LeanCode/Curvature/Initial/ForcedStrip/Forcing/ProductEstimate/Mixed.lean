import Curvature.Initial.ForcedStrip.Forcing.ProductEstimate.Pointwise
import Curvature.Initial.ForcedStrip.Forcing.Estimates
import Curvature.Initial.ForcedStrip.Forcing.Calculus

/-!
# Integrating the strong products of the normal derivative

In Lemma 49.16 (`st:initial-angular:r-forcing`), use uniform leaf
second norms on one factor and mixed second norms on the other.
The single derivative Nh is estimated separately in strip L².
Only the first angular estimates enter here.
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

def rowCost (c : ℝ) : ℝ≥0∞ :=
  let c₀ := ENNReal.ofReal c
  let c₁ := ENNReal.ofReal (FirstNormal.derivativeCost c)
  let c₂ := ENNReal.ofReal (remainderCost c)
  128 * ((72*c₀ + c₁) * (2*(628*c₀)) + (75*c₀) * (2*(629 + c₂)))

def hCost (c : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (FirstNormal.derivativeCost c) * (8*ENNReal.ofReal c) + ENNReal.ofReal c

theorem rowCost_finite (c : ℝ) : rowCost c < ⊤ := by
  unfold rowCost
  dsimp only
  finiteness

theorem hCost_finite (c : ℝ) : hCost c < ⊤ := by
  unfold hCost
  finiteness

include H hs

theorem low_four (w : Sphere) : Estimate F g w 4 (low F g k w) (25*Z) := by
  have hp := First.p_four H hs w
  have hq := FirstTheta.Bounds.q_four H hs w
  have ht := FirstTheta.Bounds.theta_four H hs w
  have hk := FirstNormal.Bulk.k_four H w
  have hn : (1:ℝ≥0∞) ≤ 4 := by norm_num
  have hh := (((hp.add hq hn).add ht hn).add hk hn)
  exact ⟨hh.continuous,hh.bound.trans_eq (by ring)⟩

theorem base_two (w : Sphere) : Estimate F g w 2 (base F g k w) (628*Z) := by
  have ht := FirstNormal.Bulk.theta_derivative H w
  have hk := First.dk_two H w
  have hb := Velocity.dp_two H w
  have hl := low_four H hs w
  have hn : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have hh := (((ht.add hk hn).add hb hn).add hl.sq hn)
  have hz : Z ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
  refine ⟨hh.continuous,hh.bound.trans ?_⟩
  rw [mul_pow]
  exact (add_le_add le_rfl (mul_le_mul_right (pow_le_of_le_one zero_le hz
    (by decide : (2:ℕ) ≠ 0)) _)).trans_eq (by ring)

theorem varied_two :
    Estimate F g w 2 (varied F g k w d) ((629 + ENNReal.ofReal (remainderCost CL))*B) := by
  have ht : Estimate F g w 2 (F.tensorDLength g w T) Y :=
    ⟨full_tensor H (H.inverse.regular_T₁ H.ambient d),le_add_self⟩
  have hb := (base_two H hs w).left (W_continuous H d)
  have hn : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have hr := remainder_bulk H hs d
  have hh := (hb.add ht hn).add hr hn
  have hz : Z ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
  have hm : M ≤ B := le_self_add.trans le_self_add
  have hy : Y ≤ B := le_add_self
  have he : δ ≤ 1 := ENNReal.ofReal_le_one.mpr H.ambient.unit
  refine ⟨hh.continuous,hh.bound.trans ?_⟩
  change M * (628 * Z) + Y + ENNReal.ofReal (remainderCost CL) * δ * B ≤ _
  exact (add_le_add (add_le_add (mul_le_mul' hm (mul_le_mul_right hz _)) hy)
    (mul_le_mul_left (mul_le_mul_right he _) _)).trans_eq (by ring)

theorem row_mixed :
    MixedEstimate F g w 1 (row F g k w d) (rowCost CL * δ * B) := by
  have hl := low_sup (w := w) H hs
  have hv := angular_sup H hs d
  have hb := MixedEstimate.product_strip H hs hv.continuous hv.bound (base_two H hs w)
  have hr := MixedEstimate.product_strip H hs hl.continuous hl.bound (varied_two H hs d)
  have h₀ := MixedEstimate.scale H (MixedEstimate.add H hb hr le_rfl) 128
  norm_num only [Nat.cast_ofNat] at h₀
  refine ⟨h₀.continuous,h₀.bound.trans_eq ?_⟩
  rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
  unfold rowCost
  ring

theorem correction_negative :
    Negative F w (correction F g k w d) (C * rowCost CL * δ * B) := by
  have he := row_mixed H hs d
  have hu := correction_smooth H d
  have hh := MixedEstimate.mono H he hu.continuousOn (fun _ hx =>
    pointwise_closed H d hs he.continuous hx)
  exact ⟨hh.continuous,(MixedEstimate.negative H hh hu).trans_eq (by ring)⟩

theorem h_two : Estimate F g w 2 (Dₙ (h F g w d)) (hCost CL * δ * B) := by
  have hu := Velocity.U_four H hs d
  have hp := First.p_four H hs w
  have hd := (Velocity.dp_two H w).left (W_continuous H d)
  have h₀ := (hu.product hp).add hd (by norm_num)
  have hm : M ≤ B := le_self_add.trans le_self_add
  refine ⟨(Joint.smooth_n H (regular_h H d).smooth).continuousOn,?_⟩
  refine (First.compare h₀ (fun _ hx => Velocity.h_normal_le H d hx)).trans ?_
  change D * B * (8 * Z) + M * Z ≤ _
  refine (add_le_add le_rfl (mul_le_mul_left hm Z)).trans_eq ?_
  rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
  unfold hCost
  ring

theorem h_negative :
    Negative F w (Dₙ (h F g w d)) (4 * hCost CL * δ * B) := by
  have hh := h_two H hs d
  exact ⟨hh.continuous,(MixedEstimate.negative_strip H hs hh).trans_eq (by ring)⟩

end ProductEstimate
end Curvature.Initial.ForcedStrip.Forcing
