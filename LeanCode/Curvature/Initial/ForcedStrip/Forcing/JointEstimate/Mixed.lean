import Curvature.Initial.ForcedStrip.Forcing.JointEstimate.Dominated

/-!
# Integrating the regular product row in NJ

For `st:initial-angular:r-forcing`, apply leafwise Hölder before
taking the time norm. All suprema used as coefficient bounds include
the two closed faces. The companion factors have their actual bulk
second norms.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (frame length dV times ricciLength)
open Low (vectorSize kArray)
open Norms (timeMeasure timeLp timeSup leafLp mixedLp magnitude leafH mixedH stripLp
  stripSup componentsH components mixedComponents)
open Phase (coordinate)
open FirstNormal.Bulk (Estimate W_continuous)
open VectorTrace.Elliptic (normal_length form_le linear_le)

set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} {s : ℝ} (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)

namespace JointEstimate
open ProductEstimate (Uniform low_sup)

def productCost (CL : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal CL *
    (1317 * ((75 + ENNReal.ofReal (FirstNormal.derivativeCost CL)) * (12 * ENNReal.ofReal CL)))

local notation "S" => F.S w
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "a" => F.a g w
local notation "q" => F.q g w
local notation "Q" => F.nScalar g w (F.q g w)
local notation "p" => F.dP g w (F.a g w)
local notation "K" => F.kNN g k w
local notation "Y" => bracket F g w d
local notation "θ" => F.thetaArray g w
local notation "C" => ENNReal.ofReal CL
local notation "A" => ENNReal.ofReal (CL*ε)
local notation "δ" => ENNReal.ofReal ε
local notation "M" => F.M₁ w g d
local notation "B" => (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)
local notation "D" => ENNReal.ofReal (FirstNormal.derivativeCost CL)

local notation "dq" => vectorSize g (F.dP g w q)
local notation "dk" => F.tensorDLength g w (kArray k)
local notation "dW" => F.vectorDLength g w W
local notation "w₀" => vectorSize g W
local notation "G" => kGradient F g k w
local notation "R" => remainder F g k w d
local notation "L" => ProductEstimate.low F g k w
local notation "U" => angularFactor F g k w d
local notation "V" => spatialFactor F g k w
local notation "E₀" => etaFlux F g k w d

include H

theorem uniform_W {f : Ambient → ℝ} {b : ℝ≥0∞} (hf : Uniform F g w f b) :
    Uniform F g w (fun x => f x * w₀ x) (b * M) := by
  refine ⟨hf.continuous.mul (W_continuous H d),iSup₂_le fun s hs => ?_⟩
  have hh : leafLp F g w s 2 f ≤ b := (le_iSup₂_of_le s hs le_rfl).trans hf.bound
  have hc : Continuous (F.pullScalar w f s) :=
    hf.continuous.comp_continuous (F.chart w hs).1.continuous (fun _ => F.mem w ⟨hs,trivial⟩)
  rw [mul_comm b M]
  refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (c := M) 2
    hc.aestronglyMeasurable ?_) (mul_le_mul_right hh _)
  refine .of_forall fun y => ?_
  have hx := F.mem w (z := (s,y)) ⟨hs,trivial⟩
  have hv : ‖w₀ (F.X w (s,y))‖ₑ ≤ M := le_iSup₂_of_le _ hx le_rfl
  rw [Phase.pullScalar,Phase.pullScalar,enorm_mul,mul_comm]
  exact mul_le_mul_left hv _

include hsmall

theorem angular_uniform : Uniform F g w U ((75+D) * B) := by
  have hz : δ * M ≤ M :=
    mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr H.ambient.unit)
  have he : F.firstThetaSize w g d + F.A₁ w g d + δ * M ≤ B :=
    (add_le_add le_rfl hz).trans_eq (by ac_rfl)
  have hd : Uniform F g w dW (D * B) :=
    ⟨LapseMultipliers.full_continuous H (H.inverse.regular_W H.ambient d),
      (FirstNormal.derivative_sup H hsmall d).trans (mul_le_mul_right he _)⟩
  have hu := (uniform_W H d (low_sup H hsmall)).add hd
  have h₀ : A ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
  have hm : M ≤ B := le_self_add.trans le_self_add
  refine ⟨hu.continuous,hu.bound.trans ?_⟩
  rw [add_mul]
  exact add_le_add (mul_le_mul' (mul_le_of_le_one_right zero_le h₀) hm) le_rfl

theorem spatial_two (z : Sphere) :
    Estimate F g z 2 (spatialFactor F g k z) (6*A) := by
  have hn : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have he := (((First.dq_two H z).add (kGradient_two H hsmall z) hn).add
    (First.dk_two H z) hn).add (FirstTheta.Bounds.ricci H z) hn
  exact ⟨he.continuous,he.bound.trans_eq (by ring)⟩

theorem remainder_negative : Negative F w R (productCost CL * δ * B) := by
  have ha := angular_uniform H hsmall d
  have hp := MixedEstimate.product_strip H hsmall ha.continuous ha.bound (spatial_two H hsmall w)
  have ht := MixedEstimate.scale H hp 1317
  simp only [Nat.cast_ofNat] at ht
  have hs := remainder_smooth H d
  have hm := MixedEstimate.mono H ht hs.continuousOn (fun _ hx => remainder_point H hsmall d hx)
  refine ⟨hs.continuousOn,(MixedEstimate.negative H hm hs).trans_eq ?_⟩
  rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant),productCost]
  ring

end JointEstimate
end Curvature.Initial.ForcedStrip.Forcing
