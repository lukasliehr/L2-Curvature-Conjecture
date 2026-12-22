import Curvature.Initial.ForcedStrip.SecondLapse.Source.Pointwise
import Curvature.Initial.ForcedStrip.SecondLapse.Factors.Low
import Curvature.Initial.ForcedStrip.SecondLapse.Weak.Embedding

/-!
# Mixed product estimates for the second variation source

Lemma 49.25 (`st:initial-angular:second-A`), step 3. Use the
uniform-in-time fourth norm for θ against the second tensor, and
the same spatial exponent for k against the normal derivative of Z.
All other terms use the geometric strip measure.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondLapse

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (ricciLength)
open Norms (magnitude stripLp leafLp mixedLp mixedH stripSup timeSup)
open Low (vectorSize kArray)
open Forcing (MixedEstimate)
open FirstNormal.Bulk (Estimate W_continuous p_continuous theta_continuous full_tensor regular_k)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε C₁ M : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {d : Direction w} (H : Datum τ CL ε g k F) (hs : CL*ε ≤ 1/2)
    (hfirst : First.Output F g w d ε C₁) (hM : Size F g w d M)

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "T" => F.T₁ w g d
local notation "T₂" => F.T₂ w g d
local notation "θ" => F.thetaArray g w
local notation "L" => ENNReal.ofReal CL
local notation "C" => ENNReal.ofReal C₁
local notation "δ" => ENNReal.ofReal ε
local notation "m" => ENNReal.ofReal M
local notation "A" => ENNReal.ofReal (CL * ε)
local notation "D" => (C * δ)
local notation "B" => ((C^2 + 1) * m)

namespace Source

include H hs hfirst in
theorem square_bound :
    Half F w (square F g w d) (4 * (6 * (8 * (L^2 * D))^2)) := by
  have ht := FirstTheta.Bounds.variation_four H hs w d
  have he : Estimate F g w 4 (magnitude g T) (8 * (L^2 * D)) :=
    ⟨ht.continuous,ht.bound.trans (mul_le_mul_right (mul_le_mul_right hfirst.theta _) _)⟩
  have hh := he.sq.scale 6
  norm_num only [Nat.cast_ofNat] at hh
  exact Half.of_strip H hs
    ⟨(square_smooth H d).continuousOn,Forcing.First.compare hh (fun x _ => square_le H d x)⟩

include H hs hM in
theorem interaction_bound :
    Half F w (interaction F g w d) (L * (6 * (A * (2 * m)))) := by
  have ht : Estimate F g w 2 (magnitude g T₂) m :=
    ⟨VectorTrace.magnitude_continuous H (H.inverse.regular_T₂ H.ambient d),hM.theta⟩
  have he := MixedEstimate.four_two H (theta_continuous H w) (Factors.theta_four H w)
    (MixedEstimate.of_strip H hs ht)
  have hh := MixedEstimate.scale H he 6
  norm_num only [Nat.cast_ofNat] at hh
  have hu := interaction_smooth H d
  exact Half.of_four_thirds H (MixedEstimate.mono H hh hu.continuousOn
    (fun x _ => interaction_le H d x)) hu

include H hs hfirst hM

theorem curvature_bound :
    Half F w (curvature F g w d) (4 * (2 * (B * A))) := by
  have he := (FirstTheta.Bounds.ricci H w).left (normalFactor_continuous H d)
  have ht : Estimate F g w 2 (fun x => normalFactor F g w d x * ricciLength g x) (B * A) :=
    ⟨he.continuous,he.bound.trans (mul_le_mul_left (normalFactor_sup hfirst hM) _)⟩
  have hh := ht.scale 2
  norm_num only [Nat.cast_ofNat] at hh
  exact Half.of_strip H hs ⟨(curvature_smooth H d).continuousOn,
    Forcing.First.compare hh (fun _ hx => curvature_le H d hx)⟩

theorem normalK_bound :
    Half F w (normalK F g k w d)
      (2 * (8 * (2 * (B * (A + A*A)) + 2 * (C * (A * D)) + A * (L*m)))) := by
  have ht : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have hk := FirstNormal.Bulk.k_four H w
  have hw : Estimate F g w 4 (F.vectorDLength g w W) D :=
    ⟨LapseMultipliers.full_continuous H (H.inverse.regular_W H.ambient d),hfirst.derivative_four⟩
  have hn := FirstNormal.Bulk.dN_four H w
  have hb := ((Forcing.First.dk_two H w).add (hk.product hn) ht).left
    (normalFactor_continuous H d)
  have hu := (hk.product hw).left (W_continuous H d)
  have h₁ := (MixedEstimate.of_strip H hs hb).enlarge
    (mul_le_mul_right (mul_le_mul_left (normalFactor_sup hfirst hM) _) _)
  have h₂ := (MixedEstimate.of_strip H hs hu).enlarge
    (mul_le_mul_right (mul_le_mul_left hfirst.normal _) _)
  have h₃ := MixedEstimate.four_four H hk.continuous (Factors.k_four H w)
    (Factors.Z_normal_four H hM)
  have hh := MixedEstimate.scale H (MixedEstimate.add H (MixedEstimate.add H h₁ h₂ ht) h₃ ht) 8
  norm_num only [Nat.cast_ofNat] at hh
  exact Half.of_two H hs (MixedEstimate.mono H hh (normalK_smooth H d).continuousOn
    (fun _ hx => normalK_le H d hx))

end Source
end Curvature.Initial.ForcedStrip.SecondLapse
