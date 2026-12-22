import Curvature.Initial.ForcedStrip.SecondNormal.Bulk.Gradient
import Curvature.Initial.ForcedStrip.SecondLapse.Factors
import Curvature.Initial.ForcedStrip.SecondNormal.Multiplier

/-!
# The two norms needed for the nonderivative rows of the graph data

Lemma 49.26 (`st:initial-angular:Z-bounds`). Control the strip second
norm and the mixed fourth spatial norm of the same scalar length.
Multiplication by W or Z uses a pointwise supremum on the whole
strip in both estimates.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Norms (stripLp stripSup mixedLp magnitude)
open FirstNormal.Bulk (Estimate)
open Forcing (MixedEstimate)
open Low (vectorSize)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000

namespace Bulk

structure Row (F : Phase) (g : Field) (w : Sphere) (f : Ambient → ℝ) (A : ℝ≥0∞) : Prop where
  strip : Estimate F g w 2 f A
  mixed : MixedEstimate F g w 4 f A

variable {F : Phase} {g k : Field} {w : Sphere} {τ : Types} {CL ε : ℝ}
    (H : Datum τ CL ε g k F) {A C : ℝ≥0∞} {u z : Ambient → ℝ}

namespace Row

theorem enlarge (hu : Row F g w u A) (he : A ≤ C) : Row F g w u C :=
  ⟨⟨hu.strip.continuous,hu.strip.bound.trans he⟩,hu.mixed.enlarge he⟩

include H

theorem right (hu : Row F g w u A) (hz : ContinuousOn z (F.S w)) (he : stripSup F w z ≤ C) :
    Row F g w (fun x => u x * z x) (A*C) :=
  ⟨⟨hu.strip.continuous.mul hz,(hu.strip.right hz).bound.trans (mul_le_mul_right he _)⟩,
    MixedEstimate.right_bound H hu.mixed hz he⟩

theorem twice (hu : Row F g w u A) : Row F g w (fun x => 2 * u x) (2*A) :=
  ⟨by simpa using hu.strip.scale 2,by simpa using MixedEstimate.scale H hu.mixed 2⟩

theorem add (hu : Row F g w u A) (hz : Row F g w z C) :
    Row F g w (fun x => u x + z x) (A+C) :=
  ⟨hu.strip.add hz.strip (by norm_num),MixedEstimate.add H hu.mixed hz.mixed (by norm_num)⟩

theorem mono (hu : Row F g w u A) (hz : ContinuousOn z (F.S w)) (hn : ∀ x, 0 ≤ z x)
    (he : ∀ x ∈ F.S w, z x ≤ u x) : Row F g w z A :=
  ⟨⟨hz,hu.strip.compare (fun x _ => hn x) he⟩,
    MixedEstimate.mono H hu.mixed hz (fun x hx => by rw [abs_of_nonneg (hn _)]; exact he x hx)⟩

end Row

variable (hsmall : CL*ε ≤ 1/2) (d : Direction w)
local notation "L" => ENNReal.ofReal CL
local notation "δ" => ENNReal.ofReal ε
local notation "C₁" => ENNReal.ofReal (First.constant CL)
local notation "Y" => F.Z₂ w g d
local notation "E" => ENNReal.ofReal (multiplierCost CL)
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d

include H

theorem Z_continuous : ContinuousOn (vectorSize g Z) (F.S w) :=
  LapseMultipliers.size_continuous H (H.inverse.regular_Z H.ambient d).smooth.continuousOn

theorem row_D (hε : ε ≤ First.threshold CL) (d : Direction w) :
    Row F g w (magnitude g (F.T₁ w g d)) ((C₁ + 2 * L * C₁)*δ) := by
  have hf := First.estimate H hε d
  have ht := H.inverse.regular_T₁ H.ambient d
  have hc := VectorTrace.magnitude_continuous H ht
  have ha : stripLp F g w 2 (magnitude g (F.T₁ w g d)) ≤ C₁*δ :=
    le_self_add.trans hf.theta
  rw [add_mul]
  exact ⟨⟨hc,ha.trans le_self_add⟩,
    (MixedEstimate.of_leaf H hc (SecondLapse.Factors.T₁_four H hf)).enlarge
      ((le_of_eq (by ring : L * (C₁ * δ) * 2 = 2 * L * C₁ * δ)).trans le_add_self)⟩

include hsmall

theorem row_theta (w : Sphere) :
    Row F g w (magnitude g (F.thetaArray g w)) ((9 * L + 2 * L)*δ) := by
  have hc := FirstNormal.Bulk.theta_continuous H w
  have hh : stripLp F g w 2 (magnitude g (F.thetaArray g w)) ≤ 9 * ENNReal.ofReal (CL*ε) :=
    le_self_add.trans (FirstNormal.Half.theta_energy H hsmall w)
  have he := MixedEstimate.of_leaf H hc (SecondLapse.Factors.theta_four H w)
  rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)] at hh he
  rw [add_mul]
  exact ⟨⟨hc,hh.trans ((mul_assoc ..).symm.le.trans le_self_add)⟩,
    he.enlarge ((le_of_eq (by ring : L * δ * 2 = 2 * L * δ)).trans le_add_self)⟩

end Bulk
end Curvature.Initial.ForcedStrip.SecondNormal
