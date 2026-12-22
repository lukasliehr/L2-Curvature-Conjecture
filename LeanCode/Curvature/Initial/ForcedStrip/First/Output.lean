import Curvature.Initial.ForcedStrip.First.Extras

/-!
# First angular output and its component bounds

Theorem 49.24 (`st:initial-angular:first-theorem`). Retain a common
threshold and a common coefficient in all four conclusions. This
interface also exposes the individual norms used at the next order.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.First
open Angular (Sphere)
open Parabolic.Graph (Field)
open Phase (coordinate)
open Norms (timeSup leafH mixedH leafLp stripSup stripLp mixedComponents horizontal)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

def Output (F : Phase) (g : Field) (w : Sphere) (d : Direction w) (ε C₁ : ℝ) : Prop :=
  F.A₁ w g d + F.firstThetaSize w g d ≤ ENNReal.ofReal C₁ * ENNReal.ofReal ε ∧
  F.M₁ w g d ≤ ENNReal.ofReal C₁ ∧
  extra F g w d ≤ ENNReal.ofReal C₁ * ENNReal.ofReal ε ∧
  ordinary F g w d ≤ ENNReal.ofReal C₁ * ENNReal.ofReal ε

variable {τ : Types} {CL ε C C₁ : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {d : Direction w}

local notation "v" => F.v w g d
local notation "r" => F.r w g d
local notation "W" => F.W w g d
local notation "T" => F.T₁ w g d
local notation "Y" => F.vectorDLength g w W
local notation "D" => (ENNReal.ofReal C₁ * ENNReal.ofReal ε)

namespace Output
variable (h : Output F g w d ε C₁)
include h

theorem lapse : F.A₁ w g d ≤ D := le_self_add.trans h.1

theorem theta : F.firstThetaSize w g d ≤ D := le_add_self.trans h.1

theorem normal : F.M₁ w g d ≤ ENNReal.ofReal C₁ := h.2.1

theorem trace_v : timeSup (fun s => leafH F w s 1 v) ≤ D := le_self_add.trans h.2.2.2

theorem trace_r : timeSup (fun s => leafH F w s (-1/2) r) ≤ D := le_add_self.trans h.2.2.2

theorem v_two : mixedH F w 2 2 v ≤ D := (FirstNormal.A₁_two F g d).trans h.lapse

theorem v_sup : stripSup F w v ≤ D :=
  le_add_self.trans <| le_self_add.trans <| le_self_add.trans <| le_self_add.trans h.lapse

theorem r_half : mixedH F w 2 (1/2) r ≤ D :=
  le_add_self.trans <| le_self_add.trans <| le_self_add.trans h.lapse

theorem Nr : mixedH F w 2 (-3/2) (F.nScalar g w r) ≤ D := le_add_self.trans h.lapse

theorem derivative_sum :
    timeSup (fun s => leafLp F g w s 2 Y) + stripLp F g w 2 Y + stripLp F g w 4 Y ≤ D :=
  le_self_add.trans <| le_self_add.trans <| le_self_add.trans <|
    le_self_add.trans <| le_self_add.trans <| le_self_add.trans h.2.2.1

theorem derivative_sup : timeSup (fun s => leafLp F g w s 2 Y) ≤ D :=
  le_self_add.trans (le_self_add.trans h.derivative_sum)

theorem derivative_two : stripLp F g w 2 Y ≤ D :=
  le_add_self.trans (le_self_add.trans h.derivative_sum)

theorem derivative_four : stripLp F g w 4 Y ≤ D := le_add_self.trans h.derivative_sum

theorem second_tangent : stripLp F g w 2 (F.vectorPPLength g w W) ≤ D :=
  le_add_self.trans <| le_self_add.trans <| le_self_add.trans <|
    le_self_add.trans <| le_self_add.trans <| le_self_add.trans h.2.2.1

theorem normal_half : mixedComponents F w 2 (1/2) (coordinate (F.vectorN g w W)) ≤ D :=
  le_add_self.trans <| le_self_add.trans <| le_self_add.trans <|
    le_self_add.trans <| le_self_add.trans h.2.2.1

theorem remainder_high : horizontal F w 2 2 (coordinate (F.firstRemainder w g d)) ≤ D :=
  le_add_self.trans <| le_self_add.trans <| le_self_add.trans <| le_self_add.trans h.2.2.1

theorem remainder_trace : horizontal F w ⊤ (5/4) (coordinate (F.firstRemainder w g d)) ≤ D :=
  le_add_self.trans <| le_self_add.trans <| le_self_add.trans h.2.2.1

theorem remainder_sup : stripSup F w (fun x => ‖W x - d.e‖) ≤ D :=
  le_add_self.trans <| le_self_add.trans h.2.2.1

theorem trace_theta : F.traceNorm w T ≤ D := le_add_self.trans h.2.2.1

end Output

theorem output_of_source (H : Datum τ CL ε g k F) (hC : 0 ≤ C) (hε : ε ≤ thresholdOf CL C)
    (d : Direction w) (hsource : source F g w d ≤ ENNReal.ofReal C * ENNReal.ofReal ε *
      total F g w d) : Output F g w d ε (constantOf CL C) :=
  estimate_of_source H hC hε d hsource

theorem uniform_of_source (CL C : ℝ) (hc : 1 ≤ CL) (hC : 0 ≤ C)
    (hs : ∀ {τ : Types} {ε : ℝ} {g k : Field} {F : Phase}, Datum τ CL ε g k F →
      ε ≤ FirstThresholds.first CL → ∀ {w : Sphere} (d : Direction w),
        source F g w d ≤ ENNReal.ofReal C * ENNReal.ofReal ε * total F g w d) :
    ∃ ε₂ ∈ Ioc (0:ℝ) (min (FirstThresholds.joint CL) (VectorTrace.threshold CL)),
      ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {τ : Types} {ε : ℝ} {g k : Field} {F : Phase},
        Datum τ CL ε g k F → ε ≤ ε₂ → ∀ {w : Sphere} (d : Direction w), Output F g w d ε C₁ := by
  refine ⟨thresholdOf CL C,thresholdOf_mem hc hC,constantOf CL C,
    lt_of_lt_of_le (by norm_num) (constantOf_four hc hC),?_⟩
  intro τ ε g k F H hε w d
  exact output_of_source H hC hε d (hs H (le_min_iff.mp (le_min_iff.mp hε).1).1 d)

end Curvature.Initial.ForcedStrip.First
