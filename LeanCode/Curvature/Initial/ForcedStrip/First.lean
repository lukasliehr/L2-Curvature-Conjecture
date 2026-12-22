import Curvature.Initial.ForcedStrip.First.Output
import Curvature.Initial.ForcedStrip.Forcing

/-!
# First angular bounds for the strip phase

Theorem 49.24 (`st:initial-angular:first-theorem`). The thresholds of
Definition 49.21 and the joint forcing constant determine one pair of
witnesses before any strip, direction or tangent input is chosen.
The estimate uses the actual first normal and both ordinary traces.
-/

open Set
open scoped ENNReal
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field)

namespace First

def threshold (CL : ℝ) := thresholdOf CL (Forcing.constant CL)

def constant (CL : ℝ) := constantOf CL (Forcing.constant CL)

variable {CL ε : ℝ} {τ : Types} {g k : Field} {F : Phase} {w : Sphere}

theorem threshold_mem (hc : 1 ≤ CL) :
    threshold CL ∈ Ioc (0:ℝ) (min (FirstThresholds.joint CL) (VectorTrace.threshold CL)) :=
  thresholdOf_mem hc (Forcing.constant_pos hc).le

theorem constant_four (hc : 1 ≤ CL) : 4 ≤ constant CL :=
  constantOf_four hc (Forcing.constant_pos hc).le

theorem constant_pos (hc : 1 ≤ CL) : 0 < constant CL :=
  lt_of_lt_of_le (by norm_num) (constant_four hc)

theorem joint (hε : ε ≤ threshold CL) : ε ≤ FirstThresholds.joint CL :=
  (le_min_iff.mp hε).1

theorem first (hε : ε ≤ threshold CL) : ε ≤ FirstThresholds.first CL :=
  (le_min_iff.mp (joint hε)).1

theorem small (hc : 1 ≤ CL) (hε : ε ≤ threshold CL) : CL*ε ≤ 1/2 :=
  FirstThresholds.small hc (first hε)

theorem estimate (H : Datum τ CL ε g k F) (hε : ε ≤ threshold CL) (d : Direction w) :
    Output F g w d ε (constant CL) :=
  output_of_source H (Forcing.constant_pos H.ambient.constant).le hε d
    (Forcing.bound H (first hε) d)

end First

theorem first_angular (CL : ℝ) (hc : 1 ≤ CL) :
    ∃ ε₂ ∈ Ioc (0:ℝ) (min (FirstThresholds.joint CL) (VectorTrace.threshold CL)),
      ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {τ : Types} {ε : ℝ} {g k : Field} {F : Phase},
        Datum τ CL ε g k F → ε ≤ ε₂ → ∀ {w : Sphere} (d : Direction w),
          First.Output F g w d ε C₁ := by
  refine ⟨First.threshold CL,First.threshold_mem hc,First.constant CL,First.constant_pos hc,?_⟩
  intro τ ε g k F H hε w d
  exact First.estimate H hε d

end Curvature.Initial.ForcedStrip
