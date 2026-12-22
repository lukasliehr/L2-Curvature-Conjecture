import Curvature.Initial.ForcedStrip.First.Output
import Curvature.Initial.ForcedStrip.Forcing.Weak.Normal

/-!
# Size assumption and first-order coefficients for the second variation

Lemma 49.25 (`st:initial-angular:second-A`). The finite real M bounds
the specified sum on the given strip. No derivatives of Z in tangent
directions enter this size. The two first-order coefficient estimates
use the same first angular output.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondLapse
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Phase (coordinate)
open Norms (timeSup leafH mixedH leafLp stripSup stripLp mixedComponents multiplier)
open Low (vectorSize)

/-- The hypothesis on the comparison size M in Lemma 49.25. -/
def Size (F : Phase) (g : Field) (w : Sphere) (d : Direction w) (M : ℝ) : Prop :=
  1 + F.A₂ w g d +
    mixedComponents F w 2 (1/2) (coordinate (F.vectorN g w (F.Z w g d))) +
    stripSup F w (vectorSize g (F.Z w g d)) + F.tensorNorm g w 2 (F.T₂ w g d) ≤ ENNReal.ofReal M

variable {τ : Types} {CL ε C₁ M : ℝ} {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}

local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "b" => F.secondLapse w g d
local notation "D" => (ENNReal.ofReal C₁ * ENNReal.ofReal ε)
local notation "m" => ENNReal.ofReal M

namespace Size
variable (h : Size F g w d M)
include h

theorem one : 1 ≤ m :=
  le_self_add.trans <| le_self_add.trans <| le_self_add.trans <| le_self_add.trans h

theorem one_le : 1 ≤ M := ENNReal.one_le_ofReal.mp h.one

theorem lapse : F.A₂ w g d ≤ m :=
  le_add_self.trans <| le_self_add.trans <| le_self_add.trans <| le_self_add.trans h

theorem normal_half : mixedComponents F w 2 (1/2) (coordinate (F.vectorN g w Z)) ≤ m :=
  le_add_self.trans <| le_self_add.trans <| le_self_add.trans h

theorem normal : stripSup F w (vectorSize g Z) ≤ m :=
  le_add_self.trans <| le_self_add.trans h

theorem theta : F.tensorNorm g w 2 (F.T₂ w g d) ≤ m := le_add_self.trans h

theorem lapse_half : mixedH F w ⊤ (1/2) b ≤ m :=
  le_add_self.trans (le_self_add.trans h.lapse)

end Size

namespace Factors

variable (H : Datum τ CL ε g k F) (hfirst : First.Output F g w d ε C₁)
include H hfirst

theorem W_multiplier :
    multiplier F g w (vectorSize g W) (F.vectorPLength g w W) ≤ 2 * ENNReal.ofReal C₁ := by
  have he : D ≤ ENNReal.ofReal C₁ :=
    mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr H.ambient.unit)
  rw [two_mul]
  refine add_le_add hfirst.normal (le_trans ?_ (hfirst.derivative_sup.trans he))
  refine iSup₂_mono fun s hs => eLpNorm_mono fun y => ?_
  have hx : F.X w (s,y) ∈ F.S w := F.mem w ⟨hs,trivial⟩
  let x := F.X w (s,y)
  rw [Phase.pullScalar,Phase.pullScalar,
    Real.norm_of_nonneg (show 0 ≤ F.vectorPLength g w W x from Real.sqrt_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ F.vectorDLength g w W x from Real.sqrt_nonneg _)]
  apply le_of_sq_le_sq _ (show 0 ≤ F.vectorDLength g w W x from Real.sqrt_nonneg _)
  rw [LapseMultipliers.derivative_sq H hx]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem dr_negative :
    mixedComponents F w 2 (-1/2) (coordinate (F.dP g w (F.r w g d))) ≤ ENNReal.ofReal CL * D :=
  (Forcing.gradient_negative H (H.inverse.regular_r H.ambient d)).trans
    (mul_le_mul_right hfirst.r_half _)

end Factors
end Curvature.Initial.ForcedStrip.SecondLapse
