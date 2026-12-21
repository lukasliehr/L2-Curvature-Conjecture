import Curvature.Initial.ForcedStrip.FirstNormal.Bulk.Transfer
import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.Outer

/-!
# Size of the endomorphism correction

Lemma 49.22 (`st:initial-angular:W-bounds`). For the endomorphism
itself the small time-uniform fourth norm of the projected lapse
gradient suffices. For its derivative, take the product of two
fourth norms before using the energy of the projected gradient.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (frame times dV derivativeLength)
open Phase (coordinate)
open Norms (timeMeasure timeLp leafLp mixedLp magnitude leafH mixedH stripLp stripSup mixedComponents)
open Low (vectorSize kArray)
open VectorTrace (normalForm magnitude_continuous)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}

namespace Bulk
variable (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)

local notation "W" => F.W w g d
local notation "T" => F.T₁ w g d
local notation "m" => normalForm F g w T
local notation "p" => F.dP g w (F.a g w)
local notation "β" => B F g w d
local notation "Z" => ENNReal.ofReal (CL*ε)
local notation "M₁" => F.M₁ w g d

include H hsmall

theorem endomorphism :
    mixedLp F g w 2 4 (magnitude g β) ≤ 4 * M₁ := by
  have hc := magnitude_continuous H (regular_B H d)
  refine (mixed_W H d hc (p_continuous H w) (p_top H w) (A := 2) ?_).trans ?_
  · intro x hx
    have hh := B_le H d hx (Volume.half H w hsmall x hx)
    have h₀ : 0 ≤ magnitude g β x := Norms.length_nonneg _ _
    have he := ENNReal.ofReal_le_ofReal hh
    rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (show 0 ≤ vectorSize g p x from Real.sqrt_nonneg _)),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] at he
    rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,Real.norm_of_nonneg h₀,
      Real.norm_of_nonneg (show 0 ≤ vectorSize g p x from Real.sqrt_nonneg _),
      Real.norm_of_nonneg (show 0 ≤ vectorSize g W x from Real.sqrt_nonneg _)]
    exact he
  · have hh : Z ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
    exact (mul_le_mul_left (mul_le_of_le_one_right zero_le hh) _).trans_eq (by ring)

theorem correction_estimate {A : ℝ≥0∞}
    (hW : Estimate F g w 4 (F.vectorDLength g w W) A) :
    Estimate F g w 2
      (fun x => 2 * (2 * (vectorSize g p x * F.vectorDLength g w W x) +
        vectorSize g W x * (2 * F.vectorDLength g w p x + 4 * (vectorSize g p x)^2)))
      (2 * (2 * (8 * Z * A) + M₁ * (2 * (29 * Z) + 4 * (8 * Z)^2))) := by
  have hu := p_four H hsmall w
  have hv := dp_two H hsmall w
  have ha := ((hu.product hW).scale 2)
  have hb := ((hv.scale 2).add (hu.sq.scale 4) (by norm_num)).left (W_continuous H d)
  have he := (ha.add hb (by norm_num)).scale 2
  simp only [Nat.cast_ofNat] at he
  exact he

end Bulk
end Curvature.Initial.ForcedStrip.FirstNormal
