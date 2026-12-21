import Curvature.Initial.ForcedStrip.FirstNormal.Bulk.Low
import Curvature.Initial.ForcedStrip.FirstNormal.Derivative.Inputs
import Curvature.Initial.ForcedStrip.VectorTrace.Time

/-!
# Multiplication by the first variation of the unit normal

Lemma 49.22 (`st:initial-angular:W-bounds`). A mixed fourth norm
gains the square root of the interval length. In the estimate on a
single geometric leaf the normal variation is bounded pointwise.
Neither step replaces an essential bound by an ordinary supremum.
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
local notation "Z" => ENNReal.ofReal (CL*ε)
local notation "M₁" => F.M₁ w g d

include H

theorem dk_estimate (w : Sphere) : Estimate F g w 2 (derivativeLength g k) Z :=
  ⟨(full_tensor H (regular_k H w)).congr (fun _ hx => derivativeLength_eq H hx),dk_two H w⟩

theorem mixed_W {u v : Ambient → ℝ} (hu : ContinuousOn u (F.S w))
    (hv : ContinuousOn v (F.S w)) (ht : mixedLp F g w ⊤ 4 v ≤ Z)
    {A : ℝ≥0∞}
    (he : ∀ x ∈ F.S w, ‖u x‖ₑ ≤ A * ‖v x‖ₑ * ‖vectorSize g W x‖ₑ) :
    mixedLp F g w 2 4 u ≤ A * M₁ * Z * 2 := by
  have hm := VectorTrace.Mixed.leaf_measurable H hu (by norm_num : (4:ℝ≥0∞) ≠ 0) (by norm_num)
  rw [mixedLp,timeLp,if_pos hm]
  refine le_trans (eLpNorm_mono_enorm_ae ?_) (VectorTrace.Time.time_const _).le
  have hh := LapseMultipliers.ae_leaf (n := 4) (by simpa using ht :
    mixedLp F g w ⊤ (↑(4:ℕ)) v ≤ Z)
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc,
    hh] with s hs h₁
  rw [enorm_eq_self,enorm_eq_self]
  have h₂ : leafLp F g w s 4 v ≤ Z := by simpa using h₁
  have hc : Continuous (F.pullScalar w v s) :=
    hv.comp_continuous (F.chart w hs).1.continuous (fun _ => F.mem w ⟨hs,trivial⟩)
  refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 4 hc.aestronglyMeasurable ?_)
    (mul_le_mul_right h₂ _)
  refine .of_forall fun y => ?_
  have hx := F.mem w (z := (s,y)) ⟨hs,trivial⟩
  have hb : ‖vectorSize g W (F.X w (s,y))‖ₑ ≤ M₁ := le_iSup₂_of_le _ hx le_rfl
  rw [Phase.pullScalar,Phase.pullScalar,mul_right_comm A M₁]
  exact (he _ hx).trans (mul_le_mul_right hb _)

include hsmall

theorem p_four (w : Sphere) :
    Estimate F g w 4 (vectorSize g (F.dP g w (F.a g w))) (8 * Z) :=
  ⟨p_continuous H w,p_strip_four H hsmall w⟩

theorem theta_four (w : Sphere) :
    Estimate F g w 4 (magnitude g (F.thetaArray g w)) (8 * Z) :=
  ⟨theta_continuous H w,theta_strip_four H hsmall w⟩

end Bulk
end Curvature.Initial.ForcedStrip.FirstNormal
