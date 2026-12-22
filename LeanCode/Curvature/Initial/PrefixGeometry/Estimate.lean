import Curvature.Initial.PrefixGeometry.Improved

/-!
# Obtaining the closed-prefix geometric bounds

Lemma `st:fd067-2:geometry`. Control the covector components
by the normal difference and slope. This avoids an additional
comparison of the ambient inverse metric with the identity.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PrefixGeometry
open Parabolic.Graph (Field Ambient Plane Label Φ metric weight slope)
open RicciCoordinates (Mat form grad)
open Sobolev (axis)
open Local (rotate)
open Continuity (times box a bulk leafSup gradLength thetaLength tangentLength)
open SpatialBounds (induced thetaSize Bγ gammaChange gammaConnection planeSup normalError pointError Geometry geometricSum BγSize)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
open Parabolic.Graph (form_N form_N_self form_N_vertical W_pos)
open Continuity (length)

variable {C ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

private theorem combine {x y z p q r L B ε : ℝ} (h₁ : x ≤ L * ε) (h₂ : y ≤ 4 * (L * ε))
    (h₃ : z ≤ L * ε) (h₄ : p ≤ 2 * (L * ε))
    (h₅ : q ≤ (2*B + 2*L)*ε) (h₆ : r ≤ 4*((2*B + 2*L)*ε)) (hp : 0 ≤ L*ε) :
    x+y+z+p+q+r ≤ (20*L + 10*B)*ε := by
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hp]

theorem pointwise {L B : ℝ} (hl : 1 ≤ L) (hb : 1 ≤ B) (he : 0 < ε)
    (m : GraphMeasures.Data b g f dt) (h₀ : ∀ y, f (-2,y) = -2)
    (hn : ∀ w ∈ box b, normalError g f w ≤ L*ε)
    (hs : ∀ w ∈ box b, ‖slope f w‖ ≤ L*ε)
    (ha : ∀ w ∈ box b, |a g f dt w - 1| ≤ B*ε) (w : Label) (hw : w ∈ box b) :
    pointError g f dt w ≤ (20*L + 10*B)*ε := by
  have ht (z) (hz : z ∈ box b) : |dt z - 1| ≤ (2*B + 2*L)*ε := by
    refine (speed_bound m hz).trans ?_
    linarith only [ha z hz,hn z hz]
  have hL := zero_lt_one.trans_le hl
  have hB := zero_lt_one.trans_le hb
  exact combine ((vertical_bound m).trans (hn w hw)) ((horizontal_bound m).trans
    (mul_le_mul_of_nonneg_left (hs w hw) (by norm_num))) (hs w hw)
    ((weight_bound m hw).trans (mul_le_mul_of_nonneg_left (hn w hw) (by norm_num)))
    (ht w hw) (height m (by positivity) h₀ ht w hw) (by positivity)

variable {L B : ℝ} (H : NormalizedPrefix C ε g k Q u b)
    (hl : 1 ≤ L) (hb : 1 ≤ B)
    (h : PrefixTilt.Result b H.prefix.cap ε Q g u.solution.f u.solution.dt L)
    (h₁ : bulkSize b H.prefix.cap (rotate Q g) u.solution.f u.solution.dt ≤ ENNReal.ofReal (B*ε))
    (h₂ : traceSize b H.prefix.cap (rotate Q g) u.solution.f u.solution.dt ≤ ENNReal.ofReal (B*ε))
local notation "g'" => rotate Q g
local notation "k'" => rotate Q k
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt

include hl hb h h₁ h₂

theorem point_bound (w : Label) (hw : w ∈ box b) :
    pointError g' f' dt' w ≤ allowance L B * ε := by
  have he := H.prepared.positive_size
  have ht := scalar hl hb he h₁
  refine pointwise (L := L*(1+B)) (le_trans hl (le_mul_of_one_le_right
    (zero_le_one.trans hl) (le_add_of_nonneg_right (zero_le_one.trans hb)))) hb he H.measures
    (H.flat (-2) ⟨le_rfl,by norm_num⟩) (fun z hz => (h.normal z hz).trans ht)
    (fun z hz => (h.slope z hz).trans ht)
    (lapse H (zero_lt_one.trans_le hb) (le_add_self.trans h₂)) w hw

theorem from_inputs {CL : ℝ} (hc : 0 < CL)
    (ha : bulk b g' f' ⊤ (fun w => a g' f' dt' w - 1) ≤ ENNReal.ofReal (CL * ε)) :
    Geometry b H.prefix.cap Q g f' dt' ε CL (allowance L B) where
  geometric := geometric hl hb H.prepared.positive_size h h₁
  pointwise := point_bound H hl hb h h₁ h₂
  lapse := lapse H hc ha
  metric_derivative w hw := (h.connection w hw).trans (mul_le_mul_of_nonneg_right (below hl hb)
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  metric_bounds := connection hl hb H.prepared.positive_size h h₂

end Curvature.Initial.PrefixGeometry
