import Curvature.Initial.SelectedGraphs.Constants

/-!
# A single bound and a common input size for the selected graphs
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedGraphs
open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient Label Plane)
open Inversion (Seed)
open SelectedStrip (Preparation)
open StripSelection (Frame phase)
open CutoffData (U R)
open NormalPacket (Member)
open ForcedStrip (Datum)
open SelectedCartesian (da dN dTheta)
open ShellPointwise (errors gradLength dPa)
open Continuity (dV)
open Bounds (GraphData)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Choices} {A : Setup c} {p : Parameters A} {P : Preparation p}
    {φ : CutoffData.Spatial} {D : CutoffInput p} {S : Member P D} {B : Frame}

namespace Constants
variable (W : Constants P φ)

def scale := max W.common (max (2 * Cm P) (max W.point (max (4 * (W.point + 1))
    (max (2 * W.trace) (max W.angular (max W.normal (max W.theta W.logCost)))))))

structure Dominates (W : Constants P φ) (L : ℝ) : Prop where
  common : W.common ≤ L
  metric : 2 * Cm P ≤ L
  point : W.point ≤ L
  hessian : 4 * (W.point + 1) ≤ L
  trace : 2 * W.trace ≤ L
  angular : W.angular ≤ L
  normal : W.normal ≤ L
  theta : W.theta ≤ L
  logarithm : W.logCost ≤ L

theorem dominates : Dominates W W.scale := by
  have hh : W.scale ≤ W.scale := le_rfl
  unfold scale at hh
  simp only [max_le_iff] at hh
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := hh
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩

theorem scale_one : 1 ≤ W.scale := W.common_one.trans W.dominates.common

def Cb := 16 * W.scale

theorem Cb_one : 1 ≤ W.Cb :=
  one_le_mul_of_one_le_of_one_le (by norm_num) W.scale_one

theorem le_Cb : W.scale ≤ W.Cb :=
  le_mul_of_one_le_left (zero_le_one.trans W.scale_one) (by norm_num)

def threshold :=
  min W.δ (min W.buffer.δ (min (GluedLeaves.threshold P (SelectedCutoff.cost φ))
    (min (ForcedStrip.Second.threshold W.CL) (4 * W.Cb)⁻¹)))

theorem positive : 0 < W.threshold := by
  have hh := W.Cb_one
  exact lt_min W.range.1 (lt_min W.buffer.small.1
    (lt_min (GluedLeaves.threshold_mem ..).1
      (lt_min (ForcedStrip.Second.threshold_mem W.one).1 (by positivity))))

theorem below : W.threshold ≤ P.threshold := (min_le_left ..).trans W.range.2

theorem unit : W.threshold ≤ 1 := (P.bounds W.below).2.1

theorem small : W.Cb * W.threshold ≤ 1/4 := by
  have hC := W.Cb_one
  have he : W.threshold ≤ (4 * W.Cb)⁻¹ :=
    (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  rw [← one_div,le_div_iff₀ (by positivity)] at he
  linarith only [he]

theorem le_bound {ε : ℝ} (hs : ε ≤ W.threshold) :
    ε ≤ W.δ ∧ ε ≤ W.buffer.δ ∧ ε ≤ GluedLeaves.threshold P (SelectedCutoff.cost φ) ∧
    ε ≤ ForcedStrip.Second.threshold W.CL :=
  ⟨(le_min_iff.mp hs).1,(le_min_iff.mp (le_min_iff.mp hs).2).1,
    (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp hs).2).2).1,
    (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp hs).2).2).2).1⟩

theorem half {ε : ℝ} (he : 0 ≤ ε) (hs : ε ≤ W.threshold) :
    W.point * ε ≤ 1/2 :=
  (mul_le_mul (W.dominates.point.trans W.le_Cb) hs he (zero_le_one.trans W.Cb_one)).trans
    (W.small.trans (by norm_num))

end Constants

end Curvature.Initial.SelectedGraphs
