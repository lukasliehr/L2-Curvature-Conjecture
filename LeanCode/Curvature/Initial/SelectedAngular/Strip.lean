import Curvature.Initial.SelectedAngular.Bounds
import Curvature.Initial.SelectedGradientBounds
import Curvature.Initial.SelectedRound
import Curvature.Initial.StripInputs

/-!
# Vertical integration on any selected family
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SelectedAngular
open Angular (Sphere planeAt)
open ForcedStrip (Phase Types Direction Datum)
open Parabolic.Graph (Field Ambient Label Plane)
open CutoffData (R U Spatial)
open Continuity (times box)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

open Annulus (CutoffInput Parameters)
open SelectedStrip (Preparation)
open StripSelection (Frame phase)
open NormalPacket (Member)
open ForcedStrip

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {CL M ε₀ : ℝ} (P : Preparation p) (D : CutoffInput p)
    (S : Member P D) (B : Frame)
local notation "F" => phase S B
local notation "ε" => D.d.η.toReal

def bound (CL Cp : ℝ) := budget CL (SelectedGradientBounds.constant CL Cp)

theorem bound_one (hc : 1 ≤ CL) (Cp : ℝ) : 1 ≤ bound CL Cp :=
  budget_one hc _

theorem metric (hd : ε ≤ P.threshold) (hp : 0 < ε) (x : Ambient) :
    ‖D.g x - 1‖ ≤ 3 * P.Cp * ε := by
  rw [mul_assoc]
  exact Continuity.frobenius ((P.prepared D hd hp).component x)

theorem speed (w : Sphere) (z : Label) (hz : z ∈ box 2) : |(F).dt w z| ≤ 2 := by
  let m := S.member (B.Q w) (B.orthogonal w)
  have he := ((m.bounds 2 (right_mem_Icc.mpr (by norm_num))).geometry.pointwise z hz).trans S.height
  have hh : |m.graph.solution.dt z - 1| ≤ 1/4 := by
    refine le_trans ?_ he
    unfold SpatialBounds.pointError
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (abs_nonneg _))
  change |m.graph.solution.dt z| ≤ _
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩

theorem strip (H : Datum CutoffData.types CL ε D.g D.k F)
    (hd : ε ≤ P.threshold) (hs : ε ≤ ForcedStrip.Second.threshold CL) (w : Sphere)
    (x : Ambient) (hx : x ∈ (F).inside w) :
    ArcBounds (R F) w x (bound CL P.Cp * ε) := by
  have ht := metric P D hd H.ambient.positive
  have hl := SelectedGradientBounds.constant_one H.ambient.constant P.witness.constant
  let hD : Direction w :=
    SelectedRound.direction (CapArea.frame w 0) ((CapArea.frame w).norm_eq_one 0)
  exact arc H hs (zero_le_one.trans hl) (speed P D S B w)
    (fun d _ hy => SelectedGradientBounds.gradient H hs ht P.witness.constant d hy) hD hx

end Curvature.Initial.SelectedAngular
