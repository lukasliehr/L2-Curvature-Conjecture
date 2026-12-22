import Curvature.Initial.StripInputs.Datum
import Curvature.Initial.LowBounds

/-!
# Uniform angular data on the original smooth graph, `st:initial-angular:forced-strip:inputs`
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.StripInputs
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open SelectedStrip (Preparation)
open StripSelection (Frame phase)
open ForcedStrip (Types S1 S2 S3 Low Inputs Datum)
open Parabolic.Graph (Field)
open NormalPacket (Member Statement)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {CS Cq CL L J ε : ℝ} {g k : Field}

variable (P : Preparation p) (R : Types)

def spatial (P : Preparation p) := LowBounds.constant P.Cp P.CL P.CG

theorem spatial_one : 1 ≤ spatial P := LowBounds.constant_one ..

theorem low (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) (hp : 0 < D.d.η.toReal)
    (U : Member P D) (B : Frame) (hq : Statement P D U Cq)
    (hC : 1 ≤ Cq) (hc : spatial P + Cq ≤ CL) (hk : StripSecond.constant P.Cp ≤ CL) :
    Low CL D.d.η.toReal D.g D.k (phase U B) := by
  have H := LowBounds.selected P D hs hp U B
  have hL : spatial P ≤ CL := (le_add_of_nonneg_right (zero_le_one.trans hC)).trans hc
  have ha := mul_le_mul_of_nonneg_right hL hp.le
  have hb := ENNReal.ofReal_le_ofReal ha
  refine ⟨?_,fun w => (H w).theta.trans hb,fun w => (H w).normal.trans hb,
    fun w z hz => ((H w).height z hz).trans ha,fun w => (H w).drift.trans hb,
    fun w => (H w).connection.trans hb,fun w s ht y => ((H w).metric s ht y).trans ha,
    fun w s ht => ((H w).metric_derivative s ht).trans hb,second P D hs hp U B hk⟩
  intro w
  exact (PacketTransfer.lapse P D hs hp U B hq w (zero_le_one.trans (spatial_one P))
    (zero_le_one.trans hC) (H w).lapse).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc hp.le))

/-- The constant is chosen before the input and also works for
any horizontal frames and any maximal family for that input. -/
theorem uniform :
    ∃ CL : ℝ, 1 ≤ CL ∧ ∃ εa ∈ Ioc (0:ℝ) P.threshold,
      εa ≤ 1 ∧ CL * εa ≤ 1/4 ∧ Result P R CL εa := by
  obtain ⟨CS,hCS,Cq,hCq,δ,hδ,hw⟩ := witnesses P
  let L := max CS (max (cost P R) (max (spatial P + Cq) (StripSecond.constant P.Cp)))
  have h₀ : CS ≤ L := le_max_left ..
  have hL := hCS.trans h₀
  obtain ⟨ha,hb,hc⟩ := cutoff_bounds P hL hδ.2
  refine ⟨L,hL,cutoff P L δ,⟨cutoff_pos P hL hδ.1,ha⟩,hb,hc,?_⟩
  intro D hp hs U B
  obtain ⟨hs',hsmall⟩ := cutoff_small P hs
  obtain ⟨ham,hq⟩ := hw D hp hs'
  have hl := hs.trans ha
  exact datum P R D hl hp U B hsmall ham h₀ ((le_max_left ..).trans (le_max_right ..))
    (low P D hl hp U B (hq U) hCq ((le_max_left ..).trans
      ((le_max_right ..).trans (le_max_right ..)))
      ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))))

theorem inputs :
    ∃ CL : ℝ, 1 ≤ CL ∧ ∃ εa ∈ Ioc (0:ℝ) 1, CL * εa ≤ 1/4 ∧
      ∀ (D : CutoffInput p) (_ : 0 < D.d.η.toReal) (_ : D.d.η.toReal ≤ εa)
        (hs : D.d.η.toReal ≤ P.threshold) (B : Frame),
          Datum R CL D.d.η.toReal D.g D.k (phase (P.uniform D hs) B) := by
  obtain ⟨L,hL,δ,hδ,h₁,h₂,h⟩ := uniform P R
  exact ⟨L,hL,δ,⟨hδ.1,h₁⟩,h₂,fun D hp hd hs B => h D hp hd (P.uniform D hs) B⟩

end Curvature.Initial.StripInputs
