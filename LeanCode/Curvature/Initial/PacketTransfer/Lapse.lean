import Curvature.Initial.NormalPacket
import Curvature.Initial.LowBounds.Measures
import Curvature.Initial.LowBounds.Fields
import Curvature.Initial.StripSelection.Basic

/-!
# Transferring the two weak normal-lapse norms

Lemma `st:initial-angular:forced-strip:inputs`, (L1). Both
components use the actual derivatives of the same inverse.
The fourth norm uses the area density, while the fractional
norm uses the planar Fourier measure.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.PacketTransfer
open Parabolic.Graph (Field Ambient Label Plane Φ slope speed strip)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open Extension.Classical (Setup Matrix3)
open Local (rotate)
open Continuity (times box Incoming Prepared)
open Sobolev (axis)
open SelectedStrip (Preparation)
open Continuity (Na area leafSup incoming_prefix)
open NormalLapseEstimate (Nq)
open StripSelection (Frame phase)
open ForcedStrip (Phase Low)
open ForcedStrip.Norms (leafLp mixedLp timeSup mixedH leafH)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}

variable {C ε d : ℝ} {g k : Field} {F : Phase} {w : Sphere} {S : WithTop ℝ}
    {u : Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    (H : TrialPrefix C ε g k (F.Q w) u 2 d) (he : EqOn (F.f w) u.solution.f (box 2))

local notation "g'" => rotate (F.Q w) g
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

include H he

theorem fourth :
    mixedLp F g w ⊤ 4 (F.q g w) = NormalPacket.essential g' f' 4 (Na c' g' f' dt') := by
  have hc := (NormalLapseRecovery.data_Na H).smooth.continuousOn
  rw [LowBounds.mixed_eq H he (fun z hz => LowBounds.q_eq H he hz) hc
    (by norm_num : (1:ℝ≥0∞) ≤ 4) (by finiteness)]
  exact SelectedStrip.sup_eq_essential
    (Y := fun t => eLpNorm (fun y => Na c' g' f' dt' (t,y)) 4 (area g' f' t))
    (SelectedStrip.lower_area H.prefix H.measures.metric.continuous hc (by norm_num) (by finiteness))

theorem negative :
    mixedH F w 2 (-1/2) (F.nScalar g w (F.q g w)) =
      BranchEnergy.mixed 2 (-1/2) (Function.curry (Nq c' g' f' dt')) := by
  have heq : EqOn (F.nScalar g w (F.q g w) ∘ F.X w) (Nq c' g' f' dt') (box 2) :=
    fun z hz => LowBounds.nq_eq H he hz
  have hd := StripParabolic.equivalent (NormalLapseRecovery.data_Nq H) heq
  have hc := StripParabolic.level_cont (StripParabolic.cast_data hd)
    (by norm_num : (-1/2:ℝ) ≤ 3)
  have hm : AEMeasurable (fun s => leafH F w s (-1/2) (F.nScalar g w (F.q g w)))
      ForcedStrip.Norms.timeMeasure := hc.aemeasurable measurableSet_Icc
  rw [mixedH,ForcedStrip.Norms.timeLp,if_pos hm,BranchEnergy.mixed]
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs
  change ForcedStrip.Norms.size (-1/2) (fun y => ((F.nScalar g w (F.q g w) (F.X w (s,y)):ℝ):ℂ)) =
    ForcedStrip.Norms.size (-1/2) (fun y => ((Nq c' g' f' dt' (s,y):ℝ):ℂ))
  apply congrArg (ForcedStrip.Norms.size (-1/2))
  funext y
  exact congrArg Complex.ofReal (heq (show (s,y) ∈ box 2 from ⟨hs,trivial⟩))

theorem transfer {K : ℝ} (hq : NormalPacket.Result c' g' f' dt' K ε) :
    mixedLp F g w ⊤ 4 (F.q g w) + mixedH F w 2 (-1/2) (F.nScalar g w (F.q g w)) ≤
      ENNReal.ofReal (K*ε) := by
  rw [fourth H he,negative H he,add_comm]
  exact (add_le_add (le_add_self.trans le_self_add) le_rfl).trans hq.bound

theorem normal_mem {K : ℝ} (hq : NormalPacket.Result c' g' f' dt' K ε) {s : ℝ}
    (hs : s ∈ times 2) :
    MemLp (fun y => F.nScalar g w (F.q g w) (F.X w (s,y))) 2 (F.chartArea g w s) := by
  rw [LowBounds.area_eq H he hs]
  exact (hq.mem s hs).ae_eq (.of_forall fun y =>
    (LowBounds.nq_eq H he (z := (s,y)) ⟨hs,trivial⟩).symm)

end Curvature.Initial.PacketTransfer
