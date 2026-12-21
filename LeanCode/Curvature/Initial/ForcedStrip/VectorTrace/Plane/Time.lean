import Curvature.Initial.ForcedStrip.VectorTrace.Plane.Laplacian
import Curvature.Initial.ForcedStrip.VectorTrace.Path

/-!
# Planar estimates in the time norm

Proposition 49.20, `st:initial-angular:vector-trace-prop`. The time
functions are represented by norms of continuous paths. Thus the
measurability check in the horizontal time norm holds independently
of any estimate on the geometric right hand side.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Parabolic.Graph (Plane)
open Sobolev (Hs)
open Norms (Horizontal Represents size timeMeasure timeLp)
open Continuity (times)
open Trace (high Strong)

namespace Planar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
attribute [local instance 50] InnerProductSpace.complexToReal

variable {f : ℝ → Plane → ℝ} {p : ℝ → Strong}
    (hc : ContinuousOn p (times 2))
    (hf : ∀ s ∈ times 2, ContDiff ℝ ∞ (f s))
    (hr : ∀ s ∈ times 2, Represents (fun y => (f s y : ℂ)) (p s))

include hc hr

theorem time_size :
    timeLp 2 (fun s => size 2 (fun y => (f s y : ℂ))) = eLpNorm (high ∘ p) 2 timeMeasure :=
  timeLp_enorm (high.continuous.comp_continuousOn hc) fun s hs =>
    ((hr s hs).lower (by norm_num : (2:ℝ) ≤ 3)).size_eq

theorem time_value :
    timeLp 2 (fun s => eLpNorm (f s) 2 volume) =
      eLpNorm (Hs.lower (by norm_num : (0:ℝ) ≤ 2) ∘ high ∘ p) 2 timeMeasure := by
  refine timeLp_enorm ((Hs.lower (by norm_num : (0:ℝ) ≤ 2)).continuous.comp_continuousOn
    (high.continuous.comp_continuousOn hc)) ?_
  intro s hs
  exact value_norm (Norms.physical (((hr s hs).lower (by norm_num : (2:ℝ) ≤ 3)).lower
    (by norm_num : (0:ℝ) ≤ 2)))

include hf

theorem time_trace :
    timeLp 2 (fun s => eLpNorm (laplacian (f s)) 2 volume) =
      eLpNorm (Δ ∘ high ∘ p) 2 timeMeasure :=
  timeLp_enorm (Δ.continuous.comp_continuousOn (high.continuous.comp_continuousOn hc))
    fun s hs => laplace_norm (hf s hs) ((hr s hs).lower (by norm_num : (2:ℝ) ≤ 3))

theorem time_partial (i j : Fin 2) :
    timeLp 2 (fun s => eLpNorm (partial₂ i j (f s)) 2 volume) =
      eLpNorm (R i j ∘ high ∘ p) 2 timeMeasure :=
  timeLp_enorm ((R i j).continuous.comp_continuousOn (high.continuous.comp_continuousOn hc))
    fun s hs => partial_norm (hf s hs) ((hr s hs).lower (by norm_num : (2:ℝ) ≤ 3)) i j

theorem time_identity :
    timeLp 2 (fun s => size 2 (fun y => (f s y : ℂ))) =
      timeLp 2 (fun s => eLpNorm (f s - laplacian (f s)) 2 volume) := by
  rw [time_size hc hr]
  exact (timeLp_enorm (high.continuous.comp_continuousOn hc) (b := fun s =>
    eLpNorm (f s - laplacian (f s)) 2 volume) fun s hs =>
      (plane_identity (hf s hs) (hr s hs)).symm.trans
        ((hr s hs).lower (by norm_num : (2:ℝ) ≤ 3)).size_eq).symm

theorem time_lower :
    timeLp 2 (fun s => size 2 (fun y => (f s y : ℂ))) ≤
      timeLp 2 (fun s => eLpNorm (f s) 2 volume) +
      timeLp 2 (fun s => eLpNorm (laplacian (f s)) 2 volume) := by
  rw [time_size hc hr,time_value hc hr,time_trace hc hf hr]
  have h := high.continuous.comp_continuousOn hc
  refine le_trans (le_of_eq (eLpNorm_congr_norm_ae ?_)) (eLpNorm_sub_le
    (PlanarHeat.mem ((Hs.lower (by norm_num : (0:ℝ) ≤ 2)).continuous.comp_continuousOn h)).1
    (PlanarHeat.mem (Δ.continuous.comp_continuousOn h)).1 (by norm_num))
  exact .of_forall fun s => (shift_norm (high (p s))).symm.trans
    (congrArg norm (shift_eq _))

theorem time_upper (i j : Fin 2) :
    timeLp 2 (fun s => eLpNorm (partial₂ i j (f s)) 2 volume) ≤
      timeLp 2 (fun s => size 2 (fun y => (f s y : ℂ))) := by
  rw [time_partial hc hf hr,time_size hc hr]
  exact eLpNorm_mono fun s => R_bound i j _

end Planar
end Curvature.Initial.ForcedStrip.VectorTrace
