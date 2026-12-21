import Curvature.Initial.ForcedStrip.VectorTrace.Plane.Time
import Curvature.Initial.ForcedStrip.Phase.Image

/-!
# Horizontal elliptic control on an attained graph

Proposition 49.20, `st:initial-angular:vector-trace-prop`. Apply
the exact Fourier identity at each attained time including the
boundary leaves. All spatial integrals here use planar dy.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Ambient Plane)
open Continuity (times)
open Norms (timeLp mixedH)

variable {F : Phase} {w : Sphere} {φ : Ambient → ℝ}
    (hφ : Regular (F.S w) φ) (hp : F.C1Path w φ)

include hφ

theorem pull_smooth (s : ℝ) (hs : s ∈ times 2) :
    ContDiff ℝ ∞ (F.pullScalar w φ s) := by
  have hc := (F.chart w hs).1
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  obtain ⟨O,v,ho,hV,hv,he⟩ := hφ _ (F.mem w (z := (s,y)) ⟨hs,trivial⟩)
  refine ((hv.contDiffAt (ho.mem_nhds hV)).comp y hc.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hc.continuous.continuousAt (ho.mem_nhds hV)] with z hz
  exact (he ⟨hz,F.mem w ⟨hs,trivial⟩⟩).symm

include hp

theorem mixed_identity : mixedH F w 2 2 φ =
    timeLp 2 (fun s => eLpNorm (F.pullScalar w φ s - laplacian (F.pullScalar w φ s)) 2 volume) := by
  obtain ⟨p,hc,hr⟩ := hp
  exact Planar.time_identity hc.continuousOn (pull_smooth hφ) hr

theorem mixed_lower : mixedH F w 2 2 φ ≤
    timeLp 2 (fun s => eLpNorm (F.pullScalar w φ s) 2 volume) +
    timeLp 2 (fun s => eLpNorm (laplacian (F.pullScalar w φ s)) 2 volume) := by
  obtain ⟨p,hc,hr⟩ := hp
  exact Planar.time_lower hc.continuousOn (pull_smooth hφ) hr

theorem mixed_upper (i j : Fin 2) :
    timeLp 2 (fun s => eLpNorm (partial₂ i j (F.pullScalar w φ s)) 2 volume) ≤
    mixedH F w 2 2 φ := by
  obtain ⟨p,hc,hr⟩ := hp
  exact Planar.time_upper hc.continuousOn (pull_smooth hφ) hr i j

end Curvature.Initial.ForcedStrip.VectorTrace
