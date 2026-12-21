import Curvature.Initial.NormalizedPrefix.Chart
import Curvature.Initial.NormalizedPrefix.Orders
import Curvature.Initial.Continuity.Axes
import Curvature.Initial.GraphMeasures.Basic

/-!
# Normalized graph prefixes

Definition `st:fm067-1:graph-prefix`. The input sizes are imposed in
the original axes. The graph and the density use the given direction
and the actual rotated data. All estimates retain the two caps.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial
open Parabolic.Graph (Field Label)
open RicciCoordinates (Mat grad)
open Continuity (times box Prepared InAxes Prefix Incoming incoming_prefix a low high Bootstrap)
open Local (rotate)

structure NormalizedPrefix (C ε : ℝ) (g₀ k₀ : Field) (Q : Mat 3) {S : WithTop ℝ}
    (u : Incoming (rotate Q g₀) (rotate Q k₀) S) (b : ℝ) : Prop where
  prepared : Prepared C ε g₀ k₀
  chart : NormalizedPrefix.Axes Q
  interval : b ∈ Icc (-1:ℝ) 2
  before : (b : WithTop ℝ) < S
  flat : ∀ t ∈ Icc (-2:ℝ) (-1), ∀ y, u.solution.f (t,y) = t
  slope : ∀ w ∈ box b, ‖Parabolic.Graph.slope u.solution.f w‖ ≤ 1
  lapse : ∀ w ∈ box b, a (rotate Q g₀) u.solution.f u.solution.dt w ∈ Icc (3/4:ℝ) (5/4)

namespace NormalizedPrefix

variable {C ε b D : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Incoming (rotate Q g₀) (rotate Q k₀) S} (h : NormalizedPrefix C ε g₀ k₀ Q u b)

include h

theorem time : b ∈ times 2 :=
  ⟨(by norm_num : (-2:ℝ) ≤ -1).trans h.interval.1,h.interval.2⟩

theorem «prefix» : Prefix b u.solution.f u.solution.dt :=
  incoming_prefix u h.time h.before

theorem rotated : InAxes C ε (rotate Q g₀) (rotate Q k₀) :=
  h.prepared.rotated h.chart.orthogonal

theorem measures : GraphMeasures.Data b (rotate Q g₀) u.solution.f u.solution.dt := by
  have hd := h.rotated.continuation
  exact ⟨h.interval.1,h.interval.2,hd.metric,hd.positive,hd.bounds,
    h.prefix.smooth.mono (Continuity.box_mono h.prefix.le_cap),h.prefix.time.derivative,
    h.prefix.positive,h.slope,h.lapse⟩

theorem compact : HasCompactSupport (grad (rotate Q g₀)) :=
  grad_compact (fun x hx => (h.rotated.local_data.exterior x hx).1)

theorem derivative_bound :
    eLpNorm (SpatialBounds.partialLength (rotate Q g₀)) 2 volume +
      eLpNorm (secondPartialLength (rotate Q g₀)) 2 volume ≤ ENNReal.ofReal (√2 * C * ε) :=
  ordered_bound h.rotated.local_data.metric (zero_le_one.trans h.prepared.constant)
    h.prepared.positive_size.le h.rotated.ordered

theorem boot (hD : 1 ≤ D)
    (hl : low b h.prefix.cap (rotate Q g₀) u.solution.f u.solution.dt ≤ ENNReal.ofReal (D*ε))
    (hh : high b h.prefix.cap (rotate Q g₀) u.solution.f u.solution.dt ≤ ENNReal.ofReal (D^2*ε)) :
    Bootstrap u ε D b :=
  ⟨hD,h.time,h.before,h.slope,h.lapse,hl,hh⟩

end NormalizedPrefix
end Curvature.Initial
