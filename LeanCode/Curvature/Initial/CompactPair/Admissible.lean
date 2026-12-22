import Curvature.Initial.CompactPair.Regular
import Curvature.Initial.CompactPair.Absolute

/-!
# Uniform spatial integrability for this fixed cap pair

Only qualitative compactness is used. It gives no uniform control
of higher derivatives over a family of different pairs.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CompactPair
open Angular (Sphere Space)
open Parabolic.Graph (Ambient Field)
open DiagonalCaps (Geometry Caps Side pairing)
open Inversion (Seed Amplitude flat)
open Differentiate (unit normalization)
open StructuredSymbol (Pair Symbol S1)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable (P : Pair)

theorem admissible_of_compact {M : Coefficient}
    (hc : ContinuousOn (fun p : Domain => M p.1 p.2.1 p.2.2) (region P))
    (hz : ∀ w ∈ P.pair.left.cap, ∀ z ∈ P.pair.right.cap,
      ∀ x : Ambient, P.G.R₀ < ‖x‖ → M x w z = 0) : Admissible P M := by
  classical
  let K := closedBall (0:Ambient) P.G.R₀
  let W := K ×ˢ (P.pair.left.cap ×ˢ P.pair.right.cap)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hw : IsCompact W :=
    hk.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hs : W ⊆ region P := fun _ h => ⟨trivial,h.2⟩
  obtain ⟨B,hB⟩ := hw.exists_bound_of_continuousOn (hc.mono hs)
  let v : Ambient → ℝ := K.indicator (fun _ => B)
  have hi : MemLp v 1 P.G.volumeG :=
    memLp_indicator_const _ hk.measurableSet B (.inr hk.measure_lt_top.ne)
  refine ⟨?_,_,hi.2,fun w hw z hz' => eLpNorm_mono fun x => ?_⟩
  · have hm := hc.measurable_piecewise (continuousOn_const (c := (0:ℂ))) (measurable_region P)
    rw [onRegion,← Set.piecewise_eq_indicator]
    exact hm
  by_cases hx : x ∈ K
  · rw [show v x = B from indicator_of_mem hx _]
    exact (hB (x,w,z) ⟨hx,hw,hz'⟩).trans (le_abs_self _)
  rw [hz w hw z hz' x (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hx)),norm_zero]
  exact norm_nonneg _

theorem admissible : Admissible P (adjoint P) :=
  admissible_of_compact P (continuous_adjoint P) fun w _ z _ _ hx => adjoint_zero P w z hx

end Curvature.Initial.CompactPair
