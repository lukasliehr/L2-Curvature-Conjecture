import Curvature.WaveAtlas.Transition.Continuation

/-!
# Uniqueness in normal labels with harmonic time

Lemma `st:a15-collar:transition`. Apply closed-cone continuation
to the original metrics and their time reflections. The speed
bound is needed only for the first metric. Both the terminal time
slices and the moving spherical boundary are included.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.WaveAtlas.Transition

open Einstein
open Sobolev (axis Domain)
open Registration
open Registration.Gauge (cap cone Clock Field)
local notation "Ω" => Einstein.NormalFlow.slab


variable {T d C D a : ℝ} {U : Set (Domain 3)} {g h : Field}

theorem Window.both (W : Window T d C D a U)
    (hg : NormalMetric (Ω T U) g) (hh : NormalMetric (Ω T U) h)
    (hv : EqOn g h (cap 0 d)) (hj : EqOn (jet g) (jet h) (cap 0 d))
    (hs : Speed (Ω T U) g C) (t : ℝ) (ht : |t| ≤ a) (x : Domain 3)
    (hx : ‖x‖ ≤ d-D*|t|) : g (point t x) = h (point t x) := by
  have hm : |t| ∈ Icc 0 a := ⟨abs_nonneg _,ht⟩
  have hb : point (-|t|) x ∈ cap (-|t|) (d-D*|t|) :=
    Gauge.cap_point.mpr (mem_closedBall.mpr (by rwa [dist_zero_right]))
  rcases le_total t 0 with hneg|hpos
  · have H := congrArg Prod.fst (W.past hg hh hv hj hs |t| hm hb)
    change g (point (-|t|) x) = h (point (-|t|) x) at H
    rwa [abs_of_nonpos hneg,neg_neg] at H
  have hv' : EqOn (g ∘ reflection) (h ∘ reflection) (cap 0 d) := by
    intro z hz
    rw [Function.comp_apply,Function.comp_apply,reflection_cap hz]
    exact hv hz
  have hj' := reflect_jet W.openSet hg hh hj W.initial
  have H := congrArg Prod.fst (W.past (hg.reflect W.openSet) (hh.reflect W.openSet)
    hv' hj' hs.reflect |t| hm hb)
  change g (reflection (point (-|t|) x)) = h (reflection (point (-|t|) x)) at H
  rwa [reflection_point,neg_neg,abs_of_nonneg hpos] at H

theorem transition (ho : IsOpen U) (hu : closedBall 0 d ⊆ U) (hd : 0 < d) (hT : 0 < T)
    (hg : NormalMetric (Ω T U) g) (hh : NormalMetric (Ω T U) h)
    (hv : EqOn g h (cap 0 d)) (hj : EqOn (jet g) (jet h) (cap 0 d))
    (hs : Speed (Ω T U) g C) (hC : 0 < C) (hCD : C < D)
    (ha : 0 < a) (ha' : a < min T (d / D)) :
    ∀ t : ℝ, |t| ≤ a → ∀ x : Domain 3, ‖x‖ ≤ d-D*|t| → g (point t x) = h (point t x) :=
  Window.both ⟨ho,hu,hd,hT,hC,hCD,ha,ha'⟩ hg hh hv hj hs

end Curvature.WaveAtlas.Transition
