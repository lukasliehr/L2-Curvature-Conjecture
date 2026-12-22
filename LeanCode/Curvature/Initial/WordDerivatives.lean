import Curvature.Initial.WordDerivatives.Estimate
import Curvature.Initial.WordDerivatives.Profile

/-!
# One derivative on a bounded frequency input

Lemma `st:fd085-1:word-derivatives`. The hypotheses on the three
leading terms apply just to the specified input multiplied by its
radius. The derivative of the amplitude uses the trace estimate on
the actual leaves of that same plus phase.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Initial.WordDerivatives
open ScalarAssembly (extended)
open ScalarSigns (timesRadius)
open Optical.NormalData (plus)
open PacketInput (Parameters Input Word)
open SmoothProfile (Sizes)
open Differentiate (normalization)

def C₀ := √(8*π^2 * normalization^2 * (2:ℝ)^(3/2:ℝ) * (3/2))

theorem estimate {P : Parameters} {ε C P₀ : ℝ} {D : Input P ε} {W : Word}
    (hs : Sizes D W C) (h : Bounds.D)
    (hm : MemLp (D.phase.T plus (bounded hs) h) 2 volume) (hP : 0 ≤ P₀)
    (hlead : ∀ j, extended (D.phase.T plus (leading_bounded hs j) (timesRadius h)) ≤
      ENNReal.ofReal P₀ * ‖(timesRadius h).val‖ₑ) :
    Bound (D.phase.T plus (bounded hs) h)
      (√3 * (P₀ + C₀ * C * ε) * ‖(timesRadius h).val‖) := by
  have hc := zero_lt_one.trans_le hs.one
  have hε := D.size.1
  have hh := from_leaf D.phase plus (bounded hs) (smooth hs) (leading_bounded hs)
    (partial_bounded hs) (by positivity : 0 ≤ (2:ℝ)^(3/2:ℝ) * (3/2)) (mul_nonneg hc.le hε.le)
    (density D) (leaf hs) h hm hP hlead
  unfold C₀
  rw [← mul_assoc _ ((2:ℝ)^(3/2:ℝ)) (3/2),← mul_assoc _ C ε] at hh
  exact hh

end Curvature.Initial.WordDerivatives
