import Curvature.Initial.Propagation.Witness
import Curvature.Initial.Propagation.Sizes
import Curvature.Initial.Local.Maximal.Restart

/-!
# Propagation of the improved bounds through time two

Lemma `st:fd067-2:bootstrap`. The pointwise slope and lapse
bounds exclude a finite endpoint before or at time two. Thus
the same input and constants work on every closed prefix in
the full interval, including time two.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Propagation
open Continuity (times Incoming)
open Local (rotate)
open Extension.Classical (Choices Setup)
open Annulus (CutoffInput Parameters)

theorem bootstrap {c : Choices} {A : Setup c} {p : Parameters A} {C D CL CG εL : ℝ}
    (h : Improvement.Witness p C D CL CG εL)
    (d : CutoffInput p) (hd : d.d.η.toReal ≤ εL)
    (hp : Continuity.Prepared C d.d.η.toReal d.g d.k)
    {Q : RicciCoordinates.Mat 3} (hQ : NormalizedPrefix.Axes Q)
    {S : WithTop ℝ} (u : Incoming (rotate Q d.g) (rotate Q d.k) S)
    (hf : ∀ t ∈ times (-1), ∀ y, u.solution.f (t,y) = t)
    (hS : ((-1:ℝ):WithTop ℝ) < S) :
    ((2:ℝ):WithTop ℝ) < S ∧ ∀ b ∈ Icc (-1:ℝ) 2,
      Result C d.d.η.toReal D CL CG d.g d.k Q u b := by
  have hr := (hp.rotated hQ.orthogonal).local_data
  exact of_witness h d hd hp hQ u hf hS (Local.Maximal.restart hr) (fun _ => history u hr hf)

end Curvature.Initial.Propagation
