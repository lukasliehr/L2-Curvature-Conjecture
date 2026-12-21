import Curvature.Initial.Local.Maximal.Trace
import Curvature.Initial.Local.Maximal.Alternatives
import Curvature.Initial.Local.Maximal.Phase
import Curvature.Initial.Local.Maximal.Restart

/-!
# Maximal graph solution

Corollary 44.5 (`st:initial-local:maximal`). The strict uniform
initial slope bound is given by any upper bound below the threshold.
The speed is tested on the right hand side of the equation at the
initial slice. Neither condition presupposes a solution.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Initial.Local.Maximal
open Parabolic
open Parabolic.Graph (Field Label Plane rhs strip)
open Parabolic.Continuation (domain ε₀)
open Parabolic.Graph.Reduction (initialSlope orderSix)
open Sobolev (Hs)
local notation "rep" => Hs.realRepresentative

variable {a b R : ℝ} {g k : Field} {r₀ : Plane → ℝ}

theorem maximal (D : Prepared R g k) (a : ℝ) (v : Trace) (hv : Common v) {P c : ℝ}
    (hP : P < ε₀) (hc : 0 < c)
    (hs : ∀ y, ‖initialSlope (orderSix (v 6)) y‖ ≤ P)
    (he : ∀ y, c ≤ rhs g k (fun w => a + rep (v 6) w.2) (a,y)) :
    (endpoints g k a (rep (v 6))).Nonempty ∧
      ∃ S : WithTop ℝ, Nonempty (Maximal g k a (rep (v 6)) S) := by
  have hn := start (restart D) a v hv hP hc hs he
  exact ⟨hn,union D hn⟩

theorem of_supremum (D : Prepared R g k) (a : ℝ) (v : Trace) (hv : Common v) {c : ℝ}
    (hs : (⨆ y, ‖Sobolev.classicalGradient (rep (v 6)) y‖) < ε₀) (hc : 0 < c)
    (he : ∀ y, c ≤ rhs g k (fun w => a + rep (v 6) w.2) (a,y)) :
    (endpoints g k a (rep (v 6))).Nonempty ∧
      ∃ S : WithTop ℝ, Nonempty (Maximal g k a (rep (v 6)) S) := by
  refine maximal D a v hv ?_ hc (initial_le v) he
  simpa only [initialBound,initial_gradient] using hs

theorem alternative (u : Maximal g k a r₀ ↑b) (D : Prepared R g k) {K c P : ℝ}
    (hc : 0 < c) (hP : P < ε₀)
    (hk : ∀ t ∈ Ico a b, ‖u.solution.path.order 6 t‖ ≤ K)
    (hs : ∀ t ∈ Ico a b, ∀ y, ‖Graph.slope u.solution.f (t,y)‖ ≤ P)
    (hv : ∀ t ∈ Ico a b, ∀ y, c ≤ u.solution.dt (t,y)) : False :=
  u.contradiction D (restart D) hc hP hk hs hv

theorem alternatives (u : Maximal g k a r₀ ↑b) (D : Prepared R g k) :
    u.sixth = ⊤ ∨ sInf u.speeds = 0 ∨ sSup u.slopes = ε₀ :=
  u.alternatives_of_restart D (restart D)

end Curvature.Initial.Local.Maximal
