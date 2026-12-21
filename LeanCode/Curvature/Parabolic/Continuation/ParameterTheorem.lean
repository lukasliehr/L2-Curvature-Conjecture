import Curvature.Parabolic.Continuation.Windows
import Curvature.Parabolic.Continuation.Parameters.Join

/-!
# Parameter persistence on the full strip

Proposition 21.19 (`sc:paracont:parameters`). One function
represents the prescribed family and all its local extensions.
The positive extra duration may depend on the compact parameter
set. The graph data remain the specified ones on the extension.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation
open Sobolev (Domain)
open Parameters.Join (region Suprema)

variable {d : ℕ} (p : Parameters d)

theorem parameter_value (l : p.Λ) {s : ℝ} (hs : s ∈ p.interval) (x : Graph.Plane) :
    Parameters.Join.value p (l.val,s,x) = p.r l (s,x) :=
  Parameters.Join.supplied (Windows.restart p) l hs x

theorem parameter_persistence :
    ContDiffOn ℝ ∞ (Parameters.Join.value p) (Pointwise.strip p.a p.b p.Λ) ∧
    Suprema p p.b p.Λ ∧
    ∀ K, IsCompact K → K ⊆ p.Λ →
      ∃ δ > 0, IsOpen (region p δ) ∧ K ⊆ region p δ ∧ region p δ ⊆ p.Λ ∧
        Weighted.Incoming p.a (p.b+δ) p.R (region p δ) (Parameters.Join.value p) ∧
        Suprema p (p.b+δ) (region p δ) ∧
        ∀ z ∈ region p δ, ∃ u : ClosedSolution (p.g z) (p.k z) p.a (p.b+δ),
          δ ≤ u.δ ∧ (fun w => Parameters.Join.value p (z,w)) = u.r := by
  have ha := Windows.restart p
  have h := Parameters.Join.full ha
  exact ⟨h.smooth,Parameters.Join.suprema h,fun _ hk hK => Parameters.Join.extend ha hk hK⟩

end Curvature.Parabolic.Continuation
