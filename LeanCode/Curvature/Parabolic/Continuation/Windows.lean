import Curvature.Parabolic.Continuation.Windows.Regularity
import Curvature.Parabolic.Continuation.Windows.Build
import Curvature.Parabolic.Graph.Restart

/-!
# Restart windows near a fixed parameter

Lemma 21.18 (`st:fd023-1:restart-windows`). Each member of
the cover is a full family on the actual closed time interval.
Its mixed bounds and smooth paths apply up to both faces. On
the entire overlaps the families agree in all their jets.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.Windows
open Sobolev (Domain Hs MultiIndex)
variable {d : ℕ} {p : Parameters d} {l : p.Λ}

theorem Setup.canRestart (A : Setup p l) : A.CanRestart := by
  intro c hc U ho hs hu hb
  let F := A.data hc ho hs hu hb
  exact ⟨build hc (hs.trans A.subset) (ht := A.pos) F.result
    (fun z hz => F.initial (l := z) hz)
    (fun z hz _ h => F.equation (l := z) hz h)⟩

theorem restart (p : Parameters d) (l : p.Λ) : Nonempty (Cover p l) := by
  obtain ⟨A⟩ := setup p l
  exact A.cover A.canRestart

end Curvature.Parabolic.Continuation.Windows
