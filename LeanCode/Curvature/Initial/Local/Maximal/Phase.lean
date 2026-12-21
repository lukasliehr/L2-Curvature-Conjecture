import Curvature.Initial.Local.Maximal.Basic
import Curvature.Parabolic.Graph.Identities

/-!
# Inverse time on the open maximal graph

Corollary 44.5(c) (`st:initial-local:maximal`). The open domain
excludes the initial face and applies unchanged for an infinite
upper endpoint. Its inverse is the unshifted time coordinate.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.Local.Maximal
open Parabolic
open Parabolic.Graph (Field Label Plane rhs strip Φ)
open Parabolic.Continuation (domain)

variable {a R : ℝ} {S : WithTop ℝ} {g k : Field} {r₀ : Plane → ℝ}
    (u : Maximal g k a r₀ S)

theorem speed_eq {z : Label} (hz : z ∈ strip (interior (domain a S))) :
    Graph.speed u.solution.f z = u.solution.dt z :=
  ((u.solution.regular.time.derivative _ (interior_subset hz.1) z.2).hasDerivAt
    (mem_interior_iff_mem_nhds.mp hz.1)).deriv

theorem rising : Graph.Rising (interior (domain a S)) u.solution.f where
  open_set := isOpen_interior
  interval := convex_iff_ordConnected.mp (domain_interval a S).convex.interior
  smooth := (joint u.solution.path).mono (prod_mono interior_subset Subset.rfl)
  positive z hz := (u.speed _ (interior_subset hz.1) z.2).trans_eq (u.speed_eq hz).symm

theorem inverse (D : Prepared R g k) :
    let J := interior (domain a S)
    let f := u.solution.f
    IsOpen (Graph.image J f) ∧ BijOn (Φ f) (strip J) (Graph.image J f) ∧
    ContDiffOn ℝ ∞ (Graph.phase 0 J f) (Graph.image J f) ∧
    (∀ z ∈ strip J, Graph.phase 0 J f (Φ f z) = z.1) ∧
    Graph.phaseEquation g k J f := by
  intro J f
  have hi := (u.rising.time.injective u.rising.positive).bijOn_image
  refine ⟨u.rising.open_image,hi,u.rising.smooth_phase 0,fun z hz => ?_,(u.rising.equivalent D.toData).mp ?_⟩
  · simpa only [zero_add] using u.rising.time.phase_apply u.rising.positive 0 hz
  · intro z hz
    exact (u.speed_eq hz).trans (u.solution.equation ⟨interior_subset hz.1,hz.2⟩)

end Curvature.Initial.Local.Maximal
