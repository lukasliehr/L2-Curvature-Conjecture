import Curvature.Parabolic.Continuation.Windows.Equation
import Curvature.Parabolic.Continuation.Windows.Trace

/-!
# One smooth window of the parameterized graph family

For `st:fd023-1:restart-windows` store the path in each order
on the entire closed restart interval. Within the prescribed
interval, agreement of values forces agreement of every spatial
Sobolev class. This supplies smooth traces for the next window.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.Windows
open Graph (Plane rhs)
open Sobolev (Domain Hs)
variable {d : ℕ} {p : Parameters d} {c T : ℝ} {ht : 0 < T} {U V : Set (Domain d)}

structure Window (p : Parameters d) (U : Set (Domain d)) (c : ℝ) (ht : 0 < T) where
  subset : U ⊆ p.Λ
  start : c ∈ p.interval
  family : Pointwise.Family (lt_add_of_pos_right c ht) U
  equation : ∀ l (hl : l ∈ U), ∀ s ∈ Icc c (c+T), ∀ x : Plane,
    HasDerivWithinAt (fun t => (path family hl).height (t,x))
      (rhs (p.g l) (p.k l) (path family hl).height (s,x)) (Icc c (c+T)) s
  agrees : ∀ l (hl : l ∈ U), ∀ s ∈ Icc c (c+T), s ∈ p.interval → ∀ x,
    family.value (l,s,x) = p.r ⟨l,subset hl⟩ (s,x)

namespace Window
variable (W : Window p U c ht)

def narrow (ho : IsOpen V) (hs : V ⊆ U) : Window p V c ht where
  subset := hs.trans W.subset
  start := W.start
  family := restrict W.family ho hs
  equation l hl := W.equation l (hs hl)
  agrees l hl := W.agrees l (hs hl)

theorem at_order {s : ℝ} (hs : s ∈ Icc c (c+T)) (hp : s ∈ p.interval)
    {l : Domain d} (hl : l ∈ U) (j : ℕ) :
    W.family.sectionAt 0 j l s = trace p s j l := by
  rw [trace_eq p s j (W.subset hl)]
  apply Hs.realPhysical_injective (Nat.cast_nonneg j)
  apply Lp.ext
  rw [show W.family.sectionAt 0 j l s = W.family.V 0 j l ⟨s,hs⟩ from
    W.family.sectionAt_coe _ _ l ⟨s,hs⟩]
  exact (W.family.time_ae hl hs 0 j).symm.trans
    ((EventuallyEq.of_eq (funext (W.agrees _ hl _ hs hp))).trans
      (p.order_ae j ⟨l,W.subset hl⟩ hp))

include W in
theorem smooth_trace {s : ℝ} (hs : s ∈ Icc c (c+T)) (hp : s ∈ p.interval) :
    Smooth p s U :=
  fun j => (at_time W.family hs j).congr fun _ hl => (W.at_order hs hp hl j).symm

end Window
end Curvature.Parabolic.Continuation.Windows
