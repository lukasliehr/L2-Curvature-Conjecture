import Curvature.Parabolic.Continuation.Windows.Agreement

/-!
# From a local restart to an absolute-time window

For `st:fd023-1:restart-windows` translate one geometric restart
and compare it with the original solution on every common initial
segment, with both endpoints included.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.Windows
open Graph (rhs)
open Sobolev (Domain Hs)
variable {d : ℕ} {p : Parameters d} {c T : ℝ} {ht : 0 < T} {U : Set (Domain d)}

def build (hc : c ∈ p.interval) (hs : U ⊆ p.Λ) (F : Pointwise.Family ht U)
    (hi : ∀ l ∈ U, ∀ x, shiftedHeight c F l (0,x) =
      c + Hs.realRepresentative (trace p c 6 l) x)
    (he : ∀ l ∈ U, ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt
      (fun r => shiftedHeight c F l (r,x))
      (rhs (p.g l) (p.k l) (shiftedHeight c F l) (t,x)) (Icc 0 T) t) :
    Window p U c ht where
  subset := hs
  start := hc
  family := slide c F
  equation l hl _ hs' := shifted_equation _ _ _ _ hl (he l hl) hs'
  agrees l hl := by
    refine supplied (ht := ht) (hs hl) hc (slide c F) hl
      (fun _ hs' => shifted_equation _ _ _ _ hl (he l hl) hs') ?_
    intro x
    have h₀ : c ∈ Icc c (c+T) := left_mem_Icc.mpr (le_add_of_nonneg_right ht.le)
    rw [shifted_value c F hl h₀,sub_self,hi l hl x,trace_value p hc (hs hl)]
    rfl

end Curvature.Parabolic.Continuation.Windows
