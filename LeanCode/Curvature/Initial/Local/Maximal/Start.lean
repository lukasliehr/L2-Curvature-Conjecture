import Curvature.Initial.Local.Maximal.Cover
import Curvature.Initial.Local.Maximal.Margin

/-!
# Starting at a strictly admissible trace

Corollary 44.5(a). The same statement of the common restart result
will be applied at interior times in part (b), where the trace is
read directly from the path.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.Local.Maximal
open Parabolic
open Parabolic.Graph (Field Label Plane rhs strip)
open Parabolic.Continuation (domain ε₀)
open Sobolev (Hs)
open Parabolic.Graph.Reduction (orderSix initialSlope)
local notation "rep" => Hs.realRepresentative

variable {a b t R : ℝ} {S : WithTop ℝ} {g k : Field} {I : Set ℝ}

abbrev Trace := ∀ j : ℕ, H (j:ℝ)

def Common (v : Trace) : Prop :=
  ∀ j : ℕ, realLower (show ((0:ℕ):ℝ) ≤ j by simp) 2 ℝ (v j) = v 0

def Restart (g k : Field) : Prop :=
  ∀ K : ℝ, 0 ≤ K → ∃ T : ℝ, 0 < T ∧
    ∀ a : ℝ, ∀ v : Trace, Common v → ‖v 6‖ ≤ K →
      (∀ y, ‖initialSlope (orderSix (v 6)) y‖ ≤ ε₀) →
      ∃ p : Continuation.Path (Icc a (a+T)), Solves g k p ∧
        ∀ y, p.height (a,y) = a + rep (v 6) y

theorem start (hr : Restart g k) (a : ℝ) (v : Trace) (hv : Common v) {P c : ℝ}
    (hP : P < ε₀) (hc : 0 < c)
    (hs : ∀ y, ‖initialSlope (orderSix (v 6)) y‖ ≤ P)
    (he : ∀ y, c ≤ rhs g k (fun w => a + rep (v 6) w.2) (a,y)) :
    (endpoints g k a (rep (v 6))).Nonempty := by
  obtain ⟨T,hT,h⟩ := hr ‖v 6‖ (norm_nonneg _)
  obtain ⟨p,hp,h₀⟩ := h a v hv le_rfl (fun y => (hs y).trans hP.le)
  have ha := lt_add_of_pos_right a hT
  have ht : a ∈ Icc a (a+T) := left_mem_Icc.mpr ha.le
  have hv₆ : p.order 6 a = v 6 := by
    apply Hs.realPhysical_injective (Nat.cast_nonneg 6)
    apply Lp.ext
    have hh : (fun y => p.remainder (a,y)) = rep (v 6) :=
      funext fun y => add_left_cancel (h₀ y)
    exact (p.remainder_ae 6 ht).symm.trans ((EventuallyEq.of_eq hh).trans
      (Hs.realRepresentative_ae (by norm_num) _ _))
  have hm : margin g k p P c a := by
    intro y
    rw [← order_slope p ht,hv₆,Continuation.Windows.slice_rhs g k
      (h := fun w => a + rep (v 6) w.2) (t := a) h₀]
    exact ⟨hs y,he y⟩
  obtain ⟨B,hB,hle,hq⟩ := persist p ha hp (left_mem_Ico.mpr ha) hP hc
    (subset_closure ⟨ht,hm⟩)
  refine ⟨B,glue (WithTop.coe_lt_coe.mpr hB) (A := p.order)
    (fun y => add_left_cancel (h₀ y)) ?_⟩
  rw [Continuation.domain_coe]
  intro t ht
  have hsub : Ico a B ⊆ Icc a (a+T) := fun s hs => ⟨hs.1,hs.2.le.trans hle⟩
  exact ⟨_,p,mem_of_superset self_mem_nhdsWithin hsub,
    fun j => p.smooth j _ _ ha Subset.rfl,fun _ => .rfl,hp,fun y => (hq t ht y).1,
    fun y => (hq t ht y).2⟩

end Curvature.Initial.Local.Maximal
