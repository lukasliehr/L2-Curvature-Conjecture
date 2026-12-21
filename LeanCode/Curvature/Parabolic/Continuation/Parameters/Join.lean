import Curvature.Parabolic.Continuation.Parameters.Join.Bounds
import Curvature.Parabolic.Continuation.Parameters.Join.Solution
import Curvature.Parabolic.Continuation.Weighted

/-!
# Weighted bounds on the joined parameter family

For `sc:paracont:parameters` use the same common function on the
original and extended strips. The extended equations hold for
the prescribed data. No slope bound is imposed past the original
final time.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Continuation.Parameters.Join
open Sobolev (Domain MultiIndex)
open Pointwise (Point strip)
open Weighted (Incoming weightedSlice)
open Windows (Cover)
variable {d : ℕ} {p : Parameters d} {δ : ℝ} {K : Set (Domain d)}

theorem incoming (p : Parameters d) (hδ : 0 ≤ δ) :
    Incoming p.a (p.b+δ) p.R (region p δ) (value p) := by
  refine ⟨p.span.trans_le (le_add_of_nonneg_right hδ),region_open _ _,smooth _ _,
    bounded _ hδ,?_,?_⟩
  · intro z hz y
    exact (original hz (left_mem_Icc.mpr p.span.le) y).trans (p.initial_zero _ _)
  · intro z hz
    obtain ⟨u,_,hu⟩ := extension_exists p hδ hz
    exact ⟨p.g z,p.k z,p.lo,p.hi,p.data z (subset p δ hz),u,fun w _ => congrFun hu w⟩

theorem region_zero (ha : ∀ l : p.Λ, Nonempty (Cover p l)) : region p 0 = p.Λ := by
  apply Subset.antisymm (subset p 0)
  intro z hz
  obtain ⟨C⟩ := ha ⟨z,hz⟩
  exact ⟨_,C,C.centre,by simpa only [mul_zero] using C.positive.le⟩

theorem full (ha : ∀ l : p.Λ, Nonempty (Cover p l)) :
    Incoming p.a p.b p.R p.Λ (value p) := by
  have hh := incoming p (le_refl 0)
  rwa [add_zero,region_zero ha] at hh

theorem supplied (ha : ∀ l : p.Λ, Nonempty (Cover p l)) (l : p.Λ)
    {s : ℝ} (hs : s ∈ p.interval) (x : Graph.Plane) :
    value p (l.val,s,x) = p.r l (s,x) :=
  original (δ := 0) (by rw [region_zero ha]; exact l.property) hs x

/-- All mixed coordinates in the ambient parameter, time and space
directions. Arbitrary directions and real nonnegative weights are allowed. -/
def Suprema (p : Parameters d) (b : ℝ) (P : Set (Domain d)) : Prop :=
  ∀ K, IsCompact K → K ⊆ P → ∀ {k : ℕ} (e : Fin k → Point (Domain d)) (α : MultiIndex k),
    ∀ q : ℝ, 0 ≤ q → ∀ m : ℕ,
    let G := Mixed.derivsWithin e α (value p) (strip p.a b P)
    (⨆ z ∈ strip p.a b K, ENNReal.ofReal (Weight.power q z.2.2 * ‖G z‖)) +
      (⨆ z ∈ K, ⨆ t ∈ Icc p.a b, integerNorm m (weightedSlice q G z t)) < ⊤

theorem suprema {b : ℝ} {P : Set (Domain d)} (h : Incoming p.a b p.R P (value p)) :
    Suprema p b P :=
  fun _ hk hK _ e α _ hq m => h.suprema e α hk hK hq m

theorem extend (ha : ∀ l : p.Λ, Nonempty (Cover p l)) (hk : IsCompact K) (hK : K ⊆ p.Λ) :
    ∃ δ > 0, IsOpen (region p δ) ∧ K ⊆ region p δ ∧ region p δ ⊆ p.Λ ∧
      Incoming p.a (p.b+δ) p.R (region p δ) (value p) ∧
      Suprema p (p.b+δ) (region p δ) ∧
      ∀ z ∈ region p δ, ∃ u : ClosedSolution (p.g z) (p.k z) p.a (p.b+δ),
        δ ≤ u.δ ∧ (fun w => value p (z,w)) = u.r := by
  obtain ⟨δ,hδ,hs⟩ := positive_width ha hk hK
  exact ⟨δ,hδ,region_open _ _,hs,subset _ _,incoming p hδ.le,suprema (incoming p hδ.le),
    fun _ hz => extension_exists p hδ.le hz⟩

end Curvature.Parabolic.Continuation.Parameters.Join
