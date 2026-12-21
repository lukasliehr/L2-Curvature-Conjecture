import Curvature.Connection.Buffer.Bounded
import Curvature.Connection.Buffer.Sobolev

/-!
# Inclusion and coordinate differentiation on bounded and weak jets

For Lemma 39.7 a spatial partial simply selects a shifted subarray
of either jet. This also covers inclusion into any lower order by
taking the multi-index zero.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology BoundedContinuousFunction
noncomputable section

namespace Curvature.Connection.Buffer

open Weighted (X Index JetIndex degree)
open Mixed (derivs)
open Sobolev (axis HasWeakPartial HasWeakDeriv coordinateDirections)

variable {r s : ℕ} {β : Index}

def shift (h : degree β + s ≤ r) : JetIndex s ↪ JetIndex r where
  toFun α := ⟨β + α.val, Weighted.mem_indices.mpr (by
    have := Weighted.mem_indices.mp α.property
    rw [show degree (β + α.val) = degree β + degree α.val from
      by simp [degree,Finset.sum_add_distrib]]
    omega)⟩
  inj' _ _ he := Subtype.ext (add_left_cancel (congrArg Subtype.val he))

namespace Cb
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem selected (h : degree β + s ≤ r) (u : Cb r E) (α : JetIndex s) :
    ⇑(read (shift h α) u) = derivs axis α.val (derivs axis β (field u)) := by
  rw [represents,repeated (regular u) (by have := Weighted.mem_indices.mp α.property; omega)]
  rfl

def derivative (h : degree β + s ≤ r) : Cb r E →L[ℝ] Cb s E :=
  (join (r := s) (fun α => read (E := E) (shift h α))).codRestrict _ fun u =>
    mem (Buffer.regular (regular u) (k := s) (α := β) (by omega)) (selected h u)

theorem derivative_field (h : degree β + s ≤ r) (u : Cb r E) :
    field (derivative h u) = derivs axis β (field u) :=
  (selected h u (zero s)).trans (Mixed.derivs_zero axis _)

end Cb

namespace H
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem append (β α : Index) :
    (coordinateDirections (β+α)).Perm (coordinateDirections β ++ coordinateDirections α) := by
  induction α using Mixed.index_induction with
  | base => simp
  | step α i ih =>
    rw [← add_assoc]
    exact (Weighted.coordinateDirections_step (β+α) i).trans
      ((ih.append_right _).trans (by rw [List.append_assoc]; exact
        (Weighted.coordinateDirections_step α i).symm.append_left _))

theorem selected (h : degree β + s ≤ r) (u : H r E) (α : JetIndex s) :
    HasWeakPartial ⊤ α.val (read (shift h (zero s)) u) (read (shift h α) u) := by
  have ha := weak_partial u (shift h (zero s))
  rw [show (shift h (zero s)).val = β from add_zero β] at ha
  exact HasWeakDeriv.of_append ha (HasWeakDeriv.perm (weak_partial u (shift h α))
    (append β α.val))

def derivative (h : degree β + s ≤ r) : H r E →L[ℝ] H s E :=
  (join (r := s) (fun α => read (E := E) (shift h α))).codRestrict _ fun u =>
    (mem_iff _).mpr (selected h u)

theorem derivative_weak (h : degree β + s ≤ r) (u : H r E) :
    HasWeakPartial ⊤ β (value r u) (value s (derivative h u)) := by
  have ha := weak_partial u (shift h (zero s))
  rw [show (shift h (zero s)).val = β from add_zero β] at ha
  exact ha

end H
end Curvature.Connection.Buffer
