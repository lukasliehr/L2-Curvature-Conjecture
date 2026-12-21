import Curvature.Parabolic.Continuation.Weight
import Curvature.Parabolic.Pointwise.Basic
import Curvature.Analysis.MixedProduct.Within

/-!
# Uniform estimates for mixed derivatives on a strip

For Lemma 21.15 (`st:zero-strip:jets`), use within-set derivatives
on the entire strip, including its two time faces. The derivatives
of an evaluated jet are obtained by prepending directions.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Continuation.Decay
open Pointwise (Point strip)
open Weight (power)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {P : Set E} {r : Point E → ℝ} {n : ℕ}

def Bounded (a b : ℝ) (P : Set E) (r : Point E → ℝ) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ P → ∀ (n : ℕ) (v : Fin n → Point E),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ strip a b K,
      ‖iteratedFDerivWithin ℝ n r (strip a b P) x v‖ ≤ C

def Rapid (a b : ℝ) (P : Set E) (r : Point E → ℝ) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ P → ∀ N : ℝ, 0 ≤ N →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ strip a b K, power N x.2.2 * ‖r x‖ ≤ C

theorem unique (hab : a < b) (ho : IsOpen P) : UniqueDiffOn ℝ (strip a b P) :=
  ho.uniqueDiffOn.prod ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ)

def jet (a b : ℝ) (P : Set E) (r : Point E → ℝ) {n : ℕ}
    (v : Fin n → Point E) (x : Point E) : ℝ :=
  iteratedFDerivWithin ℝ n r (strip a b P) x v

theorem jet_derivative (hu : UniqueDiffOn ℝ (strip a b P))
    (hs : ContDiffOn ℝ ∞ r (strip a b P)) (v : Fin n → Point E)
    {x : Point E} (hx : x ∈ strip a b P) {L : Point E →L[ℝ] ℝ}
    (hL : HasFDerivWithinAt (jet a b P r v) L (strip a b P) x) (w : Point E) :
    L w = jet a b P r (Fin.cons w v) x := by
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Point E) ℝ v
  have hd := (hs.differentiableOn_iteratedFDerivWithin (m := n)
    (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n))
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)) hu x hx)
    |>.hasFDerivWithinAt
  have he := (A.hasFDerivAt.comp_hasFDerivWithinAt x hd).fderivWithin (hu x hx)
  change fderivWithin ℝ (jet a b P r v) (strip a b P) x = _ at he
  rw [← hL.fderivWithin (hu x hx), he]
  unfold jet
  rw [iteratedFDerivWithin_succ_apply_left,Fin.cons_zero,Fin.tail_cons]
  rfl

theorem jet_segment (hu : UniqueDiffOn ℝ (strip a b P))
    (hs : ContDiffOn ℝ ∞ r (strip a b P)) (v : Fin n → Point E)
    {x w : Point E} {δ : ℝ}
    (hm : MapsTo (fun t : ℝ => x + t • δ • w) (Icc 0 1) (strip a b P))
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (fun s : ℝ => jet a b P r v (x + s • δ • w))
      (δ * jet a b P r (Fin.cons w v) (x + t • δ • w)) (Icc 0 1) t := by
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Point E) ℝ v
  have hd := (hs.differentiableOn_iteratedFDerivWithin (m := n)
    (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n))
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)) hu _ (hm ht))
    |>.hasFDerivWithinAt
  have hj := A.hasFDerivAt.comp_hasFDerivWithinAt _ hd
  have hp : HasDerivAt (fun s : ℝ => x + s • δ • w) (δ • w) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (δ • w)).const_add x
  have hh := hj.comp_hasDerivWithinAt t hp.hasDerivWithinAt hm
  rw [map_smul,smul_eq_mul,jet_derivative hu hs v (hm ht) hj] at hh
  exact hh

end Curvature.Parabolic.Continuation.Decay
