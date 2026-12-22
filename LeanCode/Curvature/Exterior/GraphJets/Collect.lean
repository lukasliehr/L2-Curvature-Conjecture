import Curvature.Exterior.GraphJets.Collect.Top
import Curvature.Extension.Ball.Comparison
import Curvature.Extension.Classical.Notation

/-!
# Collecting Hölder bounds for the differentiated graph

For `st:fd094-1:graph-jets`, a top-order Cartesian multi-index
begins with one derivative of a word of length q. Its supremum and
Hölder seminorm are both in that word's first-order bound. Lower
orders require only the previous jet bound.
-/

open Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Exterior.GraphJets

open Interior (Space O)
open Optical.JetProducts (jet term)
open Extension.Classical (classicalPartial holderNorm holderSeminorm)
open Weighted (JetIndex degree)
open Sobolev (axis coordinateDirections)

variable {q : ℕ} {r b : ℝ} {v : Space → ℝ}

def holderCost (q : ℕ) : ℝ := Fintype.card (JetIndex (q+1))

theorem holderCost_pos (q : ℕ) : 0 < holderCost q :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Weighted.zeroIndex _⟩)

private theorem split_partial {β : Weighted.Index} (hβ : degree β = q+1) (v : Space → ℝ) :
    ∃ (i : Fin 3) (σ : Fin q → Fin 3),
      classicalPartial β v = classicalPartial (Pi.single i 1) (word σ v) := by
  have hl : (Mixed.word β).length = q+1 := by
    rw [← hβ]
    simpa [degree] using (Sobolev.coordinateDirections_perm (Mixed.word β)).length_eq
  have he : (Mixed.word β).map axis = coordinateDirections β := by
    simp only [Mixed.word,axis,List.map_flatMap,List.map_replicate,coordinateDirections]
  cases hh : Mixed.word β with
  | nil => simp [hh] at hl
  | cons i l =>
    rw [hh,List.length_cons,Nat.succ.injEq] at hl
    subst q
    refine ⟨i,l.get,?_⟩
    rw [classicalPartial,classicalPartial,← he,hh,List.map_cons,
      List.perm_singleton.mp (Sobolev.single_coordinate_perm i).symm,word,
      ← List.map_ofFn,List.ofFn_get]
    rfl

private theorem single (v : Space → ℝ) (r : ℝ) (a : JetIndex 1) (ha : degree a.val = 1) :
    (⨆ z ∈ O r, ‖classicalPartial a.val v z‖ₑ) +
      holderSeminorm (O r) (1/2) (classicalPartial a.val v) ≤ holderNorm (O r) 1 (1/2) v := by
  rw [holderNorm]
  refine add_le_add ?_ ?_
  · exact Finset.single_le_sum
      (f := fun b : JetIndex 1 => ⨆ z ∈ O r, ‖classicalPartial b.val v z‖ₑ)
      (fun _ _ => zero_le) (Finset.mem_univ a)
  · have hm : a ∈ Finset.univ.filter (fun b : JetIndex 1 => degree b.val = 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a,ha⟩
    exact Finset.single_le_sum (f := fun b : JetIndex 1 =>
      holderSeminorm (O r) (1/2) (classicalPartial b.val v)) (fun _ _ => zero_le) hm

private theorem highest (h : ∀ σ : Fin q → Fin 3,
    holderNorm (O r) 1 (1/2) (word σ v) ≤ ENNReal.ofReal b)
    {β : Weighted.Index} (hβ : degree β = q+1) :
    (⨆ z ∈ O r, ‖classicalPartial β v z‖ₑ) +
      holderSeminorm (O r) (1/2) (classicalPartial β v) ≤ ENNReal.ofReal b := by
  obtain ⟨i,σ,he⟩ := split_partial hβ v
  let a : JetIndex 1 := ⟨Pi.single i 1,Weighted.mem_indices.mpr (by simp [degree])⟩
  have ha : degree a.val = 1 := by simp [a,degree]
  rw [he]
  exact (single _ r a ha).trans (h σ)

theorem collect_holder (hv : ContDiffOn ℝ ∞ v (O r)) (hb : 0 ≤ b)
    (h : ∀ σ : Fin q → Fin 3, holderNorm (O r) 1 (1/2) (word σ v) ≤ ENNReal.ofReal b)
    (hl : ∀ z ∈ O r, jet q v z ≤ b) :
    holderNorm (O r) (q+1) (1/2) v ≤ ENNReal.ofReal (holderCost q * b) := by
  rw [holderNorm,Finset.sum_filter,← Finset.sum_add_distrib,holderCost,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,← nsmul_eq_mul,
    ← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun β _ => ?_
  by_cases he : degree β.val = q+1
  · rw [if_pos he]
    exact highest h he
  rw [if_neg he,add_zero]
  have hβ : degree β.val ≤ q := by
    have := Weighted.mem_indices.mp β.property
    omega
  refine iSup₂_le fun z hz => ?_
  have ha := Extension.Ball.coordinate_le_iteratedFDeriv β.val
    (hv.contDiffAt (isOpen_ball.mem_nhds hz))
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal_iff hb).mpr (ha.trans ((term hβ).trans (hl z hz)))

end Curvature.Exterior.GraphJets
