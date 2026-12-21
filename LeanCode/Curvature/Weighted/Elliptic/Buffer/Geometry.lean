import Curvature.Einstein.CompactSeparation
import Curvature.Weighted.Basic

/-!
# The closed buffer of a nonempty compact coordinate set

For `st:fd016-1:recover-buffer`, the radius is the infimum of pairwise
distances capped at one. With empty exterior it is exactly one.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Weighted.Elliptic.Buffer

variable {U : Region} {K : Set X}

open scoped Classical in
def radius (U : Region) (K : Set X) :=
  if (U : Set X)ᶜ.Nonempty then min 1 (Einstein.separation K (U : Set X)ᶜ) else 1

def plus (U : Region) (K : Set X) := cthickening (radius U K/2) K

theorem radius_eq (h : (U : Set X)ᶜ.Nonempty) :
    radius U K = min 1 (Einstein.separation K (U : Set X)ᶜ) := if_pos h

@[simp] theorem radius_top (K : Set X) : radius ⊤ K = 1 := by simp [radius]

theorem radius_pos (hc : IsCompact K) (hn : K.Nonempty) (hs : K ⊆ U) : 0 < radius U K := by
  by_cases hh : (U : Set X)ᶜ.Nonempty
  · rw [radius_eq hh]
    exact lt_min one_pos (Einstein.compact_separation_pos hc U.isOpen hs hn hh)
  · rw [radius,if_neg hh]
    exact one_pos

theorem radius_le (U : Region) (K : Set X) : radius U K ≤ 1 := by
  rw [radius]
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem plus_eq (hc : IsCompact K) (hn : K.Nonempty) (hs : K ⊆ U) :
    plus U K = {x | infDist x K ≤ radius U K / 2} := by
  ext x
  rw [plus,mem_cthickening_iff,mem_setOf_eq,
    ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hn) (half_pos (radius_pos hc hn hs)).le]
  rfl

theorem subset (U : Region) (K : Set X) : K ⊆ plus U K := self_subset_cthickening _

theorem compact (U : Region) (hc : IsCompact K) : IsCompact (plus U K) := hc.cthickening

theorem inside (hc : IsCompact K) (hn : K.Nonempty) (hs : K ⊆ U) : plus U K ⊆ U := by
  have hp := radius_pos hc hn hs
  rw [plus_eq hc hn hs]
  intro x hx
  by_contra hm
  have he : radius U K ≤ infDist x K := by
    rw [radius_eq (show (U : Set X)ᶜ.Nonempty from ⟨x,hm⟩)]
    exact (min_le_right _ _).trans ((le_infDist hn).mpr (fun y hy =>
      (Einstein.separation_le_dist hy (show x ∈ (U : Set X)ᶜ from hm)).trans_eq (dist_comm _ _)))
  exact (half_lt_self hp).not_ge (he.trans hx)

theorem spec (hc : IsCompact K) (hn : K.Nonempty) (hs : K ⊆ U) :
    0 < radius U K ∧ radius U K ≤ 1 ∧ K ⊆ plus U K ∧ IsCompact (plus U K) ∧ plus U K ⊆ U :=
  ⟨radius_pos hc hn hs,radius_le _ _,subset _ _,compact _ hc,inside hc hn hs⟩

end Curvature.Weighted.Elliptic.Buffer
