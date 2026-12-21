import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Uniform neighbourhood of a compact set

Lemma 27.21 (`st:xb-029:compact-separation`). Uniform separation is
valid even for an empty compact set or an empty exterior. The infimum
assertion uses a pair of points to ensure the distance set is nonempty.
-/

open Set Metric
noncomputable section

namespace Curvature.Einstein

variable {Y : Type*} [MetricSpace Y] {K O F : Set Y} {x y : Y} {r : ℝ}

theorem compact_separation (hk : IsCompact K) (ho : IsOpen O) (hs : K ⊆ O) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y ∉ O, δ ≤ dist x y := by
  obtain ⟨δ,hδ,hi⟩ := hk.exists_thickening_subset_open ho hs
  refine ⟨δ,hδ,fun x hx y hy => le_of_not_gt fun h => ?_⟩
  exact hy (hi (mem_thickening_iff.mpr ⟨x,hx,(dist_comm y x).trans_lt h⟩))

def pairDistances (K F : Set Y) : Set ℝ :=
  {s | ∃ x ∈ K, ∃ y ∈ F, dist x y = s}

def separation (K F : Set Y) : ℝ := sInf (pairDistances K F)

theorem pairDistances_nonempty (hk : K.Nonempty) (hf : F.Nonempty) :
    (pairDistances K F).Nonempty := by
  obtain ⟨x,hx⟩ := hk
  obtain ⟨y,hy⟩ := hf
  exact ⟨_,x,hx,y,hy,rfl⟩

theorem pairDistances_bddBelow (K F : Set Y) : BddBelow (pairDistances K F) :=
  ⟨0,by rintro _ ⟨_,_,_,_,rfl⟩; exact dist_nonneg⟩

theorem separation_le_dist (hx : x ∈ K) (hy : y ∈ F) : separation K F ≤ dist x y :=
  csInf_le (pairDistances_bddBelow K F) ⟨x,hx,y,hy,rfl⟩

theorem le_separation_iff (hk : K.Nonempty) (hf : F.Nonempty) :
    r ≤ separation K F ↔ ∀ x ∈ K, ∀ y ∈ F, r ≤ dist x y := by
  refine ⟨fun h _ hx _ hy => h.trans (separation_le_dist hx hy),fun h => ?_⟩
  apply le_csInf (pairDistances_nonempty hk hf)
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact h x hx y hy

theorem separation_eq_infDist (hk : K.Nonempty) (hf : F.Nonempty) :
    separation K F = sInf ((fun x => infDist x F) '' K) := by
  refine le_antisymm (le_csInf (hk.image _) ?_) ((le_separation_iff hk hf).mpr ?_)
  · rintro _ ⟨x,hx,rfl⟩
    exact (le_infDist hf).mpr fun _ hy => separation_le_dist hx hy
  intro x hx y hy
  refine (csInf_le ?_ (mem_image_of_mem (fun z => infDist z F) hx)).trans
    (infDist_le_dist_of_mem hy)
  exact ⟨0,by rintro _ ⟨_,_,rfl⟩; exact infDist_nonneg⟩

theorem compact_separation_pos (hk : IsCompact K) (ho : IsOpen O) (hs : K ⊆ O)
    (hn : K.Nonempty) (hf : Oᶜ.Nonempty) : 0 < separation K Oᶜ := by
  obtain ⟨δ,hδ,hd⟩ := compact_separation hk ho hs
  exact hδ.trans_le ((le_separation_iff hn hf).mpr hd)

end Curvature.Einstein
