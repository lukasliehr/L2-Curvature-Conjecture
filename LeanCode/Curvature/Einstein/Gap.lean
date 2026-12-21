import Curvature.Einstein.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Distance between coefficient regions

For `st:einstein-a:regions` (2), thicken the inner region by half its
distance from the closed exterior. The thickening is a closed subset
of the original outer compact region. Distances use the operator norm
on the symmetric subspace throughout.
-/

open Filter Matrix Module Set Metric
open scoped Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Region

variable {K L : Region} {x y : Sym 4}

/-- The zero matrix is not invertible and hence belongs to the exterior. -/
theorem exterior_nonempty (L : Region) : (interior L.carrier)ᶜ.Nonempty := by
  refine ⟨0,fun h => ?_⟩
  have hu : IsUnit (0 : Mat 4) := L.unit (interior_subset h)
  exact not_isUnit_zero hu

theorem gap_le_infDist (L : Region) (hx : x ∈ K.carrier) :
    K.gap L ≤ infDist x (interior L.carrier)ᶜ := by
  apply csInf_le _ (mem_image_of_mem _ hx)
  exact ⟨0,by rintro _ ⟨z,_,rfl⟩; exact infDist_nonneg⟩

theorem gap_le_dist (hx : x ∈ K.carrier) (hy : y ∉ interior L.carrier) :
    K.gap L ≤ dist x y :=
  (gap_le_infDist L hx).trans (infDist_le_dist_of_mem hy)

theorem gap_attained (K L : Region) :
    ∃ x ∈ K.carrier, K.gap L = infDist x (interior L.carrier)ᶜ := by
  obtain ⟨z,hz,hm⟩ := K.compact.exists_isMinOn K.nonempty
    (continuous_infDist_pt (interior L.carrier)ᶜ).continuousOn
  refine ⟨z,hz,le_antisymm (gap_le_infDist L hz) ?_⟩
  apply le_csInf (K.nonempty.image _)
  rintro _ ⟨w,hw,rfl⟩
  exact hm hw

theorem le_gap_iff {r : ℝ} :
    r ≤ K.gap L ↔ ∀ x ∈ K.carrier, ∀ y ∉ interior L.carrier, r ≤ dist x y := by
  refine ⟨fun h _ hx _ hy => h.trans (gap_le_dist hx hy),fun h => ?_⟩
  obtain ⟨z,hz,he⟩ := gap_attained K L
  rw [he]
  exact (le_infDist L.exterior_nonempty).mpr (fun y hy => h z hz y hy)

namespace Pair

variable (h : K.Pair L)

include h in
theorem gap_pos : 0 < K.gap L := by
  obtain ⟨z,hz,he⟩ := gap_attained K L
  rw [he]
  exact (isOpen_interior.isClosed_compl.notMem_iff_infDist_pos L.exterior_nonempty).mp
    (notMem_compl_iff.mpr (h hz))

include h in
theorem subset_thickening : K.carrier ⊆ K.thickening L := by
  intro z hz
  change infDist z K.carrier ≤ K.gap L / 2
  rw [infDist_zero_of_mem hz]
  exact half_pos h.gap_pos |>.le

theorem half_gap_le_dist (hx : x ∈ K.thickening L) (hy : y ∉ interior L.carrier) :
    K.gap L / 2 ≤ dist x y := by
  have he : K.gap L ≤ infDist y K.carrier :=
    (le_infDist K.nonempty).mpr fun z hz => (gap_le_dist hz hy).trans_eq (dist_comm _ _)
  have ht := infDist_le_infDist_add_dist (s := K.carrier) (x := y) (y := x)
  rw [dist_comm y x] at ht
  change infDist x K.carrier ≤ K.gap L / 2 at hx
  linarith

include h in
theorem thickening_subset : K.thickening L ⊆ interior L.carrier := by
  intro z hz
  by_contra hn
  have hh := half_gap_le_dist hz hn
  rw [dist_self] at hh
  exact (half_pos h.gap_pos).not_ge hh

include h in
theorem thickening_compact : IsCompact (K.thickening L) :=
  L.compact.of_isClosed_subset (isClosed_le (continuous_infDist_pt _) continuous_const)
    (h.thickening_subset.trans interior_subset)

/-- The intermediate coefficient region K♯. -/
def sharp : Region where
  carrier := K.thickening L
  nonempty := K.nonempty.mono h.subset_thickening
  compact := h.thickening_compact
  subset := (h.thickening_subset.trans interior_subset).trans L.subset

theorem subset_sharp : K.carrier ⊆ h.sharp.carrier := h.subset_thickening

theorem sharp_pair : h.sharp.Pair L := h.thickening_subset

theorem sharp_gap : K.gap L / 2 ≤ h.sharp.gap L :=
  le_gap_iff.mpr fun _ hx _ hy => half_gap_le_dist hx hy

end Pair
end Curvature.Einstein.Region
