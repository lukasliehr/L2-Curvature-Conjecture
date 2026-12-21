import Curvature.Graph.AEAtlas.Geometry.Charts
import Curvature.Graph.AEAtlas.Geometry.End
import Curvature.Analysis.Partition

/-!
# A fixed one-ended auxiliary atlas

The geometric construction of `st:fd030-3:ae-atlas`. Use the
finite smooth partition on the cap itself, with normalized unit
balls as the cover. Its selected members therefore both cover
the cap and provide cutoffs supported in the required subballs.
Multiply these by the complement of the prescribed end cutoff.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Graph.AEAtlas

open Harmonic (X)
open WaveAtlas (Layout)
open Weighted.Elliptic (CoreAtlas)
local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r H : ℝ} {N : ℕ}


variable [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [NoncompactSpace Y]

theorem geometry (E : Layout Y r H N) : Nonempty (Geometry E) := by
  let K := Green.endCap E.Φ (4*H)
  have hc : IsCompact K := E.compact_cap _
  have hcov : K ⊆ ⋃ a : Auxiliary E, a.small := fun x _ =>
    mem_iUnion.mpr (Auxiliary.covered E x)
  obtain ⟨n,k,ρ,_,hr,hs,_,W,_,hW,hw⟩ :=
    finite_smooth_partition S hc Auxiliary.small Auxiliary.small_open hcov
  let ζ : Fin 1 ⊕ Fin n → Y → ℝ :=
    Sum.elim (fun _ => Exterior.ζ E)
      (fun j x => (1-Exterior.ζ E x) * ρ j x)
  have hsum (p : Y) : ∑ q, ζ q p = 1 := by
    rw [Fintype.sum_sum_type,Fintype.sum_unique]
    change Exterior.ζ E p + ∑ j, (1-Exterior.ζ E p) * ρ j p = 1
    rw [← Finset.mul_sum]
    by_cases hp : p ∈ K
    · rw [hw p (hW hp),mul_one,add_sub_cancel]
    have ht : p ∈ Green.endTail E.Φ (4*H) := not_not.mp hp
    have hz : p ∈ Green.endTail E.Φ (2*H) :=
      ⟨ht.1,lt_trans (by linarith [E.R_ge] : 2*H < 4*H) ht.2⟩
    rw [Exterior.plateau E p hz,sub_self,zero_mul,add_zero]
  have hcover : Green.endCore (fun _ : Fin 1 => E.Φ) (4*H) ⊆
      ⋃ i, (k i).e.source ∩ (k i).e ⁻¹' ball (0:X) 1 := by
    intro x hx
    have hk : x ∈ K := fun h => hx (mem_iUnion.mpr ⟨0,h⟩)
    have hex : ∃ j, ρ j x ≠ 0 := by
      by_contra! h
      have hh := hw x (hW hk)
      simp [h] at hh
    obtain ⟨i,hi⟩ := hex
    exact mem_iUnion.mpr ⟨i,(hs i).2 (subset_tsupport _ hi)⟩
  have hcomp : IsCompact (⋃ _ : Fin 1, E.Φ.source)ᶜ := by
    rw [iUnion_const,E.end_source,compl_compl]
    exact E.compact
  let A : CoreAtlas Y := {
    ne := 1
    nc := n
    count := le_rfl
    R₀ := H
    radius := E.R_ge
    ends := fun _ => E.Φ
    end_atlas := fun _ => E.end_atlas
    end_target := fun _ => E.end_target
    separated := fun _ _ h => (h (Subsingleton.elim _ _)).elim
    complement := hcomp
    cores := fun i => (k i).e
    core_atlas := fun i => (k i).patch.atlas
    core_target := fun i => (k i).patch.target
    extension := fun i => (k i).extension
    cover := hcover
    ζ := ζ
    smooth := by
      rintro (_|j)
      · exact Exterior.smooth E
      · exact (contMDiff_const.sub (Exterior.smooth E)).mul (ρ j).contMDiff
    range := by
      rintro (_|j) x
      · exact Exterior.range E x
      · have hh := Exterior.range E x
        exact ⟨mul_nonneg (sub_nonneg.mpr hh.2) (hr j x).1,
          (mul_le_of_le_one_left (hr j x).1 (sub_le_self _ hh.1)).trans (hr j x).2⟩
    partition := hsum
    end_support := fun _ => Exterior.support E
    plateau := fun _ => Exterior.plateau E
    core_support := by
      intro i
      have hh : tsupport (ζ (.inr i)) ⊆ tsupport (ρ i) := tsupport_mul_subset_right
      exact hh.trans ((hs i).2.trans (fun _ hx =>
        ⟨hx.1,ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) hx.2⟩))
    w := Exterior.w E
    w_smooth := Exterior.weight_smooth E
    w_one := Exterior.weight_one E
    w_end := fun _ => Exterior.weight_end E
  }
  exact ⟨A,rfl,rfl,fun _ => rfl,fun i => (k i).patch⟩

end Curvature.Graph.AEAtlas
