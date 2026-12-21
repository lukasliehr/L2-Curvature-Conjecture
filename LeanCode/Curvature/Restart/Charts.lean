import Curvature.Restart.SeedAtlas
import Curvature.WaveAtlas.EndCaps
import Curvature.WaveAtlas.Restricted.Comparison

/-!
# Caps and ellipticity in the original end

Lemma `st:fd205-2:charts`. The connected complements of the caps
determine a unique non-relatively-compact component after removal
of any compact subset. The metric comparison holds all the way to
the inner boundary of the original open exterior.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Restart
open WaveAtlas (Layout Center Seed ChartExtension)
open Harmonic (X metricMatrix)
open Green (closedTail endTail endCap)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R Λ : ℝ} {N : ℕ} {L : Layout Y r R N}

theorem one_end [T2Space Y] [NoncompactSpace Y] (L : Layout Y r R N)
    (Q : Set Y) (hQ : IsCompact Q) :
    ∃! C : Set Y, (∃ x ∈ Qᶜ, C = connectedComponentIn Qᶜ x) ∧ ¬ IsCompact (closure C) := by
  obtain ⟨H,hH,hsub⟩ := L.compact_inside hQ
  let K := endCap L.Φ H
  have hc : IsCompact K := L.compact_cap _
  have hs : Q ⊆ K := hsub.trans interior_subset
  have ht : IsConnected Kᶜ := by
    change IsConnected (endTail L.Φ H)ᶜᶜ
    rw [compl_compl]
    exact L.tail_connected (by linarith [L.r_mem.1])
  obtain ⟨x,hx⟩ := ht.nonempty
  have he : Kᶜ ⊆ connectedComponentIn Qᶜ x :=
    ht.isPreconnected.subset_connectedComponentIn hx (compl_subset_compl.mpr hs)
  refine ⟨_,⟨⟨x,compl_subset_compl.mpr hs hx,rfl⟩,?_⟩,?_⟩
  · intro hm
    apply (hc.union hm).ne_univ
    exact eq_univ_of_forall fun y => or_iff_not_imp_left.mpr fun hy => subset_closure (he hy)
  · rintro _ ⟨⟨y,_,rfl⟩,hm⟩
    have hu : ¬ connectedComponentIn Qᶜ y ⊆ K :=
      fun h => hm (hc.of_isClosed_subset isClosed_closure (closure_minimal h hc.isClosed))
    obtain ⟨z,hz,hz'⟩ := not_subset.mp hu
    exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq (he hz')).symm

theorem charts [T2Space Y] [NoncompactSpace Y] (L : Layout Y r R N) :
    (∀ H > R, IsCompact (endCap L.Φ H) ∧ IsClosed (closedTail L.Φ H) ∧
      IsConnected (endTail L.Φ H)) ∧
    (∀ Q : Set Y, IsCompact Q → ∃ H, R < H ∧ Q ⊆ interior (endCap L.Φ H)) ∧
    (∀ n, IsConnected (L.exhaustion n)ᶜ) ∧
    ∀ Q : Set Y, IsCompact Q →
      ∃! C : Set Y, (∃ x ∈ Qᶜ, C = connectedComponentIn Qᶜ x) ∧ ¬ IsCompact (closure C) := by
  refine ⟨fun H hH => ⟨L.compact_cap H,L.tail_closed hH,L.tail_connected hH⟩,?_,
    L.exhaustion_connected,one_end L⟩
  intro Q hQ
  obtain ⟨H,hH,h⟩ := L.compact_inside hQ
  exact ⟨H,by linarith [L.r_mem.1],h⟩

theorem end_comparison [IsManifold S ∞ Y] {g : BilinearField S Y}
    (hc : L.Controlled g Λ) :
    Harmonic.Comparison g L.Φ Λ ∧
      ∀ x ∈ (Weighted.exterior R : Set X),
        Weighted.TensorChange.Comparable (metricMatrix L.Φ g x) Λ⁻¹ Λ :=
  ⟨hc.chart_comparison none,fun _ hx => hc.end_comparison (L.end_target.symm.le hx)⟩

end Curvature.Restart
