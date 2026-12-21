import Curvature.WaveAtlas.Notation.Spaces
import Curvature.WaveAtlas.Atlas.Bounds

/-!
# Full-domain Sobolev membership for the atlas tests

For smooth labelled initial data, finiteness of the displayed norms
is enough for Sobolev membership in each entire open domain. The
argument uses all compact subsets of the domain, without shrinking
the ball or discarding a bounded portion of the exterior.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.WaveAtlas.Layout

open Harmonic (X)
open Weighted (MemWeighted MemSobolev exterior)
local notation "S" => 𝓘(ℝ,X)
variable {D : MaximalData} {r R M : ℝ} {N : ℕ} (L : Layout D.M r R N)

theorem metric_entries (D : MaximalData) : Curvature.Atlas.SmoothEntries Initial.basis D.g :=
  fun _ hχ => (Curvature.Atlas.smooth_entries_iff Initial.basis).mpr (D.metric.chart_metric hχ).smooth

theorem core_mem (i : Fin N) (h : L.coreSize D.g D.k i ≤ ENNReal.ofReal M) :
    MemSobolev (Weighted.ball (2*r)) 3 (deviation (L.φ i) D.g) ∧
    MemSobolev (Weighted.ball (2*r)) 2 (array (L.φ i) D.k) := by
  have he : (L.φ i).target = (Weighted.ball (2*r) : Set X) :=
    (L.core_target i).trans (ball_eq _).symm
  have hg := deviation_smooth (L.core_atlas i) (metric_entries D)
  have hk := array_smooth (L.core_atlas i) D.regular
  rw [he] at hg hk
  obtain ⟨hg',hk'⟩ := ENNReal.add_lt_top.mp (h.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨⟨Weighted.classical_localSobolev (hg.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)),hg'⟩,
    ⟨Weighted.classical_localSobolev (hk.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)),hk'⟩⟩

theorem mixed_mem (h : L.MixedBound D.g D.k M) :
    MemWeighted (exterior R) 2 (-1/2) (deviation L.Φ D.g) ∧
    MemWeighted (exterior R) 1 (-3/2) (array L.Φ D.k) ∧
    MemSobolev (exterior R) 2 (derivative L.Φ D.g) ∧
    MemSobolev (exterior R) 2 (array L.Φ D.k) := by
  have hg := deviation_smooth L.end_atlas (metric_entries D)
  have hd := derivative_smooth L.end_atlas (metric_entries D)
  have hk := array_smooth L.end_atlas D.regular
  rw [L.end_target] at hg hd hk
  have hn := h.exterior.trans_lt ENNReal.ofReal_lt_top
  simp only [mixedSize,ENNReal.add_lt_top] at hn
  exact ⟨⟨Weighted.classical_localSobolev (hg.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)),hn.1.1.1⟩,
    ⟨Weighted.classical_localSobolev (hk.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)),hn.1.1.2⟩,
    ⟨Weighted.classical_localSobolev (hd.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)),hn.1.2⟩,
    ⟨Weighted.classical_localSobolev (hk.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)),hn.2⟩⟩

theorem weighted_mem (h : L.WeightedBound D.g D.k M) :
    MemWeighted (exterior R) 3 (-1/2) (deviation L.Φ D.g) ∧
    MemWeighted (exterior R) 2 (-3/2) (array L.Φ D.k) := by
  have hg := deviation_smooth L.end_atlas (metric_entries D)
  have hk := array_smooth L.end_atlas D.regular
  rw [L.end_target] at hg hk
  obtain ⟨hg',hk'⟩ := ENNReal.add_lt_top.mp (h.exterior.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨⟨Weighted.classical_localSobolev (hg.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)),hg'⟩,
    ⟨Weighted.classical_localSobolev (hk.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)),hk'⟩⟩

end Curvature.WaveAtlas.Layout
