import Curvature.WaveAtlas.Input.Charts

/-!
# Fixed chart data for the forward development theorem

Definition `st:xt-208:seed-atlas`. Use the same layout and chart
extensions as the collar input. The comparison parameter is part of
the seed, while a metric and the estimates on its entries are separate.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Restart
open WaveAtlas (Layout Center Seed ChartExtension)
open Harmonic (X metricMatrix)

local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R Λ : ℝ} {N : ℕ} {L : Layout Y r R N}

/-- A seed includes a specified extension of every core chart. -/
abbrev SeedAtlas (L : Layout Y r R N) (Λ : ℝ) := Seed L Λ

namespace SeedAtlas

theorem fixed (A : SeedAtlas L Λ) :
    r ∈ Ioc (0:ℝ) 1 ∧ 1 ≤ R ∧ 1 ≤ Λ ∧ IsCompact L.K ∧
    L.Φ.source = L.Kᶜ ∧ L.Φ.target = (Weighted.exterior R : Set X) ∧
    L.Φ ∈ maximalAtlas S ∞ Y ∧
    (∀ i, IsOpen (L.φ i).source ∧ IsCompact (closure (L.φ i).source) ∧
      (L.φ i).target = ball (0:X) (2*r) ∧ L.φ i ∈ maximalAtlas S ∞ Y ∧
      (A.extension i).chart ∈ maximalAtlas S ∞ Y ∧
      closure (L.φ i).source ⊆ (A.extension i).chart.source ∧
      EqOn (A.extension i).chart (L.φ i) (L.φ i).source) ∧
    L.K ∪ (L.Φ.source ∩ L.Φ ⁻¹' {x : X | R < ‖x‖ ∧ ‖x‖ ≤ R+3*r}) ⊆
      ⋃ i, (L.φ i).source ∩ L.φ i ⁻¹' ball (0:X) r :=
  ⟨L.r_mem,L.R_ge,A.lower,L.compact,L.end_source,L.end_target,L.end_atlas,
    fun i => ⟨(L.φ i).open_source,(A.extension i).compact,L.core_target i,L.core_atlas i,
      (A.extension i).atlas,(A.extension i).contains,(A.extension i).agrees⟩,L.cover⟩

theorem translated [IsManifold S ∞ Y] (L : Layout Y r R N) (p : Center r R) :
    (L.translated p).source = L.Φ.source ∩ L.Φ ⁻¹' ball p.val (2*r) ∧
    (L.translated p).target = ball 0 (2*r) ∧ L.translated p ∈ maximalAtlas S ∞ Y ∧
    (∀ x, L.translated p x = L.Φ x - p.val) ∧
    (∀ x, (L.translated p).symm x = L.Φ.symm (x+p.val)) :=
  ⟨rfl,rfl,L.translated_atlas p,fun _ => rfl,fun _ => rfl⟩

theorem nonempty_iff :
    Nonempty (SeedAtlas L Λ) ↔ 1 ≤ Λ ∧ ∀ i, Nonempty (ChartExtension (L.φ i)) :=
  ⟨fun ⟨A⟩ => ⟨A.lower,fun i => ⟨A.extension i⟩⟩,
    fun h => ⟨⟨h.1,fun i => Classical.choice (h.2 i)⟩⟩⟩

end SeedAtlas
end Curvature.Restart
