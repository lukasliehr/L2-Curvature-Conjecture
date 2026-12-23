import Curvature.Showcase.Data.Metric
import Curvature.Showcase.Data.EndSquare

/-!
# Asymptotically flat ends of the showcase as end charts of the library

An end `φ` of the showcase is a chart of the maximal atlas that maps the complement of a compact
set onto `{|y| > 1}`, which is an `EndChart` of the library with the core `φ.sourceᶜ`. The entries
of the two Cartesian arrays are the components of the showcase, so the two weighted conditions
agree by the comparison of the weightedSq norms.
-/

open Set Filter MeasureTheory Manifold
open scoped ContDiff ENNReal Topology

noncomputable section

universe u

namespace Curvature.Showcase

open Weighted (exterior MemWeighted)

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S]

theorem array_entry (c : EndChart S) (k : Tensor2 S) (y : E3) (i j : Fin 3) :
    c.array k y (i,j) = comp c.chart k y i j := (comp_apply k c.chart y i j).symm

theorem metricArray_entry (c : EndChart S) (g : Tensor2 S) (y : E3) (i j : Fin 3) :
    c.metricArray g y (i,j) = comp c.chart g y i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  rw [← array_entry, Matrix.one_apply]
  rfl

variable [IsManifold 𝓘₃ ∞ S]

/-- The end chart of the library given by an end of the showcase. -/
def IsEnd.endChart {φ : OpenPartialHomeomorph S E3} {g k : Tensor2 S} (h : IsEnd φ g k) :
    EndChart S where
  core := φ.sourceᶜ
  compact := h.compact
  chart := φ
  source := (compl_compl _).symm
  target := h.target
  atlas := h.smooth

variable {g : Metric S} {k : Tensor2 S}

/-- A fixed end chart of the library is an end of the showcase if and only if both arrays lie in
the weighted spaces. -/
theorem isEnd_iff (hg : IsRiemannian 𝓘₃ g.inner) (hk : Atlas.SmoothEntries Initial.basis k)
    (c : EndChart S) : IsEnd c.chart g.inner k ↔
      MemWeighted (exterior 1) 2 (-1 / 2) (c.metricArray g.inner) ∧
        MemWeighted (exterior 1) 1 (-3 / 2) (c.array k) := by
  rw [Initial.mem_end_iff (c.metricArray_smooth hg), Initial.mem_end_iff (c.array_smooth hk),
    endSquare_lt_top_iff (c.metricArray_smooth hg) 2 metric_exponent,
    endSquare_lt_top_iff (c.array_smooth hk) 1 second_exponent]
  simp only [metricArray_entry, array_entry]
  refine ⟨fun h => ⟨h.metric, h.second⟩, fun h => ⟨c.atlas, ?_, c.target, h.1, h.2⟩⟩
  rw [c.source, compl_compl]
  exact c.compact

theorem exists_isEnd_iff (hg : IsRiemannian 𝓘₃ g.inner)
    (hk : Atlas.SmoothEntries Initial.basis k) : (∃ φ, IsEnd φ g.inner k) ↔
      ∃ c : EndChart S, MemWeighted (exterior 1) 2 (-1 / 2) (c.metricArray g.inner) ∧
        MemWeighted (exterior 1) 1 (-3 / 2) (c.array k) :=
  ⟨fun ⟨_, h⟩ => ⟨h.endChart, (isEnd_iff hg hk h.endChart).mp h⟩,
    fun ⟨c, h⟩ => ⟨c.chart, (isEnd_iff hg hk c).mpr h⟩⟩

end Curvature.Showcase
