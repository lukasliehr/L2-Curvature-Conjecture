import Curvature.Showcase.Spacetime.Patch

/-!
# The vacuum equations in product coordinates

The Ricci tensor of the ambient metric vanishes at the point with time `s` and label `x` if and only
if the coordinate formula `Ric` of the showcase vanishes at `(s, φ x)`, for every chart `φ` of the
maximal atlas at `x`. The two caps are included. Since the parametrization is onto, the vacuum
equations of the spacetime are the coordinate equations at all times and labels.
-/

open Set Filter MeasureTheory Module Manifold
open scoped ContDiff ENNReal Topology

noncomputable section
set_option synthInstance.maxSize 1024

universe u v w z

namespace Curvature.Showcase.Represents

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]
    {E : Type v} {H : Type w} {M : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × S → M}
    [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]
    [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)]
    {h : Temporal.Space I g J t} {P : Temporal.Parametrization I g J t F} {T : ℝ}
    {n : ℝ → S → ℝ} {γ : ℝ → Metric S} {κ : ℝ → Tensor2 S}
    (R : Represents h P T n γ κ) (ht : SmoothScalar I t) (hT : 0 < T)
include R ht hT

/-- The ambient Ricci tensor vanishes at a point if and only if the coordinate formula vanishes
there, in any chart of the maximal atlas and also at the caps. -/
theorem ricci_eq_zero_iff {φ : OpenPartialHomeomorph S E3}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘₃ ∞ S) {s : ℝ} (hs : s ∈ Icc 0 T) {x : S}
    (hx : x ∈ φ.source) :
    h.slab.metric.toSmoothMetric.ricciJet 0 (F (s, x)) = 0 ↔
      ∀ a, (spacetimeMetric n γ T φ).Ric (s, φ x) a = 0 := by
  obtain ⟨C, hC⟩ := R.exists_patch ht hφ hs hx
  have hm : (s, φ x) ∈ (spacetimeMetric n γ T φ).U ∩ C.W := ⟨⟨hs, φ.map_source hx⟩, hC⟩
  rw [C.ricci_eq_zero_iff (R.mem_carrier hs) hx hC h.slab.metric.toSmoothMetric h.atlas
    productBasis]
  simp only [(R.expresses hT C).Ric_eq hm]
  exact ⟨fun H a => H _ _, fun H i j => H ![i, j]⟩

/-- The spacetime is vacuum if and only if the coordinate formula for the Ricci tensor vanishes at
all times and labels. -/
theorem vacuum_iff : h.slab.metric.toSmoothMetric.Vacuum ↔ ∀ s ∈ Icc 0 T, ∀ x a,
    (spacetimeMetric n γ T (chartAt E3 x)).Ric (s, chartAt E3 x x) a = 0 := by
  constructor
  · intro H s hs x
    exact (R.ricci_eq_zero_iff ht hT (IsManifold.chart_mem_maximalAtlas x) hs
      (mem_chart_source E3 x)).mp (H _)
  · intro H p
    obtain ⟨⟨s, x⟩, rfl⟩ := P.onto p
    have hs : s.val ∈ Icc 0 T := R.carrier ▸ s.property
    exact (R.ricci_eq_zero_iff ht hT (IsManifold.chart_mem_maximalAtlas x) hs
      (mem_chart_source E3 x)).mpr (H s.val hs x)

end Curvature.Showcase.Represents
