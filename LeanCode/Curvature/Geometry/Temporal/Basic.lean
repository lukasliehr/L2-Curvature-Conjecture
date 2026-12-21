import Curvature.Geometry.Temporal.FlatChart
import Curvature.Geometry.Time.Regularity
import Curvature.Measure.Coarea.Temporal.Basic
import Curvature.Geometry.ChartInverse

/-!
# Temporal spacetime and full level subtypes

Definition 137.2 (`st:classical-assembly:setting`) and Definition 10.47
(`st:fd010-1:normal-data`). The underlying time domain need not be
forward. The level charts are the spatial coordinates of ambient
flattening charts and the inclusion is the literal subtype inclusion.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

local notation "S" => 𝓘(ℝ, X)

abbrev Leaf (J : Time.Domain) (t : M → ℝ) (s : J) := {p : M // t p = s.val}

def inclusion (J : Time.Domain) (t : M → ℝ) (s : J) : Leaf J t s → M := Subtype.val

variable [FiniteDimensional ℝ E]

structure Space (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (J : Time.Domain) (t : M → ℝ) [∀ s : J, ChartedSpace X (Leaf J t s)] : Prop where
  slab : Coarea.TemporalSlab (V := X) I g J t (Leaf J t) (inclusion J t)
  onto : range t = J.carrier
  atlas : HasChartExtensions I I (id : M → M)
  flatten : ∀ s : J, ∀ p : Leaf J t s, ∃ (c : FlatChart I J t p.val)
    (χ : OpenPartialHomeomorph (Leaf J t s) X), χ ∈ maximalAtlas S ∞ (Leaf J t s) ∧
      χ.source = (inclusion J t s) ⁻¹' c.e.source ∧
        ∀ q ∈ χ.source, c.e q.val = (0,χ q)

namespace Space

variable {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} [∀ s : J, ChartedSpace X (Leaf J t s)]
    (h : Space I g J t)

include h

theorem chart (p : M) : Nonempty (FlatChart I J t p) := by
  obtain ⟨c,_⟩ := h.flatten ⟨t p,h.slab.values p⟩ ⟨p,rfl⟩
  exact ⟨c⟩

theorem boundary (p : M) : I.IsBoundaryPoint p ↔ t p ∈ J.ends := by
  let s : J := ⟨t p,h.slab.values p⟩
  rw [h.slab.boundary,Set.mem_sdiff,and_iff_right (h.slab.values p)]
  change s.val ∉ interior J.carrier ↔ s.val ∈ J.ends
  rw [J.interior_iff,J.ends_iff,not_and_or,not_not,not_not,
    J.mem_lowerEnd_iff,J.mem_upperEnd_iff]

theorem boundary_eq : I.boundary M = ⋃ r ∈ J.ends, t ⁻¹' {r} := by
  ext p
  change I.IsBoundaryPoint p ↔ _
  simp [h.boundary]

theorem inclusion_chart (s : J) (p : Leaf J t s) :
    ∃ (c : FlatChart I J t p.val) (χ : OpenPartialHomeomorph (Leaf J t s) X),
      χ ∈ maximalAtlas S ∞ (Leaf J t s) ∧ p ∈ χ.source ∧
      c.e ∘ inclusion J t s =ᶠ[𝓝 p] fun q => (0,χ q) := by
  obtain ⟨c,χ,hχ,hs,he⟩ := h.flatten s p
  have hp : p ∈ χ.source := hs.symm ▸ (show p ∈ (inclusion J t s) ⁻¹' c.e.source from c.mem)
  exact ⟨c,χ,hχ,hp,(χ.open_source.eventually_mem hp).mono he⟩


theorem corestrict {B K L : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace K] [TopologicalSpace L] [ChartedSpace K L] {A : ModelWithCorners ℝ B K}
    {s : J} {f : L → Leaf J t s} (hf : ContMDiff A I ∞ (inclusion J t s ∘ f)) :
    ContMDiff A S ∞ f := by
  have hc : Continuous f := continuous_induced_rng.mpr hf.continuous
  intro x
  obtain ⟨c,χ,hχ,hx,he⟩ := h.inclusion_chart s (f x)
  have hc' : ContMDiffAt A 𝓘(ℝ,Model) ∞ (c.e ∘ (inclusion J t s ∘ f)) x :=
    (c.smooth c.mem).comp x (hf x)
  have hχ' : ContMDiffAt A S ∞ (χ ∘ f) x := by
    have hp : ContMDiff 𝓘(ℝ,Model) S ∞ (Prod.snd : Model → X) := contDiff_snd.contMDiff
    apply ((hp _).comp x hc').congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually he] with y hy
    exact (congrArg Prod.snd hy).symm
  apply ((contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hx)).comp x hχ').congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.preimage_mem_nhds (χ.open_source.mem_nhds hx)] with y hy
  exact (χ.left_inv hy).symm

end Space
end Curvature.Temporal
