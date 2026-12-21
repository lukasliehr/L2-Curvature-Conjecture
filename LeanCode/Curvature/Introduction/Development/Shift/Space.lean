import Curvature.Introduction.Development.Shift.Clock
import Curvature.Introduction.Development.AtlasCut

/-!
# Reindexing the temporal spacetime

Step 1 of `st:main:restriction`. The point map on corresponding levels
is the identity. Transport the leaf atlases and reuse the ambient
flattening charts, including the inward half-space at an attained end.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] {t : M → ℝ} {K : Time.Domain}
    {s : ℝ} (hs : IsLeast K.carrier s)

def shiftedHomeo (τ : K.rebase hs) :
    Leaf (K.rebase hs).toDomain (shiftedClock t s) τ ≃ₜ Leaf K t (K.oldTime hs τ) where
  toFun p := ⟨p.val,(shiftedClock_level _ _).mp p.property⟩
  invFun q := ⟨q.val,(shiftedClock_level _ _).mpr q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

variable [∀ r : K, ChartedSpace X (Leaf K t r)]

@[implicit_reducible] def shiftedCharts :
    ∀ τ : K.rebase hs, ChartedSpace X (Leaf (K.rebase hs).toDomain (shiftedClock t s) τ) :=
  fun τ => Harmonic.SmallCarrier.inducedCharts (shiftedHomeo (t := t) hs τ)

variable [∀ r : K, IsManifold S ∞ (Leaf K t r)]

theorem shiftedManifold :
    letI := shiftedCharts (t := t) hs
    ∀ τ : K.rebase hs, IsManifold S ∞ (Leaf (K.rebase hs).toDomain (shiftedClock t s) τ) :=
  fun τ => Harmonic.SmallCarrier.inducedManifold (shiftedHomeo (t := t) hs τ)

def shiftedDiffeo (τ : K.rebase hs) :
    letI := shiftedCharts (t := t) hs
    Leaf (K.rebase hs).toDomain (shiftedClock t s) τ ≃ₘ^∞⟮S,S⟯ Leaf K t (K.oldTime hs τ) :=
  Harmonic.SmallCarrier.inducedDiffeomorph (shiftedHomeo (t := t) hs τ)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    [FiniteDimensional ℝ E] {g : BilinearField I M}

namespace Space

variable (h : Space I g K t)

def shiftedFlat {p : M} (c : FlatChart I K t p) :
    FlatChart I (K.rebase hs).toDomain (shiftedClock t s) p where
  e := c.e
  mem := c.mem
  open_source := c.open_source
  continuous := c.continuous
  continuous_inv := c.continuous_inv
  W := c.W
  isOpen := c.isOpen
  target := by
    have H : shiftedClock t s p ∈ (K.rebase hs).ends ↔ t p ∈ K.ends :=
      K.translated_ends hs (h.time p)
    simp_rw [H]
    exact c.target
  center := c.center
  level q hq := by rw [shiftedClock,shiftedClock,sub_left_inj]; exact c.level q hq
  forward := c.forward
  inverse := c.inverse

include h in
theorem shifted_flatten (τ : K.rebase hs)
    (p : Leaf (K.rebase hs).toDomain (shiftedClock t s) τ) :
    letI := shiftedCharts (t := t) hs
    ∃ (c : FlatChart I (K.rebase hs).toDomain (shiftedClock t s) p.val)
      (χ : OpenPartialHomeomorph (Leaf (K.rebase hs).toDomain (shiftedClock t s) τ) X),
      χ ∈ maximalAtlas S ∞ (Leaf (K.rebase hs).toDomain (shiftedClock t s) τ) ∧
        χ.source = (inclusion (K.rebase hs).toDomain (shiftedClock t s) τ) ⁻¹' c.e.source ∧
          ∀ q ∈ χ.source, c.e q.val = (0,χ q) := by
  letI := shiftedCharts (t := t) hs
  letI := shiftedManifold (t := t) hs
  let e := shiftedDiffeo (t := t) hs τ
  obtain ⟨c,χ,hχ,hsrc,hval⟩ := h.flatten _ (e p)
  refine ⟨h.shiftedFlat hs c,IsometricPullback.chart e χ,IsometricPullback.chart_atlas e hχ,
    ?_,fun q hq => hval (e q) hq⟩
  rw [IsometricPullback.chart_source,hsrc]
  rfl

include h in
theorem shiftedSpace :
    letI := shiftedCharts (t := t) hs
    Space I g (K.rebase hs).toDomain (shiftedClock t s) := by
  letI := shiftedCharts (t := t) hs
  letI := shiftedManifold (t := t) hs
  refine ⟨?_,h.shiftedClock_range hs,h.atlas,h.shifted_flatten hs⟩
  refine ⟨h.slab.dimension,h.slab.spatial,h.slab.metric,h.slab.clock.sub contMDiff_const,
    fun p => (h.shifted_square s p).trans_lt (h.slab.timelike p),h.shiftedClock_mem hs,?_,
    fun _ => Subtype.range_val,fun _ => Topology.IsEmbedding.subtypeVal,?_,?_⟩
  · intro p
    exact (h.slab.interior p).trans (K.translated_interior hs (h.time p)).symm
  · intro τ
    exact (h.slab.smooth _).comp (shiftedDiffeo (t := t) hs τ).contMDiff
  · intro τ p
    let e := shiftedDiffeo (t := t) hs τ
    change Function.Injective
      (mfderiv S I (inclusion K t (K.oldTime hs τ) ∘ e) p)
    rw [mfderiv_comp _ ((h.slab.smooth _).mdifferentiable (by simp) _)
      (e.mdifferentiable (by simp) _)]
    exact (h.slab.immersion _ _).comp (e.mfderivToContinuousLinearEquiv (by simp) p).injective

end Space
end Curvature.Temporal
