import Curvature.Introduction.Development.AtlasCut.Region
import Curvature.Weighted.Identification

/-!
# Transport of weighted continuity

Step 4 of `st:main:restriction`. No new choice of chart on a time slice is
needed. The old Cartesian arrays agree on the entire exterior, and their
Hilbert classes precompose with the translated inclusion of time windows.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal.Space.CutMap
open Harmonic (X)
open Weighted (exterior vol)

local notation "S" => 𝓘(ℝ,X)
variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [IsManifold I ∞ M] [IsManifold I' ∞ N]
    {g : BilinearField I M} {f : BilinearField I' N} {J K : Time.Domain}
    {t : M → ℝ} {u : N → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : K, ChartedSpace X (Leaf K u s)] [∀ s : K, IsManifold S ∞ (Leaf K u s)]

variable {h : Space I g J t} {k : Space I' f K u} (C : h.CutMap k)

variable {U : Set J}

variable (A : h.EndAtlas U) (hn : (C.index ⁻¹' U).Nonempty)

def atlas : k.EndAtlas (C.index ⁻¹' U) where
  toEndRegion := C.region A.toEndRegion hn
  slice s := (A.slice (C.windowIndex s)).pull (C.leaf s.val)
  slice_core s := by
    change C.leaf s.val ⁻¹' (A.slice (C.windowIndex s)).core = _
    rw [A.slice_core,C.leaf_core]
  compatible s p := by
    have hp : C.leaf s.val p.val ∉ A.leafCore (C.windowIndex s) := by
      change p.val ∉ C.leaf s.val ⁻¹' A.leafCore (C.windowIndex s)
      rw [← C.leaf_core A.toEndRegion hn s]
      exact p.property
    let r : A.leafDomain (C.windowIndex s) := ⟨C.leaf s.val p.val,hp⟩
    exact (A.compatible _ r).trans
      (congrArg Subtype.val (C.compatible A.toEndRegion hn s p r rfl))

theorem metricArray (s : C.index ⁻¹' U) :
    EqOn ((C.atlas A hn).metricArray s) (A.metricArray (C.windowIndex s)) (exterior 1) :=
  (A.slice (C.windowIndex s)).pull_metricArray (C.leaf s.val) (C.metric s.val)

theorem secondArray (s : C.index ⁻¹' U) :
    EqOn ((C.atlas A hn).secondArray s) (A.secondArray (C.windowIndex s)) (exterior 1) :=
  (A.slice (C.windowIndex s)).pull_array (C.leaf s.val) (C.second s.val)

theorem weighted (w : A.WeightedContinuous) : (C.atlas A hn).WeightedContinuous := by
  have hm (s : C.index ⁻¹' U) :
      A.metricArray (C.windowIndex s) =ᵐ[vol (exterior 1)] (C.atlas A hn).metricArray s :=
    (ae_restrict_mem (exterior 1).isOpen.measurableSet).mono fun _ hx =>
      (C.metricArray A hn s hx).symm
  have hs (s : C.index ⁻¹' U) :
      A.secondArray (C.windowIndex s) =ᵐ[vol (exterior 1)] (C.atlas A hn).secondArray s :=
    (ae_restrict_mem (exterior 1).isOpen.measurableSet).mono fun _ hx =>
      (C.secondArray A hn s hx).symm
  refine ⟨fun s => (w.metric _).congr (hm s),fun s => (w.second _).congr (hs s),?_⟩
  apply (w.continuous.comp C.window_embedding.continuous).congr
  intro s
  exact Prod.ext ((Weighted.MemWeighted.toHs_eq_iff ℝ _ _).mpr (hm s))
    ((Weighted.MemWeighted.toHs_eq_iff ℝ _ _).mpr (hs s))

include C in
theorem admissible (H : ∀ s : J, ∃ U : J.toInterval.Window, s ∈ U.carrier ∧
    ∃ A : h.EndAtlas U.carrier, A.WeightedContinuous) :
    ∀ s : K, ∃ V : K.toInterval.Window, s ∈ V.carrier ∧
      ∃ B : k.EndAtlas V.carrier, B.WeightedContinuous := by
  intro s
  obtain ⟨U,hs,B,hB⟩ := H (C.index s)
  have hn : (C.index ⁻¹' U.carrier).Nonempty := ⟨s,hs⟩
  exact ⟨⟨_,hn,U.connected.preimage_mono C.index_mono.monotone,
    U.isOpen.preimage C.index_embedding.continuous⟩,hs,C.atlas B hn,C.weighted B hn hB⟩

end Curvature.Temporal.Space.CutMap
