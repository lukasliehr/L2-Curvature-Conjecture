import Curvature.Sequence.Bundle.Basic

/-!
# Local sections in bundle charts

For `st:sequence:bundle-setting` a section on an open set is a
dependent function whose regularity is tested only there. The
coordinate criterion works in every smooth local trivialization.
-/

open Filter Module Set IsManifold Bundle FiberBundle
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Sequence.Bundle

section Coordinates

variable {E M A ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {V : M → Type*} [TopologicalSpace (TotalSpace A V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V] [ContMDiffVectorBundle ∞ A V 𝓘(ℝ,E)]
    {k : ℕ∞ω} {O : Set M} {u : ∀ p, V p}

local notation "I" => 𝓘(ℝ,E)
local notation "B" => ModelWithCorners.prod I 𝓘(ℝ,A)

omit [IsManifold I ∞ M] in
theorem section_of_components (b : Basis ι ℝ A) (hk : k ≤ ∞) (ho : IsOpen O)
    {χ : OpenPartialHomeomorph M E} (hχ : χ ∈ maximalAtlas I ∞ M)
    (h : ∀ e : Trivialization A (TotalSpace.proj : TotalSpace A V → M),
      ContMDiffOn B B ∞ e e.source → ∀ j,
        ContDiffOn ℝ k (fun y => b.repr (e ((T% u) (χ.symm y))).2 j)
          (χ.target ∩ χ.symm ⁻¹' (O ∩ e.baseSet))) :
    ContMDiffOn I B k (T% u) (O ∩ χ.source) := by
  rintro p ⟨hp,hs⟩
  letI : ContMDiffVectorBundle k A V I := ContMDiffVectorBundle.of_le hk
  let e := trivializationAt A V p
  have he : p ∈ e.baseSet := mem_baseSet_trivializationAt A V p
  have hw : χ p ∈ χ.target ∩ χ.symm ⁻¹' (O ∩ e.baseSet) := by
    refine ⟨χ.map_source hs,?_⟩
    rw [mem_preimage,χ.left_inv hs]
    exact ⟨hp,he⟩
  have hn := (χ.isOpen_inter_preimage_symm (ho.inter e.open_baseSet)).mem_nhds hw
  apply ContMDiffAt.contMDiffWithinAt
  refine (contMDiffAt_iff_localFrame_coeff (e := e) b he).mpr fun j => ?_
  have hd := (h e e.contMDiffOn j).contDiffAt hn
  apply (hd.contMDiffAt.comp p ((contMDiffAt_of_mem_maximalAtlas hχ hs).of_le hk)).congr_of_eventuallyEq
  filter_upwards [χ.open_source.mem_nhds hs,e.open_baseSet.mem_nhds he] with q hq hq'
  rw [Function.comp_apply,χ.left_inv hq]
  exact e.localFrame_coeff_eq_coeff (s := u) (b := b) hq'

/-- Scalar components in base and fibre coordinates on their overlap. -/
theorem section_iff_components (b : Basis ι ℝ A) (hk : k ≤ ∞) (ho : IsOpen O) :
    ContMDiffOn I B k (T% u) O ↔
      ∀ χ ∈ maximalAtlas I ∞ M,
      ∀ e : Trivialization A (TotalSpace.proj : TotalSpace A V → M),
      ContMDiffOn B B ∞ e e.source → ∀ j,
        ContDiffOn ℝ k (fun y => b.repr (e ((T% u) (χ.symm y))).2 j)
          (χ.target ∩ χ.symm ⁻¹' (O ∩ e.baseSet)) := by
  constructor
  · intro hu χ hχ e he j
    let W := χ.target ∩ χ.symm ⁻¹' (O ∩ e.baseSet)
    have hξ : ContMDiffOn I I k χ.symm W :=
      ((contMDiffOn_symm_of_mem_maximalAtlas hχ).of_le hk).mono inter_subset_left
    have hc : ContMDiffOn I B k ((T% u) ∘ χ.symm) W :=
      hu.comp hξ (fun _ hy => hy.2.1)
    have hd := (he.of_le hk).comp hc (fun _ hy => e.mem_source.mpr hy.2.2)
    let L := (b.coord j).toContinuousLinearMap
    exact contMDiffOn_iff_contDiffOn.mp (L.contDiff.contMDiff.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hd))
  intro h p hp
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hU := section_of_components b hk ho hχ (h _ hχ)
  exact (hU.contMDiffAt ((ho.inter (chartAt E p).open_source).mem_nhds
    ⟨hp,mem_chart_source _ _⟩)).contMDiffWithinAt

end Coordinates

theorem compact_support_iff {M : Type*} [TopologicalSpace M] {V : M → Type*}
    [∀ x, NormedAddCommGroup (V x)] (u : ∀ p, V p) :
    HasCompactSupport (fun p => ‖u p‖) ↔ IsCompact (closure {p | u p ≠ 0}) := by
  have he : Function.support (fun p => ‖u p‖) = {p | u p ≠ 0} := by
    ext x
    simp [Function.mem_support]
  rw [HasCompactSupport,tsupport,he]

end Curvature.Sequence.Bundle
