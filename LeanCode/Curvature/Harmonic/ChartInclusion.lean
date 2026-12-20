import Curvature.Harmonic.ChartPair

/-!
# Lifting and restricting smooth charts

Both constructions for `st:x3-019:component` use the actual identity on
the open subset. Only values on the chart source and target are used.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic
open Atlas
local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) (U : Opens M)

omit [IsManifold I ∞ M] in
theorem inverse_smooth (hU : Nonempty U) :
    ContMDiffOn I I ∞ (U.openPartialHomeomorphSubtypeCoe hU).symm U := by
  let e := U.openPartialHomeomorphSubtypeCoe hU
  have he : EqOn (Subtype.val ∘ e.symm) id U := by
    intro x hx
    exact e.right_inv (by rwa [show e.target = U from U.openPartialHomeomorphSubtypeCoe_target hU])
  have hc : ContMDiffOn I I ∞ (Subtype.val ∘ e.symm) U := contMDiffOn_id.congr he
  intro x hx
  exact (ContMDiffWithinAt.subtypeVal_comp_iff U e.symm _ _).mp (hc x hx)

theorem chart_pair_ambient {χ : OpenPartialHomeomorph U X}
    (hχ : χ ∈ maximalAtlas I ∞ U) (x : U) : ∃ ξ, ChartPair U χ ξ := by
  let e := U.openPartialHomeomorphSubtypeCoe ⟨x⟩
  let ξ := e.symm.trans χ
  have he (z : U) : e.symm z.val = z := e.left_inv (show z ∈ e.source from trivial)
  have ht : e.target = U := U.openPartialHomeomorphSubtypeCoe_target ⟨x⟩
  have hs : Subtype.val '' χ.source = ξ.source := by
    rw [show ξ = e.symm.trans χ from rfl,OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source,ht]
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,show e.symm z.val ∈ χ.source by rwa [he]⟩
    · intro hy
      exact ⟨e.symm y,hy.2,e.right_inv (ht.symm ▸ hy.1)⟩
  refine ⟨ξ,hχ,?_,hs,fun z => congrArg χ (he z).symm⟩
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  constructor
  · have h₀ : ξ.source ⊆ (U : Set M) := fun y hy => ht ▸ hy.1
    exact (contMDiffOn_of_mem_maximalAtlas hχ).comp
      ((inverse_smooth U ⟨x⟩).mono h₀) (fun _ hy => hy.2)
  · have h₀ : ξ.target ⊆ χ.target := fun _ hy => hy.1
    exact contMDiff_subtype_val.comp_contMDiffOn
      ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono h₀)

theorem chart_pair_restrict {ξ : OpenPartialHomeomorph M X}
    (hξ : ξ ∈ maximalAtlas I ∞ M) (hs : ξ.source ⊆ U) (x : U) :
    ∃ χ, ChartPair U χ ξ := by
  let χ := ξ.subtypeRestr (s:=U) ⟨x⟩
  have he : χ.source = Subtype.val ⁻¹' ξ.source := ξ.subtypeRestr_source ⟨x⟩
  refine ⟨χ,?_,hξ,by rw [he,image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hs)],
    fun _ => rfl⟩
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  constructor
  · exact (contMDiffOn_of_mem_maximalAtlas hξ).comp contMDiff_subtype_val.contMDiffOn
      (show MapsTo (Subtype.val : U → M) χ.source ξ.source from he.subset)
  · have hh : ContMDiffOn I I ∞ (Subtype.val ∘ χ.symm) χ.target :=
      ((contMDiffOn_symm_of_mem_maximalAtlas hξ).mono (ξ.subtypeRestr_target_subset ⟨x⟩)).congr
        (ξ.subtypeRestr_symm_eqOn ⟨x⟩).symm
    exact fun y hy => (ContMDiffWithinAt.subtypeVal_comp_iff U χ.symm _ _).mp (hh y hy)

end Curvature.Harmonic
