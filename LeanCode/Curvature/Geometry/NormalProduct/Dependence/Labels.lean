import Curvature.Geometry.NormalProduct.Dependence.Joint

/-!
# Substitution of a smooth initial label map

For `st:main:normal-product`, represent the initial map in one spatial
chart and then compose with the open trajectory representative. Only
the allowed side of the final time is used for the agreement.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal

variable {E H M V N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace N] [ChartedSpace V N]

structure LabelRep (I : ModelWithCorners ℝ E H) (J : Time.Domain) (F : ℝ × N → M)
    (χ : OpenPartialHomeomorph N V) (a : M) where
  D : Set (ℝ × V)
  f : ℝ × V → E
  isOpen : IsOpen D
  smooth : ContDiffOn ℝ ∞ f D
  maps : ∀ s ∈ J.carrier, ∀ x ∈ χ.source, (s,χ x) ∈ D → F (s,x) ∈ (extChartAt I a).source
  agrees : ∀ s ∈ J.carrier, ∀ x ∈ χ.source, (s,χ x) ∈ D →
    f (s,χ x) = extChartAt I a (F (s,x))

variable {I : ModelWithCorners ℝ E H} {J : Time.Domain} {Γ : M → ℝ → M}
    {χ : OpenPartialHomeomorph N V} {ι : N → M} {x : N} {s : ℝ} {a : M}

theorem JointAt.product [IsManifold I ∞ M] [IsManifold 𝓘(ℝ, V) ∞ N]
    (h : JointAt I J Γ (ι x) s) (hι : ContMDiff 𝓘(ℝ, V) I ∞ ι)
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ, V) ∞ N) (hx : x ∈ χ.source)
    (ha : Γ (ι x) s ∈ (extChartAt I a).source) :
    ∃ R : LabelRep I J (fun z => Γ (ι z.2) z.1) χ a, (s,χ x) ∈ R.D := by
  let p := ι x
  have hp := mem_extChartAt_source (I := I) p
  obtain ⟨R,hm⟩ := h p a hp ha
  let U := χ.target ∩ χ.symm ⁻¹' (ι ⁻¹' (extChartAt I p).source)
  let Y := fun z : ℝ × V => (z.1,extChartAt I p (ι (χ.symm z.2)))
  have ho : IsOpen U := χ.isOpen_inter_preimage_symm
    ((isOpen_extChartAt_source p).preimage hι.continuous)
  have hc : ContDiffOn ℝ ∞ (fun v => extChartAt I p (ι (χ.symm v))) U := by
    have he : ContMDiffOn I 𝓘(ℝ,E) ∞ (extChartAt I p) (extChartAt I p).source := by
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
    exact contMDiffOn_iff_contDiffOn.mp (he.comp (hι.comp_contMDiffOn
      ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono inter_subset_left)) inter_subset_right)
  have hy : ContDiffOn ℝ ∞ Y (Prod.snd ⁻¹' U) :=
    contDiffOn_fst.prodMk (hc.comp contDiffOn_snd (mapsTo_preimage _ _))
  have he (r : ℝ) (q : N) (hq : q ∈ χ.source) :
      Y (r,χ q) = (r,extChartAt I p (ι q)) := by simp only [Y,χ.left_inv hq]
  have hs (q : N) (hq : q ∈ χ.source) (hu : χ q ∈ U) :
      ι q ∈ (extChartAt I p).source := by
    have hh : ι (χ.symm (χ q)) ∈ (extChartAt I p).source := hu.2
    rwa [χ.left_inv hq] at hh
  refine ⟨⟨(Prod.snd ⁻¹' U) ∩ Y ⁻¹' R.D,R.f ∘ Y,hy.continuousOn.isOpen_inter_preimage
    (ho.preimage continuous_snd) R.isOpen,R.smooth.comp (hy.mono inter_subset_left)
      inter_subset_right,?_,?_⟩,⟨χ.map_source hx,?_⟩,?_⟩
  · intro r hr q hq hz
    exact R.maps r hr _ (hs _ hq hz.1) ((he r q hq) ▸ (show Y (r,χ q) ∈ R.D from hz.2))
  · intro r hr q hq hz
    rw [Function.comp_apply,he _ _ hq]
    exact R.agrees r hr _ (hs _ hq hz.1) ((he r q hq) ▸ (show Y (r,χ q) ∈ R.D from hz.2))
  · change ι (χ.symm (χ x)) ∈ (extChartAt I p).source
    rw [χ.left_inv hx]
    exact hp
  · rw [mem_preimage,he _ _ hx]
    exact hm

end Curvature.Temporal
