import Curvature.Geometry.NormalLapse.Differential

/-!
# Product representatives from the two smooth maps

For `st:a30-smooth-trace:normal-lapse`, invertibility of the differential
is a consequence of local C¹ extensions of the inverse and of the inverse
identity on the original side. No inverse identity is needed beyond a face.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.NormalLapse
open NormalFoliation (space time)
open Atlas (differential)

variable {E V H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace V N]

local notation "S" => 𝓘(ℝ,V)

variable [FiniteDimensional ℝ E]

variable {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {X : ℝ × N → M} {χ : OpenPartialHomeomorph N V} {a : M}
    {s : ℝ} {x : N}

variable [FiniteDimensional ℝ V]

omit [ChartedSpace V N] in
theorem Rep.of_inverse (hdim : finrank ℝ (ℝ × V) = finrank ℝ E)
    {D : Set (ℝ × V)} {U : Set E} {F : ℝ × V → E} {G : E → ℝ × V}
    (ho : IsOpen D) (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ F D)
    (hg : ContDiffOn ℝ 1 G U)
    (hmap : ∀ s ∈ J.carrier, ∀ x ∈ χ.source, (s,χ x) ∈ D → X (s,x) ∈ (extChartAt I a).source)
    (he : ∀ s ∈ J.carrier, ∀ x ∈ χ.source, (s,χ x) ∈ D →
      F (s,χ x) = extChartAt I a (X (s,x)))
    (hi : ∀ s ∈ J.carrier, ∀ x ∈ χ.source, X (s,x) ∈ (extChartAt I a).source →
      extChartAt I a (X (s,x)) ∈ U → G (extChartAt I a (X (s,x))) = (s,χ x))
    (hs : s ∈ J.carrier) (hx : x ∈ χ.source) (hD : (s,χ x) ∈ D)
    (hU : extChartAt I a (X (s,x)) ∈ U) :
    ∃ R : Rep I J X χ a, (s,χ x) ∈ R.D ∧ R.f = F := by
  let W := D ∩ F ⁻¹' U
  have hw : IsOpen W := hf.continuousOn.isOpen_inter_preimage ho hu
  let B := (J.carrier ×ˢ χ.target) ∩ W
  have hB : UniqueDiffOn ℝ B := (J.uniqueDiff.prod χ.open_target.uniqueDiffOn).inter hw
  have hGF : EqOn (G ∘ F) id B := by
    rintro ⟨r,y⟩ ⟨⟨hr,hy⟩,h₁,h₂⟩
    obtain ⟨u,hq,rfl⟩ := χ.surjOn hy
    have H := he r hr u hq h₁
    rw [Function.comp_apply,H]
    exact hi r hr u hq (hmap r hr u hq h₁) (H ▸ (show F (r,χ u) ∈ U from h₂))
  refine ⟨⟨W,F,hw,hf.mono inter_subset_left,
    fun r hr u hq hy => hmap r hr u hq hy.1,
    fun r hr u hq hy => he r hr u hq hy.1,?_⟩,⟨hD,?_⟩,rfl⟩
  · intro z hz
    have h₁ := ((hf.contDiffAt (ho.mem_nhds hz.2.1)).differentiableAt (by simp)).hasFDerivAt
    have h₂ := ((hg.contDiffAt (hu.mem_nhds hz.2.2)).differentiableAt one_ne_zero).hasFDerivAt
    have h := Chart.hasFDerivAt_unique_on (hB _ hz) hz (h₂.comp z h₁) (hasFDerivAt_id z) hGF
    have hj : Function.Injective (fderiv ℝ F z) := by
      intro u v huv
      have hh := DFunLike.congr_fun h u
      rw [ContinuousLinearMap.comp_apply,huv,← ContinuousLinearMap.comp_apply,h] at hh
      exact hh.symm
    have hs' := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ F z).toLinearMap) hdim).mp hj
    exact ⟨(LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap ⟨hj,hs'⟩).toContinuousLinearEquiv,rfl⟩
  · rw [mem_preimage,he s hs x hx hD]
    exact hU

end Curvature.NormalLapse
