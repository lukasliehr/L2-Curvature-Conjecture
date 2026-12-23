import Curvature.Geometry.ChartInverse
import Curvature.Geometry.NormalLapse.Differential
import Curvature.Measure.Coarea.SlabDivergence.Flat

/-!
# The labels of a leaf

At each time the product map identifies the labels with any embedded model of the leaf by a
diffeomorphism. A map into a leaf is smooth as soon as it is smooth into the slab, by the flat
charts of the slab. For `st:fm145-1:fixed-phase` this gives the map `𝒫_r⁻¹` on `Σ_r`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature

open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
    [ChartedSpace X N] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ}
    {Q : J → Type*} [∀ r, TopologicalSpace (Q r)] [∀ r, ChartedSpace X (Q r)]
    [∀ r, IsManifold S ∞ (Q r)] {j : ∀ r, Q r → M}

/-- A map into a leaf is smooth if it is smooth as a map into the slab. -/
theorem Coarea.TemporalSlab.corestrict (h : Coarea.TemporalSlab (V := X) I g J t Q j)
    (hatlas : HasChartExtensions I I (id : M → M)) {r : J} {f : N → Q r}
    (hf : ContMDiff S I ∞ (j r ∘ f)) : ContMDiff S S ∞ f := by
  have hfc : Continuous f := (h.embedding r).continuous_iff.mpr hf.continuous
  intro x
  obtain ⟨c,χ,hχ,hx,hs,he⟩ := h.flatten hatlas r (f x)
  let a := j r (f x)
  have ha : a ∈ (extChartAt I a).source := mem_extChartAt_source _
  obtain ⟨φ,U,hU,hxU,hφ,hz⟩ := c.forward a c.mem a ha
  have h₁ : ContMDiffAt S 𝓘(ℝ,E) ∞ (fun y => extChartAt I a (j r (f y))) x :=
    ContMDiffAt.comp (f := j r ∘ f) (g := extChartAt I a) x contMDiffAt_extChartAt (hf x)
  have h₂ : ContMDiffAt S S ∞ (fun y => (φ (extChartAt I a (j r (f y)))).2) x :=
    ContMDiffAt.comp (f := fun y => extChartAt I a (j r (f y))) (g := fun z => (φ z).2) x
      (contDiffAt_snd.comp _ (hφ.contDiffAt (hU.mem_nhds hxU))).contMDiffAt h₁
  have hn : ∀ᶠ y in 𝓝 x, f y ∈ χ.source ∧ (φ (extChartAt I a (j r (f y)))).2 = χ (f y) := by
    filter_upwards [hfc.continuousAt.preimage_mem_nhds (χ.open_source.mem_nhds hx),
      (hf x).continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) a),
      h₁.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)] with y hy hy' hyU
    refine ⟨hy,?_⟩
    have h₃ : φ (extChartAt I a (j r (f y))) = c.e (j r (f y)) := (hz _ hy' hyU).2
    rw [h₃,he _ hy]
  have hxe : (φ (extChartAt I a (j r (f x)))).2 = χ (f x) := (hn.self_of_nhds).2
  have h₃ : ContMDiffAt S S ∞ χ.symm ((φ (extChartAt I a (j r (f x)))).2) := by
    rw [hxe]
    exact (contMDiffOn_symm_of_mem_maximalAtlas hχ).contMDiffAt
      (χ.open_target.mem_nhds (χ.map_source hx))
  refine (h₃.comp x h₂).congr_of_eventuallyEq ?_
  filter_upwards [hn] with y hy
  rw [Function.comp_apply,hy.2,χ.left_inv hy.1]

namespace NormalLapse.Product

variable [IsManifold S ∞ N] {F : ℝ × N → M} (P : Product (V := X) I g J t F)
    (h : Coarea.TemporalSlab (V := X) I g J t Q j)

include P h

/-- The product map at a time identifies the leaf with the labels. -/
theorem exists_labels (r : J) : ∃ Ψ : Q r ≃ₘ^∞⟮S,S⟯ N, ∀ p, F (r.val,Ψ p) = j r p := by
  have hrange (y : N) : ∃ p, j r p = F (r.val,y) := by
    have hm : F (r.val,y) ∈ range (j r) := by
      rw [h.levels]
      exact P.level r r.property y
    exact hm
  choose κ hκ using hrange
  have hs : ContMDiff S S ∞ κ := h.corestrict P.atlas (by
    rw [show j r ∘ κ = leaf F r.val from funext hκ]
    exact P.leaf_smooth r.property)
  have hb : Function.Bijective κ := by
    refine ⟨fun y z hyz => ?_,fun p => ?_⟩
    · refine (P.leaf_embedding r.property).injective ?_
      change F (r.val,y) = F (r.val,z)
      rw [← hκ,← hκ,hyz]
    · have hp : j r p ∈ range (leaf F r.val) := by
        rw [P.levels]
        exact h.level r p
      obtain ⟨y,hy⟩ := hp
      exact ⟨y,(h.embedding r).injective ((hκ y).trans hy)⟩
  have hd (y : N) : Function.Bijective (mfderiv S S κ y) := by
    let L := mfderiv S S κ y
    have hi : Function.Injective L := by
      intro u v huv
      refine P.leaf_injective r.property y ?_
      have hc : mfderiv S I (leaf F r.val) y =
          (mfderiv S I (j r) (κ y)).comp (mfderiv S S κ y) := by
        rw [show leaf F r.val = j r ∘ κ from (funext hκ).symm]
        exact mfderiv_comp y ((h.smooth r).mdifferentiable (by simp) _)
          (hs.mdifferentiable (by simp) y)
      have h₁ := DFunLike.congr_fun hc u
      have h₂ := DFunLike.congr_fun hc v
      exact h₁.trans ((congrArg (mfderiv S I (j r) (κ y)) huv).trans h₂.symm)
    letI := tangent_finite S y
    letI := tangent_finite S (κ y)
    exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
      (by rw [tangent_finrank,tangent_finrank])).mp hi⟩
  let D := IsLocalDiffeomorph.diffeomorphOfBijective (fun y => chart_inverse (by simp) hs (hd y)) hb
  refine ⟨D.symm,fun p => ?_⟩
  rw [← hκ]
  exact congrArg (j r) (D.apply_symm_apply p)

end NormalLapse.Product
end Curvature
