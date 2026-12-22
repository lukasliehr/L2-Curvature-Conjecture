import Curvature.Optical.AngularGeometry.SlabFields

/-!
# Constructions of normal products

For `st:fm114-1:geometry`. Smooth extensions in one chart near every point give extensions in
every chart, by the coordinate change with the time held fixed. In particular the slice metrics
and the lapse on `J × ℝ³` in Cartesian coordinates form a normal product without further
conditions.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.NormalSlab

open Atlas (coefficients differential coefficients_apply coefficients_transition)
open Chart (Form Lin)
open Slab (Germ SmoothParam side coord change)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    {χ ξ : OpenPartialHomeomorph M E} {I : Set ℝ} {t : ℝ} {x : M}

local notation "𝓢" => 𝓘(ℝ,E)

/-- The components of a family of forms extend in every chart if they extend in one. -/
theorem germ_coefficients {h : ℝ → BilinearField 𝓘(ℝ,E) M} (hχ : χ ∈ maximalAtlas 𝓢 ∞ M)
    (hy : x ∈ χ.source) (hξ : ξ ∈ maximalAtlas 𝓢 ∞ M) (hx : x ∈ ξ.source)
    (hg : Germ I (fun z : ℝ × E => coefficients χ (h z.1) z.2) (t,χ x)) :
    Germ I (fun z : ℝ × E => coefficients ξ (h z.1) z.2) (t,ξ x) := by
  obtain ⟨U,g,ho,hz,hg,he⟩ := hg.open_extension
  let O := ξ.target ∩ ξ.symm ⁻¹' χ.source
  have hO : IsOpen O := ξ.isOpen_inter_preimage_symm χ.open_source
  have hc := Slab.change_smooth hξ hχ
  have hW := hc.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hO) ho
  let A : ℝ × E → Lin E E := fun z => fderiv ℝ (χ ∘ ξ.symm) z.2
  have hA : ContDiffOn ℝ ∞ A (univ ×ˢ O) :=
    (Atlas.transition_smooth hξ hχ).comp contDiffOn_snd fun _ hw => hw.2
  let k : ℝ × E → Form E := fun z =>
    ((ContinuousLinearMap.compL ℝ E E ℝ).flip (A z)).comp ((g (change ξ χ z)).comp (A z))
  have hk : ContDiffOn ℝ ∞ k ((univ ×ˢ O) ∩ change ξ χ ⁻¹' U) := by
    have hA' := hA.mono (t := (univ ×ˢ O) ∩ change ξ χ ⁻¹' U) inter_subset_left
    have hL : ContDiff ℝ ∞ (fun B : Lin E E => (ContinuousLinearMap.compL ℝ E E ℝ).flip B) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Lin E E) (F := Lin (Lin E ℝ) (Lin E ℝ)) _
    have hl : ContDiffOn ℝ ∞ (fun z => (ContinuousLinearMap.compL ℝ E E ℝ).flip (A z))
        ((univ ×ˢ O) ∩ change ξ χ ⁻¹' U) := hL.comp_contDiffOn hA'
    exact hl.clm_comp ((hg.comp (hc.mono inter_subset_left) fun _ hw => hw.2).clm_comp hA')
  refine Slab.germ_iff.mpr ⟨_,k,hW,⟨⟨mem_univ _,Slab.overlap hx hy⟩,?_⟩,hk,?_⟩
  · change change ξ χ (t,ξ x) ∈ U
    rwa [Slab.change_at hx]
  · intro z hz
    have hw : ξ.symm z.2 ∈ χ.source := hz.2.1.2.2
    have hs := ξ.map_target hz.2.1.2.1
    have hr := ξ.right_inv hz.2.1.2.1
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    have h₁ := coefficients_transition hξ hs hχ hw (h z.1) u v
    rw [hr] at h₁
    change _ = coefficients ξ (h z.1) z.2 u v
    rw [h₁]
    change g (change ξ χ z) (A z u) (A z v) = _
    have hm : change ξ χ z ∈ side I E ∩ U := ⟨⟨hz.1.1,mem_univ _⟩,hz.2.2⟩
    rw [he hm]
    rfl

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A symmetric positive form with smooth components is a Riemannian metric. -/
theorem riemannian_of {g : BilinearField 𝓘(ℝ,E) M} (hs : ∀ x u v, g x u v = g x v u)
    (hp : ∀ x v, v ≠ 0 → 0 < g x v v)
    (hc : ∀ x, ContDiffAt ℝ ∞ (coefficients (chartAt E x) g) (chartAt E x x)) :
    IsRiemannian 𝓢 g where
  toSmoothMetric := smoothMetric_iff_entries.mpr ⟨hs,fun x u v huv => by
    by_contra hne
    have he : g x (u-v) = 0 := by rw [map_sub,huv,sub_self]
    have h := hp x (u-v) (sub_ne_zero.mpr hne)
    rw [he,zero_apply] at h
    exact h.false,(Atlas.smoothEntries_iff_preferred _).mpr hc⟩
  positive := hp

/-- A normal product from extensions in the preferred charts. -/
def ofCharts (dimension : finrank ℝ E = 3) (n : ℝ × M → ℝ) (h : ℝ → BilinearField 𝓘(ℝ,E) M)
    (positive : ∀ t ∈ J.carrier, ∀ x, 0 < n (t,x))
    (symm : ∀ t ∈ J.carrier, ∀ x u v, h t x u v = h t x v u)
    (definite : ∀ t ∈ J.carrier, ∀ x v, v ≠ 0 → 0 < h t x v v)
    (smooth_n : ∀ t ∈ J.carrier, ∀ x, Germ J.carrier (coord (chartAt E x) n) (t,chartAt E x x))
    (smooth_h : ∀ t ∈ J.carrier, ∀ x, Germ J.carrier
      (fun z : ℝ × E => coefficients (chartAt E x) (h z.1) z.2) (t,chartAt E x x)) :
    NormalSlab J E M where
  dimension := dimension
  n := n
  h := h
  positive := positive
  riemannian := fun t ht => riemannian_of (symm t ht) (definite t ht) fun x => by
    have hd := (smooth_h t ht x).regular ⟨ht,mem_univ _⟩
    have hj : ContDiffWithinAt ℝ ∞ (fun y : E => (t,y)) univ (chartAt E x x) :=
      (contDiff_const.prodMk contDiff_id).contDiffWithinAt
    exact contDiffWithinAt_univ.mp (hd.comp _ hj fun _ _ => ⟨ht,mem_univ _⟩)
  smooth_n := .of_charts fun t ht x =>
    ⟨chartAt E x,chart_mem_maximalAtlas x,mem_chart_source E x,smooth_n t ht x⟩
  smooth_h := fun _ hχ t ht x hx => germ_coefficients (chart_mem_maximalAtlas x)
    (mem_chart_source E x) hχ hx (smooth_h t ht x)

section Space

theorem coefficients_self (g : BilinearField 𝓘(ℝ,E) E) (x y : E) :
    coefficients (chartAt E x) g y = g y := by
  have h : mfderiv 𝓢 𝓢 (id : E → E) y = ContinuousLinearMap.id ℝ E := mfderiv_id
  ext u v
  change g y (mfderiv 𝓢 𝓢 (id : E → E) y u) (mfderiv 𝓢 𝓢 (id : E → E) y v) = g y u v
  rw [h]
  rfl

/-- The normal product on `J × ℝ³` with given Cartesian components. -/
def ofSpace (dimension : finrank ℝ E = 3) (n : ℝ × E → ℝ) (g : ℝ × E → Form E)
    (smooth_n : Slab.Smooth J.carrier n) (smooth_g : Slab.Smooth J.carrier g)
    (positive : ∀ z ∈ side J.carrier E, 0 < n z)
    (symm : ∀ z ∈ side J.carrier E, ∀ u v, g z u v = g z v u)
    (definite : ∀ z ∈ side J.carrier E, ∀ v, v ≠ 0 → 0 < g z v v) : NormalSlab J E E :=
  ofCharts dimension n (fun t x => g (t,x)) (fun t ht x => positive (t,x) ⟨ht,mem_univ _⟩)
    (fun t ht x => symm (t,x) ⟨ht,mem_univ _⟩) (fun t ht x => definite (t,x) ⟨ht,mem_univ _⟩)
    (fun t ht x => smooth_n (t,x) ⟨ht,mem_univ _⟩)
    (fun t ht x => by
      have h : (fun z : ℝ × E => coefficients (chartAt E x)
          (fun y => g (z.1,y) : BilinearField 𝓘(ℝ,E) E) z.2) = g :=
        funext fun z => coefficients_self _ x z.2
      rw [h]
      exact smooth_g (t,x) ⟨ht,mem_univ _⟩)

end Space
end Curvature.Optical.AngularGeometry.NormalSlab
