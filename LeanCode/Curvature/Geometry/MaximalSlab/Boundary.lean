import Curvature.Geometry.MaximalSlab.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The boundary of a maximal slab

At an interior clock value, the derivatives of the smooth fibre and
the two-sided normal orbit span the ambient tangent space. At a face
they would all annihilate the nonzero differential of the defining
coordinate. In the converse direction a submersion takes an interior
point to an interior clock value.

See `st:global-maximal:slab`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.MaximalSlab

open Harmonic (X)
open Temporal (Leaf inclusion Orbit)

local notation "A" => 𝓡∂ 4
local notation "R" => 𝓘(ℝ,ℝ)
local notation "S" => 𝓘(ℝ,X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M}

theorem face_coordinate {p q : M} (hq : q ∈ (extChartAt A p).source) :
    (A).IsBoundaryPoint q ↔ extChartAt A p q 0 = 0 := by
  have hq' := hq
  rw [extChartAt_source] at hq'
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := A) one_ne_zero
      (chart_mem_atlas (EuclideanHalfSpace 4) p) hq']
  change extChartAt A p q ∉ interior (extChartAt A p).target ↔ _
  have hx := (extChartAt A p).map_source hq
  rw [extChartAt_target] at hx ⊢
  rw [interior_inter,((chartAt (EuclideanHalfSpace 4) p).open_target.preimage
    (A).continuous_symm).interior_eq,interior_range_modelWithCornersEuclideanHalfSpace]
  rw [mem_inter_iff,and_iff_right hx.1,mem_setOf_eq,not_lt]
  exact ⟨fun h => le_antisymm h (chartAt (EuclideanHalfSpace 4) p q).property,
    fun h => h.le⟩

private theorem face_zero {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N]
    {j : N → M} {x : N} (hj : MDifferentiableAt 𝓘(ℝ,V) A j x)
    (hb : (A).IsBoundaryPoint (j x)) (u : TangentSpace 𝓘(ℝ,V) x) :
    chartD A (j x) (j x) (mfderiv 𝓘(ℝ,V) A j x u) 0 = 0 := by
  let L : E₄ →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let α := extChartAt A (j x)
  let f := L ∘ α ∘ j
  have hα : MDifferentiableAt A 𝓘(ℝ,E₄) α (j x) :=
    mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have hL := L.differentiableAt.mdifferentiableAt (x := α (j x))
  have hf : MDifferentiableAt 𝓘(ℝ,V) R f x := hL.comp x (hα.comp x hj)
  have he : f x = 0 := (face_coordinate (mem_extChartAt_source _)).mp hb
  let χ := extChartAt 𝓘(ℝ,V) x
  have hm : IsLocalMin (f ∘ χ.symm) (χ x) := by
    refine .of_forall fun y => ?_
    rw [Function.comp_apply,χ.left_inv (mem_extChartAt_source x),he]
    exact (chartAt (EuclideanHalfSpace 4) (j x) (j (χ.symm y))).property
  have ht := (isOpen_extChartAt_target (I := 𝓘(ℝ,V)) x).mem_nhds (mem_extChartAt_target x)
  have hz := hm.hasFDerivAt_eq_zero ((Current.scalar_entry_diff hf).differentiableAt ht).hasFDerivAt
  have H := Current.scalar_entry_deriv hf u
  rw [fderivWithin_of_mem_nhds ht,hz] at H
  have hd := mfderiv_comp x hL (hα.comp x hj)
  rw [mfderiv_comp x hα hj,mfderiv_eq_fderiv,L.fderiv] at hd
  exact (DFunLike.congr_fun hd u).symm.trans H.symm

variable {J : Time.Domain} {t : M → ℝ} {a b : ℝ} {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : MaximalSlab g J t a b o)
include h

theorem clock_interior {p : M} (hp : (A).IsInteriorPoint p) : t p ∈ interior J.carrier := by
  have hs := mem_extChartAt_source (I := A) p
  obtain ⟨τ,D,hτ⟩ := h.clock p p hs
  have hd := (hτ.smooth.contDiffAt (hτ.isOpen.mem_nhds hτ.mem)).hasStrictFDerivAt (by simp)
  have he := h.metric.normalVelocity_clock (h.timelike p)
  rw [hτ.deriv hs hτ.mem,ContinuousLinearMap.comp_apply] at he
  have hm := hd.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr (by
    intro r
    refine ⟨r • chartD A p p (normalVelocity A g t p),?_⟩
    change fderiv ℝ τ _ _ = _
    rw [map_smul,he,smul_eq_mul,mul_one]))
  rw [hτ.agrees p hs hτ.mem] at hm
  rw [mem_interior_iff_mem_nhds,← hm,Filter.mem_map]
  filter_upwards [mem_interior_iff_mem_nhds.mp (ModelWithCorners.isInteriorPoint_iff.mp hp),
    hτ.isOpen.mem_nhds hτ.mem] with y hy hD
  obtain ⟨q,hq,rfl⟩ := (extChartAt A p).surjOn hy
  rw [mem_preimage,hτ.agrees q hq hD]
  exact h.values q

theorem interior_iff (p : M) : (A).IsInteriorPoint p ↔ t p ∈ interior J.carrier := by
  refine ⟨h.clock_interior,fun htp => ?_⟩
  apply (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint p).mpr
  intro hb
  let L := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).comp (chartD A p p)
  obtain ⟨γ,hp,H⟩ := h.orbit p
  have hV : L (normalVelocity A g t p) = 0 := by
    have hu := mem_interior_iff_mem_nhds.mp htp
    have hd := (H.path.contMDiffAt hu).mdifferentiableAt one_ne_zero
    have hx : (A).IsBoundaryPoint (γ (t p)) := by rwa [hp]
    have hv := face_zero hd hx (1 : ℝ)
    rw [← mfderivWithin_of_mem_nhds hu,H.velocity _ (h.values p),hp] at hv
    exact hv
  have hz (v : TangentSpace A p) : L v = 0 := by
    let s : J := ⟨t p,h.values p⟩
    let q : Leaf J t s := ⟨p,rfl⟩
    let u := v - mvfderiv A t p v • normalVelocity A g t p
    have hu : u ∈ LinearMap.range (mfderiv S A (inclusion J t s) q).toLinearMap := by
      rw [h.tangent]
      change mvfderiv A t p u = 0
      rw [show u = v - _ from rfl,map_sub,map_smul,h.metric.normalVelocity_clock
        (h.timelike p),smul_eq_mul,mul_one,sub_self]
    obtain ⟨w,hw⟩ := hu
    have he : L u = 0 := by
      rw [← hw]
      exact face_zero ((h.level s).smooth.mdifferentiable (by simp) q) hb w
    simpa only [u,map_sub,map_smul,hV,smul_zero,sub_zero] using he
  obtain ⟨v,hv⟩ := (chartD_invertible A (mem_extChartAt_source p)).surjective
    (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
  have H' : chartD A p p v 0 = 0 := hz v
  simp [hv] at H'

theorem slab : Coarea.TemporalSlab (V := X) A g J t (Leaf J t) (inclusion J t) where
  dimension := by simp
  spatial := by simp [X]
  metric := h.metric
  clock := h.clock_smooth.of_le (by simp)
  timelike := h.timelike
  values := h.values
  interior := h.interior_iff
  levels s := by
    ext p
    exact ⟨by rintro ⟨q,rfl⟩; exact q.property,fun hp => ⟨⟨p,hp⟩,rfl⟩⟩
  embedding _ := Topology.IsEmbedding.subtypeVal
  smooth s := (h.level s).smooth
  immersion := h.immersion

theorem boundary (p : M) : (A).IsBoundaryPoint p ↔ t p ∈ J.ends := by
  let s : J := ⟨t p,h.values p⟩
  rw [h.slab.boundary,Set.mem_sdiff,and_iff_right (h.values p)]
  change s.val ∉ interior J.carrier ↔ s.val ∈ J.ends
  rw [J.interior_iff,J.ends_iff,not_and_or,not_not,not_not,J.mem_lowerEnd_iff,J.mem_upperEnd_iff]

theorem boundary_eq : (A).boundary M = t ⁻¹' ({a,b} : Set ℝ) := by
  ext p
  change (A).IsBoundaryPoint p ↔ t p ∈ ({a,b} : Set ℝ)
  rw [h.slab.boundary,h.interval,interior_Icc,Set.mem_sdiff,mem_Icc,mem_Ioo,mem_insert_iff,
    mem_singleton_iff]
  have := h.lt
  grind

end Curvature.MaximalSlab
