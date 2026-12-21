import Curvature.Geometry.MaximalSlab.Boundary
import Curvature.Geometry.TimeCut.Chart
import Curvature.Measure.Coarea.FoliationChart.Linear

/-!
# Flattening the full time fibres of a maximal slab

At an interior point use the smooth submersion theorem for the clock.
At a face retain the first coordinate in the half-space chart and
restrict its domain to exclude the other cap. The resulting charts
have smooth open extensions in both directions.

See `st:global-maximal:slab`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.MaximalSlab

open Harmonic (X)
open Temporal (Leaf inclusion FlatChart Model)
open TimeCut (pack)

local notation "A" => 𝓡∂ 4
local notation "R" => 𝓘(ℝ,ℝ)
local notation "S" => 𝓘(ℝ,X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M}
    {J : Time.Domain} {t : M → ℝ} {a b : ℝ} {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : MaximalSlab g J t a b o)
include h

private theorem from_extended {p : M} (f : OpenPartialHomeomorph E₄ Model)
    (hp : extChartAt A p p ∈ f.source) (hf : ContDiffOn ℝ ∞ f f.source)
    (hi : ContDiffOn ℝ ∞ f.symm f.target)
    (ht : ∀ y ∈ f.target, f.symm y ∈ (extChartAt A p).target ↔
      (t p ∈ J.ends → 0 ≤ y.1))
    (hl : ∀ q ∈ (extChartAt A p).source, extChartAt A p q ∈ f.source →
      (t q = t p ↔ (f (extChartAt A p q)).1 = 0)) :
    Nonempty (FlatChart A J t p) := by
  let α := extChartAt A p
  let e := α.trans f.toPartialEquiv
  have ha : ContinuousOn α α.source := continuousOn_extChartAt _
  have hb : ContinuousOn α.symm α.target := continuousOn_extChartAt_symm _
  have hm := mem_extChartAt_source (I := A) p
  refine ⟨⟨e,⟨hm,hp⟩,ha.isOpen_inter_preimage (isOpen_extChartAt_source _) f.open_source,
    hf.continuousOn.comp (ha.mono inter_subset_left) inter_subset_right,
    hb.comp (hi.continuousOn.mono inter_subset_left) inter_subset_right,
    f.target,f.open_target,?_,(hl p hm hp).mp rfl,fun _ hq => hl _ hq.1 hq.2,?_,?_⟩⟩
  · ext y
    exact and_congr_right (ht y)
  · intro q hq z hz
    obtain ⟨φ,W,H⟩ := h.atlas q z p hz hq.1
    refine ⟨f ∘ φ,W ∩ φ ⁻¹' f.source,
      H.smooth.continuousOn.isOpen_inter_preimage H.isOpen f.open_source,⟨H.mem,?_⟩,
      hf.comp (H.smooth.mono inter_subset_left) inter_subset_right,fun x hx hw => ?_⟩
    · rw [mem_preimage,H.agrees _ hz H.mem]
      exact hq.2
    · have he := H.agrees x hx hw.1
      refine ⟨⟨H.mapsTo _ hx hw.1,?_⟩,congrArg f he⟩
      change extChartAt A p x ∈ f.source
      rw [show extChartAt A p x = φ _ from he.symm]
      exact hw.2
  · intro q hq z hz
    obtain ⟨φ,W,H⟩ := h.atlas q p z hq.1 hz
    refine ⟨φ ∘ f.symm,f.target ∩ f.symm ⁻¹' W,
      hi.continuousOn.isOpen_inter_preimage f.open_target H.isOpen,⟨f.map_source hq.2,?_⟩,
      H.smooth.comp (hi.mono inter_subset_left) inter_subset_right,fun y hy hw => ?_⟩
    · change f.symm (f (α q)) ∈ W
      rw [f.left_inv (show α q ∈ f.source from hq.2)]
      exact H.mem
    · have hx : f.symm y ∈ α.target := hy.2
      have hw' : α (α.symm (f.symm y)) ∈ W := by rw [α.right_inv hx]; exact hw.2
      refine ⟨H.mapsTo _ (α.map_target hx) hw',?_⟩
      exact (congrArg φ (α.right_inv hx).symm).trans (H.agrees _ (α.map_target hx) hw')

private theorem interior_flat {p : M} (hp : (A).IsInteriorPoint p) :
    Nonempty (FlatChart A J t p) := by
  let α := extChartAt A p
  have hx := mem_extChartAt_source (I := A) p
  obtain ⟨τ,U,H⟩ := h.clock p p hx
  let F := fun y => τ y - t p
  let W := U ∩ interior α.target
  have ho : IsOpen W := H.isOpen.inter isOpen_interior
  have hm : α p ∈ W := ⟨H.mem,(A).isInteriorPoint_iff.mp hp⟩
  have hf : ContDiffOn ℝ ∞ F W := (H.smooth.mono inter_subset_left).sub contDiffOn_const
  have hd : Function.Surjective (fderiv ℝ F (α p)) := by
    have H₁ := h.metric.normalVelocity_clock (h.timelike p)
    rw [H.deriv hx H.mem,ContinuousLinearMap.comp_apply] at H₁
    have he := ((H.smooth.contDiffAt (H.isOpen.mem_nhds H.mem)).differentiableAt
      (by simp)).hasFDerivAt.sub_const (t p)
    intro r
    refine ⟨r • chartD A p p (normalVelocity A g t p),?_⟩
    rw [show fderiv ℝ F (α p) = _ from he.fderiv,map_smul,H₁,smul_eq_mul,mul_one]
  obtain ⟨ψ,hψ,hsub,h₁,h₂,he⟩ := Coarea.local_coordinates pack.symm ho hm hf hd
  let f := ψ.trans pack.symm.toHomeomorph.toOpenPartialHomeomorph
  have hn : t p ∉ J.ends := fun h' => ((A).isInteriorPoint_iff_not_isBoundaryPoint p).mp hp
    ((h.boundary p).mpr h')
  apply h.from_extended f ⟨hψ,trivial⟩
  · exact pack.symm.contDiff.comp_contDiffOn (h₁.mono fun _ hy => hy.1)
  · exact h₂.comp pack.contDiff.contDiffOn fun _ hy => hy.2
  · intro y hy
    exact iff_of_true (show ψ.symm (pack y) ∈ α.target from
      interior_subset (hsub (ψ.map_target hy.2)).2) (fun h' => (hn h').elim)
  · intro q hq hq'
    change _ ↔ (pack.symm (ψ (α q))).1 = _
    rw [he,show F (α q) = t q - t p by rw [show F (α q) = τ (α q) - t p from rfl,
      H.agrees _ hq (hsub hq'.1).1],sub_eq_zero]

private theorem face_flat {p : M} (hp : (A).IsBoundaryPoint p) :
    Nonempty (FlatChart A J t p) := by
  let α := extChartAt A p
  let B := (J.carrier \ interior J.carrier) \ {t p}
  have hx := mem_extChartAt_source (I := A) p
  have hh : t p ∈ Bᶜ := fun h' => h'.2 rfl
  have hb : IsOpen Bᶜ := (Coarea.TemporalSlab.finite_endpoints J).sdiff.isClosed.isOpen_compl
  have hc : Tendsto α.symm (𝓝[α.target] α p) (𝓝 p) := by
    have H := (continuousOn_extChartAt_symm (I := A) p) _ (mem_extChartAt_target p)
    change Tendsto α.symm _ (𝓝 (α.symm (α p))) at H
    rwa [α.left_inv hx] at H
  have hm : ∀ᶠ y in 𝓝[range A] α p, y ∈ α.target ∧ t (α.symm y) ∉ B := by
    rw [← nhdsWithin_eq_iff_eventuallyEq.mpr (extChartAt_target_eventuallyEq (I := A) (x := p))]
    exact (eventually_mem_nhdsWithin).and
      ((h.clock_smooth.continuous.continuousAt.tendsto.comp hc).eventually (hb.eventually_mem hh))
  obtain ⟨W,hW,ho,hpW⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hm)
  let f := pack.symm.toHomeomorph.toOpenPartialHomeomorph.restr W
  have hs : f.source = W := by
    change univ ∩ interior W = W
    rw [ho.interior_eq,univ_inter]
  have hw (y) (hy : y ∈ f.source) (hα : y ∈ range A) :
      y ∈ α.target ∧ t (α.symm y) ∉ B := hW (hs ▸ hy) hα
  apply h.from_extended f (hs.symm ▸ hpW) pack.symm.contDiff.contDiffOn pack.contDiff.contDiffOn
  · intro y hy
    rw [imp_iff_right ((h.boundary p).mp hp)]
    change pack y ∈ α.target ↔ 0 ≤ pack y 0
    rw [← show pack y ∈ range A ↔ 0 ≤ pack y 0 by simp [range_modelWithCornersEuclideanHalfSpace]]
    exact ⟨fun h' => extChartAt_target_subset_range p h',
      fun h' => (hw _ (f.map_target hy) h').1⟩
  · intro q hq hq'
    have hqB := (hw _ hq' (extChartAt_target_subset_range p (α.map_source hq))).2
    rw [α.left_inv hq] at hqB
    change t q = t p ↔ extChartAt A p q 0 = 0
    rw [← face_coordinate hq,h.slab.boundary]
    exact ⟨fun he => he.symm ▸ (h.slab.boundary p).mp hp,
      fun he => of_not_not fun hn => hqB ⟨he,hn⟩⟩

theorem flat_chart (p : M) : Nonempty (FlatChart A J t p) := by
  rcases (A).isInteriorPoint_or_isBoundaryPoint p with hp|hp
  · exact h.interior_flat hp
  · exact h.face_flat hp

end Curvature.MaximalSlab
