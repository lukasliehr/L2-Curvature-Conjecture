import Curvature.Registration.Physical
import Curvature.Einstein.Cap
import Curvature.Harmonic.RestrictedMetric

/-!
# The physical upper face in the compact cap comparison

For `st:fe001-1:graphs` use the physical slab in its four-dimensional
half-space atlas. The derivative of the clock is nonpositive on the
inward tangent cone at a maximum. Consequently the future normal
has strictly negative inward component in every boundary chart.
-/

open Filter Module Set IsManifold Manifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.SmallGraph

open Harmonic (X)
open Temporal (Leaf inclusion)
local notation "Target" => Einstein.X
open Einstein.Cap (Half Face)

local notation "S" => 𝓘(ℝ,X)
local notation "I" => (𝓡∂ 4)
local notation "D₄" => 𝓘(ℝ,Target)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace Half M]
    [TopologicalSpace N] [ChartedSpace X N]
    {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}
    [IsManifold I ∞ M] [IsManifold S ∞ N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {h : Physical I g J t F 0 T γ} {c : J}

theorem terminal_inward (hs : h.Smooth) {p a : M} (hp : t p = T)
    (ha : p ∈ (extChartAt I a).source) :
    0 < (-1:ℝ) * chartD I a p (normal I g t p) 0 := by
  rw [neg_one_mul,neg_pos]
  by_contra! hle
  obtain ⟨τ,D,hτ⟩ := hs.1.clock p a ha
  let y := extChartAt I a p
  let H := {z : Target | 0 ≤ z 0}
  have hm : y ∈ (extChartAt I a).target := (extChartAt I a).map_source ha
  rw [extChartAt_target] at hm
  have ho := ((chartAt Half a).open_target.preimage (I).continuous_symm)
  have he : IsLocalMaxOn τ H y := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm.1),
      mem_nhdsWithin_of_mem_nhds (hτ.isOpen.mem_nhds hτ.mem)] with z hz hu hd
    have hh : z ∈ (extChartAt I a).target := by
      rw [extChartAt_target,range_modelWithCornersEuclideanHalfSpace]
      exact ⟨hu,hz⟩
    obtain ⟨q,hq,rfl⟩ := (extChartAt I a).surjOn hh
    change τ (extChartAt I a q) ≤ τ (extChartAt I a p)
    rw [hτ.agrees q hq hd,hτ.agrees _ ha hτ.mem,hp]
    exact (h.interval.le (h.space.slab.values q)).2
  have hv : chartD I a p (normal I g t p) ∈ posTangentConeAt H y := by
    apply mem_posTangentConeAt_of_segment_subset
    have hy : 0 ≤ y 0 := (chartAt Half a p).property
    let L : Target →L[ℝ] ℝ := EuclideanSpace.proj 0
    exact (convex_halfSpace_ge L.toLinearMap.isLinear 0).segment_subset hy (add_nonneg hy hle)
  have hd := (hτ.smooth.contDiffAt (hτ.isOpen.mem_nhds hτ.mem)).differentiableAt (by simp)
  have hl := he.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt hv
  have ht := ((h.future_iff p _).mp (h.space.slab.normal_future p)).2
  rw [hτ.deriv ha hτ.mem] at ht
  exact hl.not_gt ht

theorem terminal_relative (h : Physical I g J t F 0 T γ) (ht : c.val = T)
    (U : Opens (Leaf J t c)) :
    IsOpen ((Subtype.val : (I).boundary M → M) ⁻¹'
      range (fun q : U => (q.val).val)) := by
  obtain ⟨V,hV,hv⟩ := isOpen_induced_iff.mp U.isOpen
  have he : (Subtype.val : (I).boundary M → M) ⁻¹' range (fun q : U => (q.val).val) =
      Subtype.val ⁻¹' (V ∩ t ⁻¹' Ioi 0) := by
    ext p
    constructor
    · rintro ⟨q,hq⟩
      change p.val ∈ V ∧ 0 < t p.val
      rw [← hq, q.val.property.trans ht]
      exact ⟨show q.val ∈ Subtype.val ⁻¹' V by rw [hv]; exact q.property,h.lt⟩
    · rintro ⟨hq,hp⟩
      have hh := ((h.boundary p.val).mp p.property).resolve_left (ne_of_gt hp)
      let q : Leaf J t c := ⟨p.val,hh.trans ht.symm⟩
      have hu : q ∈ (U : Set (Leaf J t c)) := by rw [← hv]; exact hq
      exact ⟨⟨q,hu⟩,rfl⟩
  rw [he]
  exact (hV.inter (isOpen_Ioi.preimage h.space.slab.clock.continuous)).preimage continuous_subtype_val

theorem terminal_deriv (h : Physical I g J t F 0 T γ) (U : Opens (Leaf J t c)) (q : U)
    (v : TangentSpace S q) :
    mfderiv S I (fun p : U => p.val.val) q v =
      mfderiv S I (inclusion J t c) q.val v := by
  have hh := mfderiv_comp q ((h.space.slab.smooth c).mdifferentiable (by simp) q.val)
    ((contMDiff_subtype_val («I» := S) (U := U) (n := ∞) q).mdifferentiableAt (by simp))
  rw [Harmonic.inclusion_derivative] at hh
  exact DFunLike.congr_fun hh v

def physicalFace (hs : h.Smooth) (hz : h.Vacuum) (ht : c.val = T)
    (U : Opens (Leaf J t c)) : Face U M (-1) where
  g := g
  j q := q.val.val
  T q := normal I g t q.val.val
  o := h.orientation
  sign := Or.inl rfl
  atlas := h.space.atlas
  metric := h.space.slab.metric
  vacuum := hz
  embedding := Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  smooth := (h.space.slab.smooth c).comp contMDiff_subtype_val
  positive q v hv := by
    rw [inducedField_apply,terminal_deriv h]
    exact (h.space.spacelike c).positive q.val v hv
  boundary q := (h.boundary _).mpr (Or.inr (q.val.property.trans ht))
  relative := terminal_relative h ht U
  unit q := h.space.slab.unit _
  normal q v := by
    rw [terminal_deriv h]
    exact (h.space.spacelike c).normal q.val v
  future q := h.space.slab.normal_future _
  inward q _ ha := terminal_inward hs (q.val.property.trans ht) ha

variable (hs : h.Smooth) (hz : h.Vacuum) (ht : c.val = T)
    (U : Opens (Leaf J t c))

theorem physicalFace_h (q : U) :
    (physicalFace hs hz ht U).h q = inducedField S I (inclusion J t c) g q.val := by
  ext v w
  change inducedField S I (fun p : U => p.val.val) g q v w = _
  rw [inducedField_apply,terminal_deriv h,terminal_deriv h]
  rfl

theorem terminal_along (h : Physical I g J t F 0 T γ) (q : U) (v : TangentSpace S q) :
    Hypersurface.derivativeAlong S I h.space.slab.metric.toSmoothMetric (fun p : U => p.val.val)
      (fun p => normal I g t p.val.val) q v =
    Hypersurface.derivativeAlong S I h.space.slab.metric.toSmoothMetric (inclusion J t c)
      (fun p => normal I g t p.val) q.val v := by
  let a := q.val.val
  let Y := fun p : Leaf J t c => chartD I a p.val (normal I g t p.val)
  have hy : MDifferentiableAt S D₄ Y q.val := by
    have hm : q.val ∈ inclusion J t c ⁻¹' (extChartAt I a).source :=
      mem_extChartAt_source a
    exact ((h.space.normal_smooth c a).contMDiffAt
      (((isOpen_extChartAt_source a).preimage (h.space.slab.smooth c).continuous).mem_nhds hm)
      ).mdifferentiableAt (by simp)
  have hd := mfderiv_comp q hy
    ((contMDiff_subtype_val («I» := S) (U := U) (n := ∞) q).mdifferentiableAt (by simp))
  rw [Harmonic.inclusion_derivative] at hd
  have hj : mfderiv S I (fun p : U => p.val.val) q = mfderiv S I (inclusion J t c) q.val :=
    ContinuousLinearMap.ext (terminal_deriv h U q)
  dsimp only [Hypersurface.derivativeAlong]
  erw [hd,hj]
  rfl

theorem physicalFace_k (q : U) :
    (physicalFace hs hz ht U).k q = h.second c q.val := by
  ext v w
  change Hypersurface.secondForm S I h.space.slab.metric.toSmoothMetric (fun p : U => p.val.val)
    (fun p => normal I g t p.val.val) q v w = _
  rw [Hypersurface.secondForm_apply,terminal_along U h,terminal_deriv h]
  exact ((h.space.spacelike c).k_apply q.val v w).symm

end Curvature.Registration.SmallGraph
