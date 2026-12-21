import Curvature.Introduction.Development
import Curvature.Einstein.Cap

/-!
# The initial face of a normalized development

For Step 2 of `st:fd217-1:registration`, use the original initial
labels on the entire lower boundary component. The future normal is
strictly inward in every boundary chart by the minimum property of
the clock and the strict positivity of its normal derivative.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Registration.CoreMatch

open Harmonic (X)
open Temporal (Leaf ambient)
open Einstein.Cap (Half Face)

local notation "S" => 𝓘(ℝ,X)
local notation "I" => (𝓡∂ 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Half M]
    [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

private theorem initial_inward (hd : d.Smooth) {p a : M} (hp : t p = 0)
    (ha : p ∈ (extChartAt I a).source) :
    0 < chartD I a p (normal I g t p) 0 := by
  by_contra! hle
  obtain ⟨τ,U,hτ⟩ := hd p a ha
  let y := extChartAt I a p
  let H := {z : Einstein.X | 0 ≤ z 0}
  have hm : y ∈ (extChartAt I a).target := (extChartAt I a).map_source ha
  rw [extChartAt_target] at hm
  have ho := (chartAt Half a).open_target.preimage (I).continuous_symm
  have he : IsLocalMinOn τ H y := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm.1),
      mem_nhdsWithin_of_mem_nhds (hτ.isOpen.mem_nhds hτ.mem)] with z hz hu hd
    have hh : z ∈ (extChartAt I a).target := by
      rw [extChartAt_target,range_modelWithCornersEuclideanHalfSpace]
      exact ⟨hu,hz⟩
    obtain ⟨q,hq,rfl⟩ := (extChartAt I a).surjOn hh
    change τ (extChartAt I a p) ≤ τ (extChartAt I a q)
    rw [hτ.agrees q hq hd,hτ.agrees _ ha hτ.mem,hp]
    exact J.nonneg (d.space.slab.values q)
  have hv : -chartD I a p (normal I g t p) ∈ posTangentConeAt H y := by
    apply mem_posTangentConeAt_of_segment_subset
    have hy : 0 ≤ y 0 := (chartAt Half a p).property
    let L : Einstein.X →L[ℝ] ℝ := EuclideanSpace.proj 0
    exact (convex_halfSpace_ge L.toLinearMap.isLinear 0).segment_subset hy
      (add_nonneg hy (neg_nonneg.mpr hle))
  have hdiff := (hτ.smooth.contDiffAt (hτ.isOpen.mem_nhds hτ.mem)).differentiableAt (by simp)
  have hl := he.hasFDerivWithinAt_nonneg hdiff.hasFDerivAt.hasFDerivWithinAt hv
  have ht := d.space.slab.normal_dt_pos p
  rw [hτ.deriv ha hτ.mem] at ht
  rw [map_neg] at hl
  exact (neg_nonneg.mp hl).not_gt ht

include d in
private theorem initial_relative :
    IsOpen ((Subtype.val : (I).boundary M → M) ⁻¹' range (ambient F 0)) := by
  obtain ⟨b,hb,hb₀⟩ := J.positive
  have he : (Subtype.val : (I).boundary M → M) ⁻¹' range (ambient F 0) =
      Subtype.val ⁻¹' (t ⁻¹' Iio b) := by
    have hi : ambient F 0 = ι := funext d.initial
    rw [hi,d.initial_embedding.2.2.2]
    ext p
    change t p.val = 0 ↔ t p.val < b
    constructor
    · intro hz
      rwa [hz]
    · intro hlt
      have hm := (J.ends_iff _).mp ((d.space.boundary p.val).mp p.property)
      rcases hm with hm|hm
      · exact le_antisymm (hm.2 J.zero) (J.nonneg hm.1)
      · exact (hlt.not_ge (hm.2 hb)).elim
  rw [he]
  exact (isOpen_Iio.preimage d.space.slab.clock.continuous).preimage continuous_subtype_val

/-- On the common label carrier both fundamental forms are exactly
the given tensors in the development record. -/
def face (hd : d.Smooth) : Face D.M M 1 where
  g := g
  j := ambient F 0
  T x := normal I g t (F (0,x))
  o := d.space.slab.orientation
  sign := Or.inr rfl
  atlas := d.space.atlas
  metric := d.space.slab.metric
  vacuum := d.vacuum
  embedding := d.product.leaf_embedding ⟨0,J.zero⟩
  smooth := d.product.smooth 0 J.zero
  positive x v hv := d.product.positive d.space ⟨0,J.zero⟩ x v hv
  boundary x := (d.space.boundary _).mpr (by
    rw [ambient,d.product.level _ J.zero,J.ends_iff]
    exact Or.inl ⟨J.zero,J.nonneg⟩)
  relative := initial_relative d
  unit x := d.space.slab.unit _
  normal x v := by
    let s : J := ⟨0,J.zero⟩
    change g (F (0,x)) _ (mfderiv S I (ambient F s) x v) = _
    rw [d.product.tangent d.space s x]
    exact (d.space.spacelike s).normal (d.product.map s x) _
  future x := d.space.slab.normal_future _
  inward x _ ha := by
    rw [one_mul]
    exact initial_inward d hd (d.product.level 0 J.zero x) ha

theorem face_metric (hd : d.Smooth) : (face d hd).h = D.g := d.initial_metric

theorem face_second (hd : d.Smooth) : (face d hd).k = D.k := d.initial_second

end Curvature.Registration.CoreMatch
