import Curvature.Optical.Massive.EnergySpace.Slices

/-!
# The real Bochner spatial domain

For `st:fm110-2:energy-space`, apply the graph inverse to the
jointly measurable value and derivative on almost every slice.
The exact square identity also proves the required integrability.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab openSlab)
open Sharp.Euclidean (SliceGradient)
open Sobolev (L2Class Hs Gradient axis HasWeakDeriv HasWeakGradient Complexified
  embedGradientL2 embedL2)
open Fourier.ProductL2 (slice slice_square)

variable {s : ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {v : ℝ × X → V} {g : ℝ × X → Gradient 2 V}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem gradient_continuous : Continuous (embedGradientL2 (d := 2) (E := V)) := by
  let L : Gradient 2 V →L[ℝ] Gradient 2 (Complexified V) := LinearMap.toContinuousLinearMap {
    toFun := Sobolev.embedGradient
    map_add' u w := PiLp.ext fun i => map_add Sobolev.Complexified.embed (u i) (w i)
    map_smul' c u := PiLp.ext fun i => map_smul Sobolev.Complexified.embed c (u i) }
  have he : embedGradientL2 = L.compLpL 2 volume := funext fun G =>
    Lp.ext ((Sobolev.memLp_embedGradient G).coeFn_toLp.trans (L.coeFn_compLpL G).symm)
  rw [he]
  exact (L.compLpL 2 volume).continuous

theorem slice_graph (hv : MemLp v 2 (slab s)) (hg : SliceGradient s v g) :
    ∀ᵐ t ∂time s, HasWeakGradient ⊤ (slice volume v t) (slice volume g t) := by
  filter_upwards [hg.weak,slice_ae hv,slice_ae hg.mem] with t hw he hd
  exact ⟨hw.1.congr (ae_restrict_of_ae he.symm),fun i =>
    (hw.2 i).congr (ae_restrict_of_ae he.symm) (ae_restrict_of_ae
      (hd.symm.mono fun _ hx => congrArg (fun z : Gradient 2 V => z i) hx))⟩

theorem slice_inverse (hv : MemLp v 2 (slab s)) (hg : SliceGradient s v g) :
    ∃ U : ℝ → Hs.realSpace 1 2 V, AEStronglyMeasurable U (time s) ∧
      (fun t => Hs.realPhysical zero_le_one (U t)) =ᵐ[time s] slice volume v := by
  letI : CompleteSpace (Complexified V) := FiniteDimensional.complete ℂ _
  let Y : ℝ → Sharp.SlabGraph.Pair (Complexified V) :=
    fun t => (embedL2 (slice volume v t),embedGradientL2 (slice volume g t))
  have hm : AEStronglyMeasurable Y (time s) :=
    (embedL2.continuous.comp_aestronglyMeasurable (Planar.mem_time_slices hv).1.1).prodMk
      (gradient_continuous.comp_aestronglyMeasurable (Planar.mem_time_slices hg.mem).1.1)
  have he : ∀ᵐ t ∂time s, Y t ∈ Sharp.SlabGraph.graph (Complexified V) :=
    (slice_graph hv hg).mono fun _ ht => ht.embed
  obtain ⟨Z,hZ,hz⟩ := Sharp.Subspace.measurable _ hm he
  let U := Sharp.SlabGraph.inverse ∘ Z
  have ha : ∀ᵐ t ∂time s, Hs.physical zero_le_one (U t) = embedL2 (slice volume v t) := by
    filter_upwards [hz] with t ht
    rw [show U t = Sharp.SlabGraph.inverse (Z t) from rfl,Sharp.SlabGraph.physical_inverse,ht]
  have hr : ∀ᵐ t ∂time s, U t ∈ Hs.realSpace 1 2 V :=
    ha.mono fun _ ht => Sharp.RealEnergy.real_of_physical zero_le_one ht
  obtain ⟨w,hw,hh⟩ := Sharp.Subspace.measurable _
    (Sharp.SlabGraph.inverse.continuous.comp_aestronglyMeasurable hZ) hr
  refine ⟨w,hw,?_⟩
  filter_upwards [ha,hh] with t ht hx
  apply Sobolev.embedL2_injective
  rw [Hs.embedL2_realPhysical,hx]
  exact ht

theorem slice_identity (hv : MemLp v 2 (slab s)) (hg : SliceGradient s v g)
    {U : ℝ → Hs.realSpace 1 2 V}
    (hu : (fun t => Hs.realPhysical zero_le_one (U t)) =ᵐ[time s] slice volume v) :
    eLpNorm U 2 (time s) ^ 2 = eLpNorm v 2 (slab s) ^ 2 + eLpNorm g 2 (slab s) ^ 2 := by
  obtain ⟨hm,hv'⟩ := Planar.mem_time_slices hv
  rw [← hv',← (Planar.mem_time_slices hg.mem).2,slice_square,slice_square,slice_square,
    ← lintegral_add_left' (hm.1.enorm.pow_const (2:ℕ))]
  refine lintegral_congr_ae ?_
  filter_upwards [slice_graph hv hg,hu] with t hw ht
  change Hs.realPhysical zero_le_one (U t) = slice volume v t at ht
  rw [← ht] at hw ⊢
  simp only [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),Hs.real_norm_one_sq hw,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]

theorem spatial_of_gradient (hv : MemLp v 2 (slab s)) (hg : SliceGradient s v g) :
    ∃ U : ℝ → Hs.realSpace 1 2 V, Spatial s v U := by
  obtain ⟨U,hm,hu⟩ := slice_inverse hv hg
  have hh : eLpNorm U 2 (time s) ^ 2 < ⊤ := by
    rw [slice_identity hv hg hu]
    have := hv.2
    have := hg.mem.2
    finiteness
  refine ⟨U,⟨hm,(ENNReal.pow_lt_top_iff.mp hh).resolve_right (by decide)⟩,?_⟩
  filter_upwards [hu,slice_ae hv] with t ht he
  rw [show Hs.realPhysical zero_le_one (U t) = slice volume v t from ht]
  exact he

theorem spatial_iff (hv : MemLp v 2 (slab s)) :
    (∃ U : ℝ → Hs.realSpace 1 2 V, Spatial s v U) ↔
      ∃ g : ℝ × X → Gradient 2 V, MemLp g 2 (slab s) ∧
        ∀ i, HasWeakDeriv volume (openSlab s) [(0,axis i)] v (fun z => g z i) := by
  constructor
  · rintro ⟨U,hU⟩
    obtain ⟨g,hg,_⟩ := hU.gradient
    exact ⟨g,hg.mem,(slice_iff hv hg.mem).mp hg⟩
  rintro ⟨g,hg,hw⟩
  exact spatial_of_gradient hv ((slice_iff hv hg).mpr hw)

end Curvature.Optical.Massive.EnergySpace
