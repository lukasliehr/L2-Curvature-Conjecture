import Curvature.Introduction.Development.AtlasCut.Map

/-!
# Restriction of the spacetime exterior homeomorphism

Step 4 of `st:main:restriction`. On the new open time window the map
into the old product is the composition of embeddings. Its image is
the full restricted product by the clock identity and the lift from
each retained leaf.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal.Space.CutMap
open Harmonic (X)
open Weighted (exterior vol)

local notation "S" => 𝓘(ℝ,X)
variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [IsManifold I ∞ M] [IsManifold I' ∞ N]
    {g : BilinearField I M} {f : BilinearField I' N} {J K : Time.Domain}
    {t : M → ℝ} {u : N → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : K, ChartedSpace X (Leaf K u s)] [∀ s : K, IsManifold S ∞ (Leaf K u s)]

variable {h : Space I g J t} {k : Space I' f K u} (C : h.CutMap k)

variable {U : Set J}

def windowIndex (s : C.index ⁻¹' U) : U := ⟨C.index s.val,s.property⟩

theorem window_embedding : Topology.IsEmbedding (C.windowIndex (U := U)) :=
  Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    (C.index_embedding.comp Topology.IsEmbedding.subtypeVal)

variable (R : h.EndRegion U)

private def oldPoint (p : ↥((k.time ⁻¹' (C.index ⁻¹' U)) \ (C.map ⁻¹' R.core))) :
    ↥((h.time ⁻¹' U) \ R.core) :=
  ⟨C.map p.val,show h.time (C.map p.val) ∈ U by rw [C.clock]; exact p.property.1,
    p.property.2⟩

private def exteriorMap (p : ↥((k.time ⁻¹' (C.index ⁻¹' U)) \ (C.map ⁻¹' R.core))) :
    (C.index ⁻¹' U) × exterior 1 :=
  (⟨k.time p.val,p.property.1⟩,R.phi (C.oldPoint R p))

private theorem exterior_embedding : Topology.IsEmbedding (C.exteriorMap R) := by
  have he : Topology.IsEmbedding (C.oldPoint R) :=
    Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
      (C.embedding.comp Topology.IsEmbedding.subtypeVal)
  have he' : Topology.IsEmbedding
      (Prod.map (C.windowIndex (U := U)) (id : exterior 1 → exterior 1)) :=
    C.window_embedding.prodMap Topology.IsEmbedding.id
  apply he'.of_comp_iff.mp
  have hh : Prod.map C.windowIndex id ∘ C.exteriorMap R = R.homeo ∘ C.oldPoint R := by
    funext p
    exact Prod.ext (Subtype.ext
      ((C.clock p.val).symm.trans (R.clock (C.oldPoint R p)).symm)) rfl
  rw [hh]
  exact R.homeo.isEmbedding.comp he

private theorem exterior_onto : Function.Surjective (C.exteriorMap R) := by
  rintro ⟨s,x⟩
  let p := R.homeo.symm (C.windowIndex s,x)
  obtain ⟨q,hq,ht⟩ := C.lift (s := s.val) (p := p.val) (R.time_symm (C.windowIndex s) x)
  have hm : q ∈ (k.time ⁻¹' (C.index ⁻¹' U)) \ (C.map ⁻¹' R.core) :=
    ⟨show k.time q ∈ C.index ⁻¹' U from ht.symm ▸ s.property,
      show C.map q ∉ R.core from hq.symm ▸ p.property.2⟩
  have he : C.oldPoint R ⟨q,hm⟩ = p := Subtype.ext hq
  refine ⟨⟨q,hm⟩,Prod.ext (Subtype.ext ht) ?_⟩
  change (R.homeo (C.oldPoint R ⟨q,hm⟩)).2 = x
  rw [he,show p = R.homeo.symm (C.windowIndex s,x) from rfl,R.homeo.apply_symm_apply]

def region (hn : (C.index ⁻¹' U).Nonempty) : k.EndRegion (C.index ⁻¹' U) where
  nonempty := hn
  interval := R.interval.preimage_mono C.index_mono.monotone
  core := C.map ⁻¹' R.core
  within := by
    intro q hq
    change C.index (k.time q) ∈ U
    rw [← C.clock]
    exact R.within hq
  closed := by
    let j : (k.time ⁻¹' (C.index ⁻¹' U)) → (h.time ⁻¹' U) :=
      fun q => ⟨C.map q.val,show h.time (C.map q.val) ∈ U by rw [C.clock]; exact q.property⟩
    have hc : Continuous j := (C.embedding.continuous.comp continuous_subtype_val).subtype_mk _
    exact R.closed.preimage hc
  compact B hb ho hc := by
    rw [C.embedding.isCompact_iff,C.image_core]
    exact R.compact _ (image_subset_iff.mpr hb) (C.image_interval ho)
      (hc.image C.index_embedding.continuous)
  homeo := (C.exterior_embedding R).toHomeomorphOfSurjective (C.exterior_onto R)
  clock _ := rfl

theorem region_inverse (hn : (C.index ⁻¹' U).Nonempty) (s : C.index ⁻¹' U) (x : exterior 1) :
    C.map ((C.region R hn).homeo.symm (s,x)).val =
      (R.homeo.symm (C.windowIndex s,x)).val := by
  let q := (C.region R hn).homeo.symm (s,x)
  have he : C.exteriorMap R q = (s,x) := (C.region R hn).homeo.apply_symm_apply _
  have hp : R.homeo (C.oldPoint R q) = Prod.map C.windowIndex id (C.exteriorMap R q) :=
    Prod.ext (Subtype.ext ((R.clock _).trans (C.clock q.val))) rfl
  rw [he] at hp
  exact congrArg Subtype.val
    (R.homeo.injective (hp.trans (R.homeo.apply_symm_apply (C.windowIndex s,x)).symm))

theorem leaf_core (hn : (C.index ⁻¹' U).Nonempty) (s : C.index ⁻¹' U) :
    (C.region R hn).leafCore s = C.leaf s.val ⁻¹' (R.leafCore (C.windowIndex s)) := by
  ext p
  change C.map p.val ∈ R.core ↔ (C.leaf s.val p).val ∈ R.core
  rw [C.leaf_val]

theorem compatible (hn : (C.index ⁻¹' U).Nonempty) (s : C.index ⁻¹' U)
    (p : (C.region R hn).leafDomain s) (r : R.leafDomain (C.windowIndex s))
    (hr : r.val = C.leaf s.val p.val) :
    R.phi (R.lift _ r) = (C.region R hn).phi ((C.region R hn).lift s p) := by
  apply congrArg R.phi
  exact Subtype.ext ((congrArg Subtype.val hr).trans (C.leaf_val _ _))

end Curvature.Temporal.Space.CutMap
