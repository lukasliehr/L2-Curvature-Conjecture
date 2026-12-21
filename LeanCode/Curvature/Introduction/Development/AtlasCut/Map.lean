import Curvature.Introduction.Development.AtlasCut.Chart

/-!
# Inclusion of a restricted spacetime with a possible clock translation

Step 4 of `st:main:restriction`. The time map is a translation followed
by inclusion. The actual leaf diffeomorphisms supply surjectivity onto
every retained fibre. No assumption is made at a missing time endpoint.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal.Space
open Harmonic (X)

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

/-- Data used to restrict end atlases. The two instances needed below
are the original time cut and the translation of its clock. -/
structure CutMap (h : Space I g J t) (k : Space I' f K u) where
  offset : ℝ
  index : K → J
  index_val : ∀ s, (index s).val = offset + s.val
  map : N → M
  embedding : Topology.IsEmbedding map
  leaf : ∀ s, Leaf K u s ≃ₘ^∞⟮S,S⟯ Leaf J t (index s)
  leaf_val : ∀ s p, (leaf s p).val = map p.val
  metric : ∀ s, inducedField S S (leaf s) (inducedField S I (inclusion J t (index s)) g) =
    inducedField S I' (inclusion K u s) f
  second : ∀ s, inducedField S S (leaf s) (h.spacelike (index s)).k = (k.spacelike s).k

namespace CutMap

variable {h : Space I g J t} {k : Space I' f K u} (C : h.CutMap k)

theorem index_embedding : Topology.IsEmbedding C.index := by
  apply Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
  rw [show Subtype.val ∘ C.index =
    (Homeomorph.addLeft C.offset) ∘ (Subtype.val : K → ℝ) from funext C.index_val]
  exact (Homeomorph.addLeft _).isEmbedding.comp Topology.IsEmbedding.subtypeVal

theorem index_mono : StrictMono C.index := by
  intro x y hxy
  change (C.index x).val < (C.index y).val
  rw [C.index_val,C.index_val]
  exact add_lt_add_right (show x.val < y.val from hxy) _

theorem image_interval {B : Set K} (hb : B.OrdConnected) :
    (C.index '' B).OrdConnected := by
  constructor
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ z ⟨hz,hz'⟩
  change (C.index x).val ≤ z.val at hz
  change z.val ≤ (C.index y).val at hz'
  rw [C.index_val] at hz hz'
  have hm : z.val - C.offset ∈ Icc x.val y.val := ⟨by linarith, by linarith⟩
  let r : K := ⟨z.val - C.offset,K.connected.out x.property y.property hm⟩
  refine ⟨r,hb.out hx hy hm,Subtype.ext ?_⟩
  rw [C.index_val]
  exact add_sub_cancel _ _

theorem clock (p : N) : h.time (C.map p) = C.index (k.time p) := by
  let q : Leaf K u (k.time p) := ⟨p,rfl⟩
  have he : (C.leaf (k.time p) q).val = C.map p := C.leaf_val _ q
  exact he ▸ h.time_leaf _ (C.leaf (k.time p) q)

theorem lift {s : K} {p : M} (hp : h.time p = C.index s) :
    ∃ q, C.map q = p ∧ k.time q = s := by
  let r : Leaf J t (C.index s) := ⟨p,congrArg Subtype.val hp⟩
  let q := (C.leaf s).symm r
  exact ⟨q.val,(C.leaf_val s q).symm.trans
    (congrArg Subtype.val ((C.leaf s).apply_symm_apply r)),k.time_leaf s q⟩

theorem image_core (D : Set M) (B : Set K) :
    C.map '' (C.map ⁻¹' D ∩ k.time ⁻¹' B) = D ∩ h.time ⁻¹' (C.index '' B) := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨hq.1,k.time q,hq.2,(C.clock q).symm⟩
  · rintro ⟨hp,s,hs,he⟩
    obtain ⟨q,hq,ht⟩ := C.lift he.symm
    exact ⟨q,⟨show C.map q ∈ D from hq.symm ▸ hp,show k.time q ∈ B from ht.symm ▸ hs⟩,hq⟩

end CutMap
end Curvature.Temporal.Space
