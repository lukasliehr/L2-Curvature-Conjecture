import Curvature.Introduction.Development.AtlasCut
import Curvature.Introduction.Development.Setting
import Curvature.Geometry.IsometricPullbacks.Distance

/-!
# Assembly of a translated labelled development

For `st:main:restriction`, transfer both initial tensors through the
leaf diffeomorphism and apply the smooth normal product theorem on the
new spacetime. Uniqueness of the trajectories identifies the resulting
product with the old one in the translated time and the prescribed labels.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal.Space.CutMap
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [IsManifold I ∞ M] [IsManifold I' ∞ N]
    {g : BilinearField I M} {f : BilinearField I' N} {t : M → ℝ} {u : N → ℝ}

section Compose
variable {J K L : Time.Domain} {v : N → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : K, ChartedSpace X (Leaf K u s)] [∀ s : K, IsManifold S ∞ (Leaf K u s)]
    [∀ s : L, ChartedSpace X (Leaf L v s)] [∀ s : L, IsManifold S ∞ (Leaf L v s)]
    {h : Space I g J t} {k : Space I' f K u} {l : Space I' f L v}

/-- Follow the ambient inclusion by a change of clock on the cut. -/
def trans (B : h.CutMap k) (C : k.CutMap l) : h.CutMap l where
  offset := B.offset + C.offset
  index := fun τ => B.index (C.index τ)
  index_val τ := by rw [B.index_val,C.index_val,add_assoc]
  map := B.map ∘ C.map
  embedding := B.embedding.comp C.embedding
  leaf τ := (C.leaf τ).trans (B.leaf (C.index τ))
  leaf_val τ p := (B.leaf_val _ _).trans (congrArg B.map (C.leaf_val τ p))
  metric τ := by
    change inducedField S S (B.leaf (C.index τ) ∘ C.leaf τ) _ = _
    rw [← IsometricPullback.induced_comp (C.leaf τ).contMDiff (B.leaf _).contMDiff,B.metric]
    exact C.metric τ
  second τ := by
    change inducedField S S (B.leaf (C.index τ) ∘ C.leaf τ) _ = _
    rw [← IsometricPullback.induced_comp (C.leaf τ).contMDiff (B.leaf _).contMDiff,B.second]
    exact C.second τ

end Compose

variable {J K : Time.Forward} [T2Space M] [SecondCountableTopology M]
    [T2Space N] [SecondCountableTopology N]
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    [∀ s : K, ChartedSpace X (Leaf K.toDomain u s)]
    [∀ s : K, IsManifold S ∞ (Leaf K.toDomain u s)]
    {D D' : MaximalData} {ι : D.M → M} {F : ℝ × D.M → M}
    (d : Development D I J g t ι F) {k : Space I' f K.toDomain u}
    (C : d.space.CutMap k)

theorem develop
    (hk : SmoothScalar I' u)
    (hv : k.slab.metric.toSmoothMetric.Vacuum)
    (hc : ∀ τ ∈ K.carrier, Causal.Cauchy I' f (normal I' f u) (I'.boundary N) u τ)
    (hn : ∀ p : N, lapse I' f u p = lapse I g t (C.map p))
    (ho : ∀ x : D.M, ∃ γ, Orbit I' f u K.carrier γ ∧
      ∀ τ : K, C.map (γ τ.val) = F ((C.index τ).val,x))
    {s : J} (hs : C.index ⟨0,K.zero⟩ = s)
    (e : D'.M ≃ₘ^∞⟮S,S⟯ Leaf J.toDomain t s)
    (hg : inducedField S S e (inducedField S I (inclusion J.toDomain t s) g) = D'.g)
    (hb : inducedField S S e (d.space.spacelike s).k = D'.k) :
    ∃ (ι' : D'.M → N) (G : ℝ × D'.M → N) (d' : Development D' I' K f u ι' G),
      d'.Smooth ∧ ProductConclusion I' f K.toDomain u ⟨0,K.zero⟩ ι' G ∧
      (∀ y, C.map (ι' y) = (e y).val) ∧
      (∀ (τ : K) y, C.map (G (τ.val,y)) = F ((C.index τ).val,(d.slice s).symm (e y))) ∧
      (∀ p : N, d'.product.homeo.symm p =
        (k.time p,(e.trans (d.slice s).symm).symm (d.product.label (C.map p)))) ∧
      (d.Admissible → d'.Admissible) := by
  subst s
  let z : K := ⟨0,K.zero⟩
  let e' := e.trans (C.leaf z).symm
  have he : C.leaf z ∘ e' = e := funext fun y => (C.leaf z).apply_symm_apply (e y)
  have he' (y) : C.map (e' y).val = (e y).val :=
    (C.leaf_val z (e' y)).symm.trans (congrArg Subtype.val (congrFun he y))
  let G := k.labelled hk hc e'
  have H := k.labelled_product hk hc e'
  let P := H.1
  have hP : P.map z = e' := funext fun y => Subtype.ext (H.2.2.1 y)
  have d' : Development D' I' K f u (fun y => (e' y).val) G := by
    refine ⟨k,hv,k.boundary_eq,hc,fun τ => ?_,fun τ p => ?_,?_,P,H.2.2.1,?_,?_⟩
    · exact (IsometricPullback.complete_iff (C.leaf τ) (k.slab.slice_metric τ)
        (d.space.slab.slice_metric _) (C.metric τ)).mpr (d.complete _)
    · exact (Initial.trace_pullback (C.leaf τ) _ _ (C.metric τ).symm (C.second τ).symm p).trans
        (d.maximal _ _)
    · intro τ ε hε
      obtain ⟨B,hB,hout⟩ := d.asymptotic (C.index τ) ε hε
      refine ⟨C.leaf τ ⁻¹' B,(C.leaf τ).toHomeomorph.isCompact_preimage.mpr hB,fun p hp => ?_⟩
      rw [hn,← C.leaf_val τ p]
      exact hout _ hp
    · refine (P.metric_pullback k z).trans ?_
      rw [hP,← C.metric,IsometricPullback.induced_comp e'.contMDiff (C.leaf z).contMDiff,he]
      exact hg
    · refine (P.second_pullback k z).trans ?_
      rw [hP,← C.second,IsometricPullback.induced_comp e'.contMDiff (C.leaf z).contMDiff,he]
      exact hb
  let L := e.trans (d.slice (C.index z)).symm
  have hG (τ : K) (y : D'.M) : C.map (G (τ.val,y)) = F ((C.index τ).val,L y) := by
    obtain ⟨γ,hγ,hy⟩ := ho (L y)
    have h₀ : γ (u (e' y).val) = (e' y).val := by
      apply C.embedding.injective
      rw [show u (e' y).val = z.val from (e' y).property,hy,he']
      exact congrArg Subtype.val ((d.slice (C.index z)).apply_symm_apply (e y))
    exact (congrArg C.map (k.trajectory_unique hk hc hγ h₀ τ.property)).trans (hy τ)
  refine ⟨_,G,d',hk,H,he',hG,?_,fun hd => C.admissible hd⟩
  intro p
  refine Prod.ext (Subtype.ext (d'.product.fst_inverse p)) ?_
  obtain ⟨⟨τ,y⟩,rfl⟩ := d'.product.homeo.surjective p
  rw [d'.product.homeo.symm_apply_apply]
  change y = L.symm (d.product.label (C.map (G (τ.val,y))))
  rw [hG]
  exact ((congrArg L.symm (d.product.label_map (C.index τ) (L y))).trans
    (L.symm_apply_apply y)).symm

end Curvature.Temporal.Space.CutMap
