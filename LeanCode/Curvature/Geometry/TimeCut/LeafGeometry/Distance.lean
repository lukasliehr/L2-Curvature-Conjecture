import Curvature.Geometry.TimeCut.Leaf
import Curvature.Harmonic.SmallCarrier.Distance
import Curvature.Harmonic.CompactBalls

/-!
# Leaf distances and lapse under a time cut

For `st:main:development`, the level identification is an isometry for
the extended length distance. The sequence criterion for completeness
therefore transfers even before using connectedness. Compact exceptions
to lapse normalization pull back by the inverse leaf homeomorphism.
-/

open Filter Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.TimeCut.Structure
open Harmonic (X)
open Temporal (Leaf)

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,X)

private theorem edist_pull {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace X N] [IsManifold S ∞ M] [IsManifold S ∞ N]
    {f : BilinearField S N} {g : BilinearField S M} (e : Diffeomorph S S N M ∞)
    (hf : IsRiemannian S f) (hg : IsRiemannian S g)
    (he : f = inducedField S S e g) (p q : N) : hf.edist p q = hg.edist (e p) (e q) := by
  have he' : f = Harmonic.SmallCarrier.pull e g := by
    rw [he]
    funext x
    ext u v
    rfl
  subst f
  exact Harmonic.SmallCarrier.edist_eq e hg p q

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t : M → ℝ} {K J : Time.Domain}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] {g : BilinearField I M}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (C : Structure I t K) (h : Temporal.Space I g J t) (hK : K.carrier ⊆ J.carrier)

include h

theorem leaf_edist (s : K) (p q : Leaf K (restricted t K) s) :
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) hK
    letI := leafManifold (t := t) hK
    ((C.temporalSpace h hK).slab.slice_metric s).edist p q =
      (h.slab.slice_metric (K.inclusion hK s)).edist
        (leafDiffeomorph hK s p) (leafDiffeomorph hK s q) := by
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) hK
  letI := leafManifold (t := t) hK
  exact edist_pull (leafDiffeomorph hK s) _ _ (C.leaf_isometry h hK s) p q

theorem leaf_complete (s : K)
    (hc : (h.slab.slice_metric (K.inclusion hK s)).LengthComplete) :
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) hK
    letI := leafManifold (t := t) hK
    ((C.temporalSpace h hK).slab.slice_metric s).LengthComplete := by
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) hK
  letI := leafManifold (t := t) hK
  let e := leafHomeomorph (t := t) hK s
  intro u hu
  obtain ⟨p,hp⟩ := hc (e ∘ u) (by
    intro ε hε
    obtain ⟨n,hn⟩ := hu ε hε
    refine ⟨n,fun i hi j hj => ?_⟩
    exact (C.leaf_edist h hK s (u i) (u j)).symm.trans_lt (hn i hi j hj))
  exact ⟨e.symm p,(e.symm.continuous.continuousAt.tendsto.comp hp).congr'
    (Eventually.of_forall fun i => e.symm_apply_apply (u i))⟩

omit [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem leaf_lapse (s : K)
    (hn : ∀ ε : ℝ, 0 < ε → ∃ A : Set (Leaf J t (K.inclusion hK s)), IsCompact A ∧
      ∀ p : Leaf J t (K.inclusion hK s), p ∉ A → |Curvature.lapse I g t p.val - 1| < ε) :
    letI := C.charts
    ∀ ε : ℝ, 0 < ε → ∃ A : Set (Leaf K (restricted t K) s), IsCompact A ∧
      ∀ p : Leaf K (restricted t K) s, p ∉ A →
        |Curvature.lapse R (C.metric g) (restricted t K) p.val - 1| < ε := by
  letI := C.charts
  let e := leafHomeomorph (t := t) hK s
  intro ε hε
  obtain ⟨A,ha,hh⟩ := hn ε hε
  refine ⟨e.symm '' A,ha.image e.symm.continuous,fun p hp => ?_⟩
  have he : e p ∉ A := fun h' => hp ⟨e p,h',e.symm_apply_apply p⟩
  rw [show Curvature.lapse R (C.metric g) (restricted t K) p.val =
    Curvature.lapse I g t p.val.val from C.lapse h.slab.metric h.slab.clock p.val]
  exact hh (e p) he

end Curvature.TimeCut.Structure
