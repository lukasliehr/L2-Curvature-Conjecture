import Curvature.Geometry.IsometricPullbacks.Distance
import Curvature.Introduction.Development.AtlasCut
import Curvature.Introduction.Development.Setting

/-!
# Leaves of two spacetimes with the same labels

For `st:fd198-1:attach-collar`. Two normal parametrizations with the same labels identify any two
full leaves by matching labels. If both induced forms agree in the labels, this diffeomorphism is
an isometry which preserves the second forms. Completeness, the trace and the limit of the lapse
pass from one leaf to the other.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal.Collar

open Harmonic (X)
open Temporal (Leaf Parametrization Space inclusion)

local notation "S₃" => 𝓘(ℝ,X)

variable {E H M E' H' M' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    [TopologicalSpace M'] [ChartedSpace H' M'] [TopologicalSpace N] [ChartedSpace X N]
    [IsManifold S₃ ∞ N] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {g : BilinearField I M} {f : BilinearField I' M'} {J K : Time.Domain}
    {t : M → ℝ} {u : M' → ℝ} {F : ℝ × N → M} {G : ℝ × N → M'}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S₃ ∞ (Leaf J t s)]
    [∀ s : K, ChartedSpace X (Leaf K u s)] [∀ s : K, IsManifold S₃ ∞ (Leaf K u s)]
    (h : Space I g J t) (P : Parametrization I g J t F)
    (k : Space I' f K u) (Q : Parametrization I' f K u G)

/-- The identification of two full leaves by their labels. -/
def leafMap (v : K) (r : J) : Leaf K u v ≃ₘ^∞⟮S₃,S₃⟯ Leaf J t r :=
  (Q.diffeo k v).symm.trans (P.diffeo h r)

theorem leafMap_map (v : K) (r : J) (x : N) : leafMap h P k Q v r (Q.map v x) = P.map r x :=
  congrArg (P.diffeo h r) ((Q.diffeo k v).symm_apply_apply x)

theorem leafMap_val (v : K) (r : J) (p : Leaf K u v) :
    (leafMap h P k Q v r p).val = F (r.val,Q.label p.val) :=
  congrArg (fun x => F (r.val,x)) (Q.diffeo_symm_apply k v p)

variable {h P k Q} {v : K} {r : J}

theorem leafMap_metric (hm : Q.metric v.val = P.metric r.val) :
    inducedField S₃ S₃ (leafMap h P k Q v r) (inducedField S₃ I (inclusion J t r) g) =
      inducedField S₃ I' (inclusion K u v) f := by
  apply IsometricPullback.induced_injective (Q.diffeo k v)
  rw [IsometricPullback.induced_comp (Q.diffeo k v).contMDiff
    (leafMap h P k Q v r).contMDiff,
    show leafMap h P k Q v r ∘ Q.diffeo k v = P.map r from funext (leafMap_map h P k Q v r)]
  exact (P.metric_pullback h r).symm.trans (hm.symm.trans (Q.metric_pullback k v))

variable [IsManifold I ∞ M] [IsManifold I' ∞ M']

theorem leafMap_second (hs : Q.second k v.val = P.second h r.val) :
    inducedField S₃ S₃ (leafMap h P k Q v r) (h.spacelike r).k = (k.spacelike v).k := by
  apply IsometricPullback.induced_injective (Q.diffeo k v)
  rw [IsometricPullback.induced_comp (Q.diffeo k v).contMDiff
    (leafMap h P k Q v r).contMDiff,
    show leafMap h P k Q v r ∘ Q.diffeo k v = P.map r from funext (leafMap_map h P k Q v r)]
  exact (P.second_pullback h r).symm.trans (hs.symm.trans (Q.second_pullback k v))

theorem leafMap_complete (hm : Q.metric v.val = P.metric r.val)
    (hc : (h.slab.slice_metric r).LengthComplete) : (k.slab.slice_metric v).LengthComplete :=
  (IsometricPullback.complete_iff (leafMap h P k Q v r) (k.slab.slice_metric v)
    (h.slab.slice_metric r) (leafMap_metric hm)).mpr hc

theorem leafMap_trace (hm : Q.metric v.val = P.metric r.val)
    (hs : Q.second k v.val = P.second h r.val)
    (ht : ∀ p, Initial.trace (h.slab.slice_metric r) (h.spacelike r).k p = 0) (p : Leaf K u v) :
    Initial.trace (k.slab.slice_metric v) (k.spacelike v).k p = 0 :=
  (Initial.trace_pullback (leafMap h P k Q v r) _ _ (leafMap_metric hm).symm
    (leafMap_second hs).symm p).trans (ht _)

omit [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
variable (h P k Q) in
include h P k Q in
theorem leafMap_lapse (hl : ∀ x, lapse I' f u (G (v.val,x)) = lapse I g t (F (r.val,x)))
    (ha : ∀ ε : ℝ, 0 < ε → ∃ B : Set (Leaf J t r), IsCompact B ∧
      ∀ p : Leaf J t r, p ∉ B → |lapse I g t p.val - 1| < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ B : Set (Leaf K u v), IsCompact B ∧
      ∀ p : Leaf K u v, p ∉ B → |lapse I' f u p.val - 1| < ε := by
  intro ε hε
  obtain ⟨B,hB,hout⟩ := ha ε hε
  refine ⟨leafMap h P k Q v r ⁻¹' B,
    (leafMap h P k Q v r).toHomeomorph.isCompact_preimage.mpr hB,fun p hp => ?_⟩
  obtain ⟨x,rfl⟩ := (Q.bijective v).surjective p
  have h₁ := hout _ hp
  rw [leafMap_map] at h₁
  change |lapse I' f u (G (v.val,x)) - 1| < ε
  rw [hl]
  exact h₁

end Curvature.Terminal.Collar
