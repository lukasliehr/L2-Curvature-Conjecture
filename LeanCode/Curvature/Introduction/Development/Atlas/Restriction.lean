import Curvature.Introduction.Development.Atlas.Fields

/-!
# Restricting an end atlas to a smaller interval

Definition 137.4 (`st:main:admissible`). The spacetime remains fixed.
Compact subintervals, including singletons, retain the original slice
charts and the restricted continuous map of weighted classes.
-/

open Filter Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal.Space
open Harmonic (X)
open Weighted (exterior)

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)]
    {h : Space I g J t} {U V : Set J}

namespace EndRegion

variable (R : h.EndRegion U) (hv : V ⊆ U)

private def restrictHomeo :
    ↥((h.time ⁻¹' V) \ (R.core ∩ h.time ⁻¹' V)) ≃ₜ V × exterior 1 := by
  let D := (h.time ⁻¹' V) \ (R.core ∩ h.time ⁻¹' V)
  have he : D ⊆ (h.time ⁻¹' U) \ R.core :=
    fun _ hp => ⟨hv hp.1,fun hc => hp.2 ⟨hc,hp.1⟩⟩
  let f : D → V × exterior 1 :=
    fun p => (⟨h.time p.val,p.property.1⟩,R.phi (Set.inclusion he p))
  let a : V × exterior 1 → U × exterior 1 := fun z => (Set.inclusion hv z.1,z.2)
  have ha (z : V × exterior 1) : (R.homeo.symm (a z)).val ∈ D := by
    refine ⟨?_,fun hp => (R.homeo.symm (a z)).property.2 hp.1⟩
    change h.time (R.homeo.symm (Set.inclusion hv z.1,z.2)).val ∈ V
    rw [R.time_symm]
    exact z.1.property
  refine ⟨⟨f,fun z => ⟨_,ha z⟩,?_,?_⟩,?_,?_⟩
  · intro p
    have H : a (f p) = R.homeo (Set.inclusion he p) :=
      Prod.ext (Subtype.ext (R.clock (Set.inclusion he p)).symm) rfl
    apply Subtype.ext
    change (R.homeo.symm (a (f p))).val = _
    rw [H,R.homeo.symm_apply_apply]
  · intro z
    refine Prod.ext (Subtype.ext (R.time_symm (Set.inclusion hv z.1) z.2)) ?_
    change (R.homeo (R.homeo.symm (a z))).2 = _
    rw [R.homeo.apply_symm_apply]
  · exact ((h.continuous_time.comp continuous_subtype_val).subtype_mk _).prodMk
      (R.continuous_phi.comp (continuous_inclusion he))
  · have hc : Continuous a := ((continuous_inclusion hv).comp continuous_fst).prodMk continuous_snd
    exact (continuous_subtype_val.comp (R.homeo.symm.continuous.comp hc)).subtype_mk ha

def restrict (hn : V.Nonempty) (hi : V.OrdConnected) : h.EndRegion V where
  nonempty := hn
  interval := hi
  core := R.core ∩ h.time ⁻¹' V
  within := inter_subset_right
  closed := by
    have he : (Subtype.val : (h.time ⁻¹' V) → M) ⁻¹' (R.core ∩ h.time ⁻¹' V) =
        Set.inclusion (preimage_mono hv) ⁻¹'
          ((Subtype.val : (h.time ⁻¹' U) → M) ⁻¹' R.core) := by
      ext p
      exact ⟨fun hp => hp.1,fun hp => ⟨hp,p.property⟩⟩
    rw [he]
    exact R.closed.preimage (continuous_inclusion _)
  compact B hb ho hc := by
    rw [inter_assoc,inter_eq_self_of_subset_right (preimage_mono hb)]
    exact R.compact B (hb.trans hv) ho hc
  homeo := R.restrictHomeo hv
  clock _ := rfl

theorem leafCore_restrict (hn : V.Nonempty) (hi : V.OrdConnected) (s : V) :
    (R.restrict hv hn hi).leafCore s = R.leafCore (Set.inclusion hv s) := by
  ext p
  have hp : h.time p.val ∈ V := (h.time_leaf s.val p).symm ▸ s.property
  exact ⟨fun hq => hq.1,fun hq => ⟨hq,hp⟩⟩

end EndRegion

namespace EndAtlas

variable (A : h.EndAtlas U) (hv : V ⊆ U) (hn : V.Nonempty) (hi : V.OrdConnected)

def restrict : h.EndAtlas V where
  toEndRegion := A.toEndRegion.restrict hv hn hi
  slice s := A.slice (Set.inclusion hv s)
  slice_core s := (A.slice_core _).trans (A.leafCore_restrict hv hn hi s).symm
  compatible s p := by
    have hp : h.time p.val.val ∈ V := (h.time_leaf s.val p.val).symm ▸ s.property
    exact A.compatible (Set.inclusion hv s) ⟨p.val,fun hc => p.property ⟨hc,hp⟩⟩

theorem restrict_slice (s : V) :
    (A.restrict hv hn hi).slice s = A.slice (Set.inclusion hv s) := rfl

variable [IsManifold I ∞ M] [∀ s : J, IsManifold S ∞ (Leaf J t s)]

theorem WeightedContinuous.restrict {A : h.EndAtlas U} (w : A.WeightedContinuous)
    (hv : V ⊆ U) (hn : V.Nonempty) (hi : V.OrdConnected) :
    (A.restrict hv hn hi).WeightedContinuous :=
  ⟨fun s => w.metric (Set.inclusion hv s),fun s => w.second (Set.inclusion hv s),
    w.continuous.comp (continuous_inclusion hv)⟩

end EndAtlas
end Curvature.Temporal.Space
