import Curvature.Geometry.Temporal.Basic
import Curvature.Introduction.End.Chart

/-!
# A common exterior chart over a time interval

Definition 137.4 (`st:main:admissible`). The time interval may be a
singleton. Relative closedness concerns the spacetime over that interval.
Compactness is tested on all compact subintervals, independently of any
spatial regularity or estimates.
-/

open Filter Set IsManifold Manifold TopologicalSpace
open scoped Manifold ContDiff Topology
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

/-- The clock with values in its time subtype. -/
def time (h : Space I g J t) (p : M) : J := ⟨t p,h.slab.values p⟩

theorem continuous_time (h : Space I g J t) : Continuous h.time :=
  h.slab.clock.continuous.subtype_mk _

theorem time_leaf (h : Space I g J t) (s : J) (p : Leaf J t s) : h.time p.val = s :=
  Subtype.ext p.property

/-- The topological fields of the end atlas, before choosing leaf charts. -/
structure EndRegion (h : Space I g J t) (U : Set J) where
  nonempty : U.Nonempty
  interval : U.OrdConnected
  core : Set M
  within : core ⊆ h.time ⁻¹' U
  closed : IsClosed ((Subtype.val : (h.time ⁻¹' U) → M) ⁻¹' core)
  compact : ∀ B : Set J, B ⊆ U → B.OrdConnected → IsCompact B → IsCompact (core ∩ h.time ⁻¹' B)
  homeo : ↥((h.time ⁻¹' U) \ core) ≃ₜ U × exterior 1
  clock : ∀ p, (homeo p).1.val = h.time p.val

variable {h : Space I g J t} {U : Set J}

namespace EndRegion

variable (R : h.EndRegion U)

def phi (p : ↥((h.time ⁻¹' U) \ R.core)) : exterior 1 := (R.homeo p).2

theorem continuous_phi : Continuous R.phi := R.homeo.continuous.snd

theorem time_symm (s : U) (x : exterior 1) :
    h.time (R.homeo.symm (s,x)).val = s.val := by
  rw [← R.clock,R.homeo.apply_symm_apply]

def leafCore (s : U) : Set (Leaf J t s.val) := inclusion J t s.val ⁻¹' R.core

theorem leafCore_closed (s : U) : IsClosed (R.leafCore s) := by
  let j : Leaf J t s.val → h.time ⁻¹' U :=
    fun p => ⟨p.val,show h.time p.val ∈ U from (h.time_leaf s.val p).symm ▸ s.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  exact R.closed.preimage hj

theorem leafCore_image (s : U) :
    inclusion J t s.val '' R.leafCore s = R.core ∩ h.time ⁻¹' {s.val} := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨hq,h.time_leaf s.val q⟩
  · rintro ⟨hp,he⟩
    exact ⟨⟨p,congrArg Subtype.val (show h.time p = s.val from he)⟩,hp,rfl⟩

theorem leafCore_compact (s : U) : IsCompact (R.leafCore s) := by
  rw [(h.slab.embedding s.val).isCompact_iff,R.leafCore_image]
  exact R.compact _ (singleton_subset_iff.mpr s.property) ordConnected_singleton isCompact_singleton

def leafDomain (s : U) : Opens (Leaf J t s.val) :=
  ⟨(R.leafCore s)ᶜ,(R.leafCore_closed s).isOpen_compl⟩

def lift (s : U) (p : R.leafDomain s) : ↥((h.time ⁻¹' U) \ R.core) :=
  ⟨p.val.val,show h.time p.val.val ∈ U from (h.time_leaf s.val p.val).symm ▸ s.property,
    p.property⟩

theorem homeo_lift (s : U) (p : R.leafDomain s) :
    R.homeo (R.lift s p) = (s,R.phi (R.lift s p)) :=
  Prod.ext (Subtype.ext ((R.clock _).trans (h.time_leaf s.val p.val))) rfl

end EndRegion

/-- The same ambient homeomorphism supplies the coordinates of every
smooth spatial chart. No time derivatives of these charts are assumed. -/
structure EndAtlas (h : Space I g J t) (U : Set J) extends h.EndRegion U where
  slice : ∀ s : U, EndChart (Leaf J t s.val)
  slice_core : ∀ s, (slice s).core = toEndRegion.leafCore s
  compatible : ∀ s (p : toEndRegion.leafDomain s),
    (slice s).chart p.val = (toEndRegion.phi (toEndRegion.lift s p)).val

namespace EndAtlas

variable [T2Space M] (A : h.EndAtlas U)

/-- Build the record from the open-subtype diffeomorphisms of Definition
137.4. The chosen total charts may take arbitrary values off their domains. -/
def ofDiffeos [∀ s : J, IsManifold S ∞ (Leaf J t s)] (R : h.EndRegion U)
    (e : ∀ s : U, R.leafDomain s ≃ₘ^∞⟮S,S⟯ (exterior 1))
    (he : ∀ s (p : R.leafDomain s), e s p = R.phi (R.lift s p)) : h.EndAtlas U := by
  choose c hc hχ _ using fun s : U => EndChart.of_diffeo (R.leafCore_compact s) (e s)
  exact ⟨R,c,hc,fun s p => (hχ s p).trans (congrArg Subtype.val (he s p))⟩

/-- The inverse chart with the open inclusion into the leaf applied. -/
def inverse (s : U) (x : exterior 1) : Leaf J t s.val :=
  ((A.slice s).diffeo.symm x).val

theorem inverse_smooth (s : U) : ContMDiff S S ∞ (A.inverse s) :=
  contMDiff_subtype_val.comp (A.slice s).diffeo.symm.contMDiff

theorem inverse_eq (s : U) (x : exterior 1) :
    A.inverse s x = (A.slice s).chart.symm x.val := rfl

theorem inverse_mem (s : U) (x : exterior 1) : A.inverse s x ∈ A.leafDomain s := by
  change _ ∈ (A.leafCore s)ᶜ
  rw [← A.slice_core]
  exact ((A.slice s).diffeo.symm x).property

theorem inverse_val (s : U) (x : exterior 1) :
    (A.inverse s x).val = (A.homeo.symm (s,x)).val := by
  let p : A.leafDomain s := ⟨A.inverse s x,A.inverse_mem s x⟩
  have hp : A.phi (A.lift s p) = x := Subtype.ext
    ((A.compatible s p).symm.trans ((A.slice s).chart.right_inv ((A.slice s).mem_target x)))
  have he : A.lift s p = A.homeo.symm (s,x) := by
    apply A.homeo.injective
    rw [A.homeo_lift,hp,A.homeo.apply_symm_apply]
  exact congrArg Subtype.val he

theorem ofDiffeos_inverse [∀ s : J, IsManifold S ∞ (Leaf J t s)] (R : h.EndRegion U)
    (e : ∀ s : U, R.leafDomain s ≃ₘ^∞⟮S,S⟯ (exterior 1))
    (he : ∀ s (p : R.leafDomain s), e s p = R.phi (R.lift s p)) (s : U) (x : exterior 1) :
    (ofDiffeos R e he).inverse s x = ((e s).symm x).val := by
  have H : R.homeo (R.lift s ((e s).symm x)) = (s,x) := by
    rw [R.homeo_lift,← he,(e s).apply_symm_apply]
  apply Subtype.ext
  rw [inverse_val]
  exact (congrArg Subtype.val
    (R.homeo.injective (H.trans (R.homeo.apply_symm_apply _).symm))).symm

theorem continuous_inverse : Continuous (fun z : U × exterior 1 => (A.inverse z.1 z.2).val) := by
  simp_rw [A.inverse_val,Prod.mk.eta]
  exact continuous_subtype_val.comp A.homeo.symm.continuous

end EndAtlas
end Curvature.Temporal.Space
