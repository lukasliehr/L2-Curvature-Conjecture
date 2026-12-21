import Curvature.Registration.Physical.Basic

/-!
# Changes of the time coordinate of slope one or minus one

Use a homeomorphism of the real line carrying one interval onto the
other. The rules below apply uniformly to translating to a forward
clock and to reversing either included time face.

See `st:registration:slab`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion)
local notation "S" => 𝓘(ℝ,X)


/-- The slope is the same for the inverse coordinate. -/
structure Change (J K : Time.Domain) where
  e : ℝ ≃ₜ ℝ
  slope : ℝ
  sign : slope = 1 ∨ slope = -1
  mem : ∀ s, s ∈ J.carrier ↔ e s ∈ K.carrier
  smooth : ContDiff ℝ ∞ e
  derivative : ∀ s, HasDerivAt e slope s
  inverse : ∀ s, HasDerivAt e.symm slope s

namespace Change

variable {J K : Time.Domain} (c : Change J K)

def index : J ≃ₜ K := c.e.subtype c.mem

theorem mem_symm (s : ℝ) : c.e.symm s ∈ J.carrier ↔ s ∈ K.carrier := by
  rw [c.mem,c.e.apply_symm_apply]

theorem image : c.e '' J.carrier = K.carrier := by
  ext s
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact (c.mem u).mp hu
  · exact fun hs => ⟨c.e.symm s,(c.mem_symm s).mpr hs,c.e.apply_symm_apply _⟩

theorem interior_iff (s : ℝ) : c.e s ∈ interior K.carrier ↔ s ∈ interior J.carrier := by
  rw [← c.image,← c.e.image_interior]
  exact c.e.injective.mem_set_image

private theorem ends_iff {s : ℝ} (hs : s ∈ J.carrier) :
    s ∈ J.ends ↔ s ∉ interior J.carrier := by
  let r : J := ⟨s,hs⟩
  change r.val ∈ J.ends ↔ r.val ∉ interior J.carrier
  rw [J.interior_iff,J.ends_iff,not_and_or,not_not,not_not,
    J.mem_lowerEnd_iff,J.mem_upperEnd_iff]

theorem ends {s : ℝ} (hs : s ∈ J.carrier) : c.e s ∈ K.ends ↔ s ∈ J.ends := by
  rw [ends_iff ((c.mem _).mp hs),ends_iff hs,c.interior_iff]

def clock {M : Type*} (t : M → ℝ) (p : M) := c.e (t p)

def labels {M N : Type*} (F : ℝ × N → M) (z : ℝ × N) := F (c.e.symm z.1,z.2)

theorem predicate {M : Type*} (t : M → ℝ) (s : K) :
    (fun p => c.clock t p = s.val) = (fun p => t p = (c.index.symm s).val) := by
  funext p
  apply propext
  exact c.e.apply_eq_iff_eq_symm_apply

section Regularity

open Parameter
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {U : Set X}
    {f : ℝ × X → B}

theorem spatial_word (l : List (Fin 3)) :
    Parameter.spatial l (c.labels f) = c.labels (Parameter.spatial l f) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [spatial_cons,ih,spatial_cons]; rfl

theorem level {A : Set ℝ} (h : Level (c.e.symm '' A) U f) (hu : UniqueDiffOn ℝ A) :
    Level A U (c.labels f) := by
  have hh : Continuous (fun z : ℝ × X => (c.e.symm z.1,z.2)) :=
    (c.e.symm.continuous.comp continuous_fst).prodMk continuous_snd
  have hm : MapsTo (fun z : ℝ × X => (c.e.symm z.1,z.2)) (A ×ˢ U) ((c.e.symm '' A) ×ˢ U) :=
    fun _ hz => ⟨mem_image_of_mem _ hz.1,hz.2⟩
  have hd (s) (hs : s ∈ A) (z) (hz : z ∈ U) :
      HasDerivWithinAt (fun r => c.labels f (r,z))
        (c.slope • time (c.e.symm '' A) f (c.e.symm s,z)) A s :=
    (h.hasTime _ (mem_image_of_mem _ hs) _ hz).scomp s (c.inverse s).hasDerivWithinAt
      (fun _ hr => mem_image_of_mem _ hr)
  exact ⟨h.continuous.comp hh.continuousOn hm,
    fun i s hs z hz => h.hasSpace i _ (mem_image_of_mem _ hs) z hz,
    fun s hs z hz => (hd s hs z hz).differentiableWithinAt.hasDerivWithinAt,
    ((h.continuousTime.comp hh.continuousOn hm).const_smul c.slope).congr
      fun _ hz => (hd _ hz.1 _ hz.2).derivWithin (hu _ hz.1)⟩

theorem boxes {D D' : Set (ℝ × X)} (h : OnBoxes D f)
    (hD : MapsTo (fun z : ℝ × X => (c.e.symm z.1,z.2)) D' D) : OnBoxes D' (c.labels f) := by
  intro A U hA hn ho hs
  have hj : OrdConnected (c.e.symm '' A) :=
    (hA.isPreconnected.image _ c.e.symm.continuous.continuousOn).ordConnected
  have he : (interior (c.e.symm '' A)).Nonempty := by
    rw [← c.e.symm.image_interior]
    exact hn.image _
  have hh : (c.e.symm '' A) ×ˢ U ⊆ D := by
    rintro ⟨_,x⟩ ⟨⟨s,hs',rfl⟩,hx⟩
    exact hD (hs (show (s,x) ∈ A ×ˢ U from ⟨hs',hx⟩))
  refine ⟨hA,hn,ho,fun l => ?_⟩
  rw [c.spatial_word]
  exact c.level ((h _ U hj he ho hh).level l)
    (Time.uniqueDiff hA (hA.convex.nontrivial_iff_nonempty_interior.mpr hn))

end Regularity
end Change
end Curvature.Registration
