import Curvature.Optical.Bootstrap.Sharp.Comparison
import Curvature.Strategy.Provisional.Ordinary.PlanarFace

/-!
# Planar norms are independent of the comparison constant

For `st:fd152-4:bootstrap`. The parallel frame of a graph face gives a planar setting at `K_f`, the
sharp estimate one at a larger constant. Both have the same section metrics, the same connection and
the same frame on the closed cylinder. The energy `E_pl` and the block norms of the two settings
agree, since the comparison constant only enters the bounds which are recorded with the metrics.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Planar

open Heat (Profiles)
open Heat.Plane (Comparable)
open Heat.Parameter (Time Lists)
open Sharp (X slab openSlab)
open Sharp.Frame (Leaf ListSpace Slab SlabField)
open Sobolev (HasWeakDeriv)
open Bootstrap.SharpEstimate (read_heat)

variable {K K' T : ℝ} {a b r : ℕ}

open scoped Sharp.Frame.Leaf
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1200000

/-- The heat blocks of a list on a leaf only depend on the metric and the frame. -/
theorem leaf_blocks (L : Leaf K) (L' : Leaf K') (hg : L.P.g = L'.P.g) (he : L.e = L'.e)
    (p : Profiles) (v : Lists r) (j : ℕ) {u : L.Pivot r} {u' : L'.Pivot r}
    (hu : L.read r u = v) (hu' : L'.read r u' = v) :
    ‖L.read r (Sharp.Bands.heat L p j u)‖ₑ = ‖L'.read r (Sharp.Bands.heat L' p j u')‖ₑ :=
  congrArg (fun w => ‖w‖ₑ) ((read_heat L L' hg he p j hu).trans
    (read_heat L' L' rfl rfl p j hu').symm)

/-- The half-order size of a list on a leaf only depends on the metric and the frame. -/
theorem leaf_trace (L : Leaf K) (L' : Leaf K') (hg : L.P.g = L'.P.g) (he : L.e = L'.e) (s : ℝ)
    (v : Lists r) :
    (L.pair r).size s ((L.read r).symm v) = (L'.pair r).size s ((L'.read r).symm v) := by
  rcases L with ⟨⟨_,g,_,_,_⟩,e,_,_,_⟩
  rcases L' with ⟨⟨_,g',_,_,_⟩,e',_,_,_⟩
  change g = g' at hg
  change e = e' at he
  subst g' e'
  rfl

theorem gamma_congr (P : Comparable K) (P' : Comparable K') (h : P.g = P'.g) (x v : X) :
    Sharp.Frame.Spatial.gamma P x v = Sharp.Frame.Spatial.gamma P' x v := by
  rw [Sharp.Frame.Spatial.gamma,Sharp.Frame.Spatial.gamma,h]

theorem gradient_congr (P : Comparable K) (P' : Comparable K') (h : P.g = P'.g)
    (F : X → Tensor X a b) (x : X) :
    Sharp.Frame.spatialGradient P F x = Sharp.Frame.spatialGradient P' F x := by
  rcases P with ⟨_,g,_,_,_⟩
  rcases P' with ⟨_,g',_,_,_⟩
  change g = g' at h
  subst g'
  rfl

theorem direction_congr {Ω : TopologicalSpace.Opens (ℝ × X)} {w : ℝ × X} {Γ Γ' : ℝ × X → Mat}
    {F G : ℝ × X → Tensor X a b} (h : WeakDirection volume Ω w Γ F G)
    (he : ∀ z ∈ Ω, Γ z = Γ' z) : WeakDirection volume Ω w Γ' F G := fun i j =>
  (h i j).congr .rfl ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun z hz => by
    simp only [he z hz])

theorem slab_entries (S : Slab K T) (S' : Slab K' T) (he : ∀ t ∈ Icc 0 T, S.e t = S'.e t)
    (F : SlabField a b) {t : ℝ} (ht : t ∈ Icc 0 T) (x : X) :
    S.entries F (t,x) = S'.entries F (t,x) := by
  have h := congrFun (he t ht) x
  change Sharp.Frame.components (S.e t x) a b (F (t,x)) =
    Sharp.Frame.components (S'.e t x) a b (F (t,x))
  rw [h]

theorem slab_admissible (S : Slab K T) (S' : Slab K' T) (he : ∀ t ∈ Icc 0 T, S.e t = S'.e t)
    {F : SlabField a b} (h : Bands.Admissible S F) : Bands.Admissible S' F := by
  have h' := (Bands.admissible_iff S (F := F)).mp h
  refine (Bands.admissible_iff S' (F := F)).mpr ?_
  filter_upwards [h',ae_restrict_mem measurableSet_Icc] with t ht ht'
  have hx : (fun x => S.entries F (t,x)) = fun x => S'.entries F (t,x) :=
    funext fun x => slab_entries S S' he F ht' x
  rwa [hx] at ht

theorem slab_lists (S : Slab K T) (S' : Slab K' T) (he : ∀ t ∈ Icc 0 T, S.e t = S'.e t)
    (G : Sharp.Interface.Field T a b) (t : Time T) :
    Sharp.Interface.lists S'.leaves G t = Sharp.Interface.lists S.leaves G t := by
  have hl : Sharp.Interface.entries S'.leaves G = Sharp.Interface.entries S.leaves G := by
    funext z
    have h := congrFun (he z.1 z.1.2) z.2
    change Sharp.Frame.components (S'.e z.1 z.2) a b (G z) =
      Sharp.Frame.components (S.e z.1 z.2) a b (G z)
    rw [h]
  unfold Sharp.Interface.lists
  rw [hl]

theorem slab_dx (S : Slab K T) (S' : Slab K' T) (hg : ∀ t ∈ Icc 0 T, (S.P t).g = (S'.P t).g)
    (he : ∀ t ∈ Icc 0 T, S.e t = S'.e t) (p : Profiles) (F : SlabField a b) (j : ℕ) (t : Time T) :
    Bands.dx p (S.leaves t) (Bands.sample S F t) j =
      Bands.dx p (S'.leaves t) (Bands.sample S' F t) j := by
  have h₁ : (S.leaves t).read (a+b) (Bands.sample S F t) =
      Sharp.Interface.lists S.leaves (Bands.chosen T F) t := Sharp.Interface.read_input _ _ _
  have h₂ : (S'.leaves t).read (a+b) (Bands.sample S' F t) =
      Sharp.Interface.lists S.leaves (Bands.chosen T F) t :=
    (Sharp.Interface.read_input _ _ _).trans (slab_lists S S' he _ t)
  exact leaf_blocks (S.leaves t) (S'.leaves t) (hg t t.2) (he t t.2) p _ j h₁ h₂

/-- The block norms of a field agree on slabs with the same metrics and frames. -/
theorem blocks_congr (S : Slab K T) (S' : Slab K' T) (hg : ∀ t ∈ Icc 0 T, (S.P t).g = (S'.P t).g)
    (he : ∀ t ∈ Icc 0 T, S.e t = S'.e t) (p : Profiles) (F : SlabField a b) :
    Bands.P₂ p S F = Bands.P₂ p S' F := by
  by_cases h : Bands.Admissible S F
  · refine (Bands.Pq_eq p 2 S h).trans (Eq.trans ?_
      (Bands.Pq_eq p 2 S' (slab_admissible S S' he h)).symm)
    exact tsum_congr fun j => congrArg _ (funext fun t => slab_dx S S' hg he p F j t)
  · have h' : ¬Bands.Admissible S' F := fun hh =>
      h (slab_admissible S' S (fun t ht => (he t ht).symm) hh)
    exact (Bands.outside p 2 S h).1.trans (Bands.outside p 2 S' h').1.symm

namespace Geometry

/-- Two planar geometries with the same metrics, connection and frames on the closed cylinder. -/
structure Agrees (A : Geometry K T) (A' : Geometry K' T) : Prop where
  metric : ∀ t ∈ Icc 0 T, (A.P t).g = (A'.P t).g
  frame : ∀ t ∈ Icc 0 T, ∀ x, A.e t x = A'.e t x
  connection : EqOn A.B A'.B (strip T)

variable {A : Geometry K T} {A' : Geometry K' T}

theorem Agrees.symm (h : A.Agrees A') : A'.Agrees A :=
  ⟨fun t ht => (h.metric t ht).symm,fun t ht x => (h.frame t ht x).symm,h.connection.symm⟩

variable (h : A.Agrees A') {F : SlabField a b}
include h

theorem Agrees.entries_eq (F : SlabField a b) : EqOn (A.entries F) (A'.entries F) (strip T) :=
  fun z hz => congrArg (fun e => Sharp.Frame.components e a b (F z)) (h.frame z.1 hz.1 z.2)

theorem Agrees.entries_ae (F : SlabField a b) : A.entries F =ᵐ[slab T] A'.entries F := by
  rw [Sharp.slab_closed]
  exact (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono (h.entries_eq F)

theorem Agrees.two_eq (F : SlabField a b) : A.two F = A'.two F := by
  rw [Geometry.two_eq,Geometry.two_eq]
  exact eLpNorm_congr_ae (h.entries_ae F)

/-- Weak derivatives and finite norms agree. -/
def Agrees.bulk (u : A.Bulk F) : A'.Bulk F where
  dt := u.dt
  dx := u.dx
  time_weak := direction_congr u.time_weak fun z hz => by rw [h.connection (open_subset hz)]
  space_weak k := direction_congr (u.space_weak k) fun z hz =>
    gamma_congr _ _ (h.metric z.1 (open_subset hz).1) _ _
  value_mem := u.value_mem.ae_eq (h.entries_ae _)
  time_mem := u.time_mem.ae_eq (h.entries_ae _)
  space_mem := u.space_mem.ae_eq (h.entries_ae _)

theorem Agrees.bulk_value (u : A.Bulk F) : EqOn u.value (h.bulk u).value (Icc 0 T) :=
  (u.timeValue.congr (h.entries_ae F)).unique (h.bulk u).timeValue A.time.1

theorem Agrees.bulk_size (u : A.Bulk F) : u.size = (h.bulk u).size := by
  have h₀ : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr A.time.1.le
  have ht : u.traceSize = (h.bulk u).traceSize := by
    refine (leaf_trace A.initialLeaf A'.initialLeaf (h.metric 0 h₀) (funext (h.frame 0 h₀)) (1/2)
      (u.value 0)).trans ?_
    rw [h.bulk_value u h₀]
    rfl
  rw [Bulk.size,Bulk.size,ht,h.two_eq,h.two_eq,h.two_eq]
  rfl

/-- **The planar energies agree.** -/
theorem Agrees.energy_eq (F : SlabField a b) : A.energy F = A'.energy F := by
  by_cases hu : Nonempty (A.Bulk F)
  · obtain ⟨u⟩ := hu
    rw [A.energy_of_bulk u,A'.energy_of_bulk (h.bulk u),h.bulk_size]
  · rw [A.energy_outside hu,A'.energy_outside fun ⟨u⟩ => hu ⟨h.symm.bulk u⟩]

/-- **The planar block norms agree.** -/
theorem Agrees.blocks_eq (hA : A.Density) (hA' : A'.Density) (p : Profiles)
    (F : SlabField a b) :
    Bands.P₂ p (A.toSlab hA) F = Bands.P₂ p (A'.toSlab hA') F :=
  blocks_congr _ _ h.metric (fun t ht => funext (h.frame t ht)) p F

end Geometry
end Curvature.Optical.Planar
