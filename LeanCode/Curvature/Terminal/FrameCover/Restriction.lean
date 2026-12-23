import Curvature.LowReference.CrossingCoefficients
import Curvature.Strategy.Provisional.Cut
import Curvature.Terminal.FramedProducts

/-!
# Restriction of framed intervals

Restriction part of `st:fd198-2:frame-cover`. On a shorter interval with the same left endpoint the
derivatives within the interval are unchanged, so the Fermi equation, the initial columns, the
logarithm and the norm paths restrict. A relative neighbourhood in `[0,u]` contains times before u,
hence the intersections of positive length still cover `[0,u]`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal

open Connection.Fermi (EllipticPath RotatedFrame)
open Coulomb (Mat₃)
open Harmonic (X)
open LowReference (path_restrict sobolevPath_restrict)
open Optical
open Optical.Lapse (Framed slab)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Strategy.Provisional (cut)

namespace FrameCover

section Shorter

variable {J K : Time.Domain} {P : SlabMetric J} {Q : SlabMetric K}

/-- Derivatives within a smaller slab are the given ones. -/
theorem fderiv_shorter {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Event → W}
    (h : K.carrier ⊆ J.carrier) (hf : Optical.Slab.Smooth J.carrier f) {z : Event}
    (hz : z ∈ Q.slab) : fderivWithin ℝ f Q.slab z = fderivWithin ℝ f P.slab z :=
  ((hf.smooth.differentiableOn (by simp) z ⟨h hz.1,hz.2⟩).hasFDerivWithinAt.mono
    (prod_mono h Subset.rfl)).fderivWithin (Q.unique z hz)

variable (h : K.carrier ⊆ J.carrier) (hn : EqOn Q.n P.n Q.slab) (hh : EqOn Q.h P.h Q.slab)
include h hn hh

/-- The second form of a leaf of the shorter product. -/
theorem second_shorter (r : K) (x : X) :
    Coulomb.Leaf.second Q r x = Coulomb.Leaf.second P ⟨r.val,h r.property⟩ x := by
  have hz : (r.val,x) ∈ Q.slab := ⟨r.property,mem_univ _⟩
  have hd : Q.dh (r.val,x) = P.dh (r.val,x) :=
    (fderivWithin_congr hh (hh hz)).trans (fderiv_shorter h P.smooth_h hz)
  ext u v
  rw [Coulomb.Leaf.second_eq,Coulomb.Leaf.second_eq,hd,hn hz]

/-- The Fermi equation on the shorter interval. -/
theorem fermi_shorter {V : Event → X} (hV : Optical.Slab.Smooth J.carrier V)
    (hf : Coulomb.Leaf.Fermi P (Coulomb.Leaf.lift V)) :
    Coulomb.Leaf.Fermi Q (Coulomb.Leaf.lift V) := by
  have hV' := smooth_mono h hV
  refine (Coulomb.Leaf.fermi_lift Q hV').mpr fun r x => ?_
  have hz : (r.val,x) ∈ Q.slab := ⟨r.property,mem_univ _⟩
  have hp := (Coulomb.Leaf.fermi_lift P hV).mp hf ⟨r.val,h r.property⟩ x
  have hB : Coulomb.Leaf.B Q r x = Coulomb.Leaf.B P ⟨r.val,h r.property⟩ x := by
    rw [Coulomb.Leaf.B,Coulomb.Leaf.B,second_shorter h hn hh r x,hn hz,hh hz]
  rw [Coulomb.Leaf.time_deriv Q r x hV',fderiv_shorter (P := P) h hV hz,hB]
  exact (Coulomb.Leaf.time_deriv P ⟨r.val,h r.property⟩ x hV).symm.trans hp

/-- A rotated Fermi frame over `[a,b]` restricts to `[a,b']`, `a < b' ≤ b`. -/
theorem rotated_shorter {a b b' : ℝ} (ha : a < b') (hb : b' ≤ b) (ha' : a ∈ K.carrier)
    {F e e' : Fin 3 → Event → X} {φ : Event → Mat₃} (he : ∀ z ∈ Q.slab, ∀ j, e' j z = e j z)
    (hF : RotatedFrame P a b F φ e) : RotatedFrame Q a b' F φ e' := by
  have hs : Icc a b' ⊆ Icc a b := Icc_subset_Icc_right hb
  have hz {z : Event} (hz : z ∈ Q.slab) : z ∈ P.slab := ⟨h hz.1,hz.2⟩
  refine ⟨fun i => smooth_mono h (hF.smooth_frame i),
    fun i => fermi_shorter h hn hh (hF.smooth_frame i) (hF.fermi i),fun x i j => ?_,
    smooth_mono h hF.smooth_angle,fun p hp => hF.skew p (hz hp),
    fun r => sobolevPath_restrict (ha.trans_le hb) ha hs (hF.frame_path r),
    fun r => sobolevPath_restrict (ha.trans_le hb) ha hs (hF.angle_path r),?_,
    fun p hp j => (he p hp j).trans (hF.rotation p (hz hp) j)⟩
  · rw [hh (show (a,x) ∈ Q.slab from ⟨ha',mem_univ _⟩)]
    exact hF.initial x i j
  · obtain ⟨Φ,hΦ,hv⟩ := hF.angle_elliptic
    exact ⟨Φ,path_restrict (ha.trans_le hb) ha hs hΦ,fun t ht => hv t (hs ht)⟩

end Shorter

variable {S S' a b b' : ℝ} {B : Framed S} {B' : Framed S'}

/-- A framed interval over `[a,b]` gives one over `[a,b']` for every framed product which has the
same metric, lapse and spatial frame there. The Fermi frame and the logarithm are unchanged. -/
def shorten (h : FramedInterval B a b) (ha : a < b') (hb : b' ≤ b) (hs : Icc a b' ⊆ Icc 0 S')
    (hn : EqOn B'.n B.n (Icc a b' ×ˢ univ)) (hg : EqOn B'.g B.g (Icc a b' ×ˢ univ))
    (he : ∀ z ∈ Icc a b' ×ˢ (univ : Set X), ∀ j, spatialFrame B' j z = spatialFrame B j z) :
    FramedInterval B' a b' where
  lt := ha
  subset := hs
  F := h.F
  φ := h.φ
  rotated := rotated_shorter (P := window B h.lt h.subset) (Q := window B' ha hs)
    (Icc_subset_Icc_right hb) hn hg ha hb (left_mem_Icc.mpr ha.le) he h.rotated

/-- An interval of `[0,S]` that is a relative neighbourhood of a point of `[0,u]` meets `[0,u)`. -/
theorem left_lt {u t : ℝ} (hu : 0 < u) (hS : u ≤ S) (ht : t ∈ Icc 0 u)
    (h : Icc a b ∈ 𝓝[Icc 0 S] t) : a < u := by
  have hc : t ∈ closure (Ico 0 u) := by rwa [closure_Ico hu.ne]
  have hm : Icc a b ∈ 𝓝[Ico 0 u] t :=
    nhdsWithin_mono _ (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hS)) h
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hc
  obtain ⟨y,hy,hy'⟩ := Filter.nonempty_of_mem (inter_mem hm self_mem_nhdsWithin)
  exact hy.1.trans_lt hy'.2

end FrameCover

open FrameCover

variable {S u : ℝ} {B : Framed S}

namespace FramedCover

variable (h : FramedCover B) (hu : u ∈ Ioc 0 S)

/-- The intervals whose intersection with `[0,u]` has positive length. -/
abbrev Retained (u : ℝ) : Type := {j : Fin h.N // h.left j < u}

open Classical in
/-- The enumeration of the retained intervals. -/
def retained (u : ℝ) : h.Retained u ≃ Fin (Fintype.card (h.Retained u)) := Fintype.equivFin _

open Classical in
/-- **Lemma** `st:fd198-2:frame-cover`, restriction. A framed cover restricts to every `[0,u]`,
`0 < u ≤ S`. The intervals are the intersections with `[0,u]` of positive length, with the same
Fermi frames and logarithms. -/
def restrict : FramedCover (cut B hu) where
  coulomb := Strategy.Provisional.cut_coulomb B hu h.coulomb
  N := Fintype.card (h.Retained u)
  left i := h.left ((h.retained u).symm i).val
  right i := min (h.right ((h.retained u).symm i).val) u
  interval i := by
    refine shorten (h.interval ((h.retained u).symm i).val)
      (lt_min (h.interval _).lt ((h.retained u).symm i).property) (min_le_left _ _)
      (fun t ht => ⟨((h.interval _).subset ⟨ht.1,ht.2.trans (min_le_left _ _)⟩).1,
        ht.2.trans (min_le_right _ _)⟩) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ _ => rfl
  cover t ht := by
    obtain ⟨j,hj⟩ := h.cover t ⟨ht.1,ht.2.trans hu.2⟩
    refine ⟨h.retained u ⟨j,left_lt hu.1 hu.2 ht hj⟩,?_⟩
    simp only [Equiv.symm_apply_apply]
    filter_upwards [nhdsWithin_mono t (Icc_subset_Icc_right hu.2) hj,self_mem_nhdsWithin]
      with y hy hy'
    exact ⟨hy.1,le_min hy.2 hy'.2⟩

open Classical in
/-- An interval with left endpoint before u is retained, with its witnesses. -/
theorem restrict_retains (j : Fin h.N) (hj : h.left j < u) :
    ∃ i, (h.restrict hu).left i = h.left j ∧ (h.restrict hu).right i = min (h.right j) u ∧
      ((h.restrict hu).interval i).F = (h.interval j).F ∧
      ((h.restrict hu).interval i).φ = (h.interval j).φ := by
  refine ⟨h.retained u ⟨j,hj⟩,?_⟩
  have he : (h.retained u).symm (h.retained u ⟨j,hj⟩) = ⟨j,hj⟩ := Equiv.symm_apply_apply _ _
  have hl : (h.restrict hu).left (h.retained u ⟨j,hj⟩) =
      h.left ((h.retained u).symm (h.retained u ⟨j,hj⟩)).val := rfl
  refine ⟨hl.trans (congrArg (fun k => h.left k.val) he),
    congrArg (fun k : h.Retained u => min (h.right k.val) u) he,
    congrArg (fun k : h.Retained u => (h.interval k.val).F) he,
    congrArg (fun k : h.Retained u => (h.interval k.val).φ) he⟩

end FramedCover

end Curvature.Terminal
