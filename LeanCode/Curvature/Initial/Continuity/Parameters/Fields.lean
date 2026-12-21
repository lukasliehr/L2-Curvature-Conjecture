import Curvature.Initial.Continuity.Parameters.Basic
import Curvature.Initial.Continuity.Parameters.Gaps

/-!
# Identifying the parameter-family jets at the last time

Lemma 53.31. On a closed prefix of positive length, equality of
the remainders suffices to identify the slope and speed. This uses
the derivative on that prefix at both of its boundary times.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.Continuity.Parameters
open Parabolic
open Parabolic.Graph (Field Label Plane)
open Parabolic.Continuation
open Curvature.Parabolic.Pointwise (Point strip)
open Sobolev (axis)

variable {U : Set Plane} {b c t : ℝ} {S : WithTop ℝ} {g k : Field} {l : Plane}
    {r f : Site → ℝ}

theorem incoming_congr (h : Weighted.Incoming (-2) b 1 U r)
    (he : EqOn f r (strip (-2) b U)) : Weighted.Incoming (-2) b 1 U f := by
  refine ⟨h.lt,h.open_set,h.smooth.congr he,?_,?_,?_⟩
  · intro K hk hK n v
    obtain ⟨C,hC,hc⟩ := h.bounded K hk hK n v
    refine ⟨C,hC,fun x hx => ?_⟩
    rw [iteratedFDerivWithin_congr he (show x ∈ strip (-2) b U from ⟨hK hx.1,hx.2⟩)]
    exact hc x hx
  · intro l hl y
    exact (he (show (l,-2,y) ∈ strip (-2) b U from
      ⟨hl,left_mem_Icc.mpr h.lt.le,mem_univ _⟩)).trans (h.zero l hl y)
  · intro l hl
    obtain ⟨g,k,lo,hi,hd,u,hu⟩ := h.solution l hl
    exact ⟨g,k,lo,hi,hd,u,fun z hz =>
      (he (show (l,z) ∈ strip (-2) b U from ⟨hl,hz⟩)).trans (hu hz)⟩

theorem fields (h : Weighted.Incoming (-2) b 1 U r) (hl : l ∈ U)
    (u : Continuation.Solution g k (-2) S)
    (hc : -2 < c) (hb : c ≤ b) (hi : Icc (-2) c ⊆ domain (-2) S)
    (he : ∀ s ∈ Icc (-2) c, ∀ y, r (l,s,y) = u.r (s,y))
    (ht : t ∈ Icc (-2) c) (y : Plane) :
    gradient (strip (-2) b U) r (l,t,y) = Graph.slope u.f (t,y) ∧
    1 + part (strip (-2) b U) r (0,1,0) (l,t,y) = u.dt (t,y) := by
  let D := strip (-2) b U
  have hm (x : Plane) : (l,t,x) ∈ D := ⟨hl,Icc_subset_Icc_right hb ht,mem_univ _⟩
  have hd := (h.smooth.differentiableOn (by simp) _ (hm y)).hasFDerivWithinAt
  constructor
  · apply PiLp.ext
    intro i
    have hh := (hasFDerivAt_const (𝕜 := ℝ) l y).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) t y).prodMk (hasFDerivAt_id y))
    have hg : HasLineDerivAt ℝ (fun x => t + r (l,t,x))
        (part D r (0,0,axis i) (l,t,y)) y (axis i) :=
      ((hd.comp_hasFDerivAt y hh (.of_forall hm)).const_add t).hasLineDerivAt (axis i)
    have h' : (fun x => t + r (l,t,x)) = (fun x => u.f (t,x)) :=
      funext fun x => congrArg (t + ·) (he t ht x)
    rw [h'] at hg
    exact hg.lineDeriv.symm
  · have hh : HasDerivWithinAt (fun s => r (l,s,y)) (part D r (0,1,0) (l,t,y)) (Icc (-2) c) t :=
      hd.comp_hasDerivWithinAt (f := fun s => (l,s,y)) t ((hasDerivAt_const t l).prodMk
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))).hasDerivWithinAt
        (fun _ hs => ⟨hl,Icc_subset_Icc_right hb hs,mem_univ _⟩)
    have hh' : HasDerivWithinAt (fun s => u.f (s,y)) (1 + part D r (0,1,0) (l,t,y))
        (Icc (-2) c) t := ((hasDerivAt_id' t).hasDerivWithinAt.add hh).congr_of_mem
          (fun s hs => congrArg (s + ·) (he s hs y).symm) ht
    have hu := uniqueDiffOn_Icc hc _ ht
    exact (hh'.derivWithin hu).symm.trans
      (((u.regular.time.derivative t (hi ht) y).mono hi).derivWithin hu)

namespace Family

variable (F : Family)

open Classical in
def value (x : Site) := if hl : x.1 ∈ F.Λ then (F.u x.1 hl).solution.r x.2 else 0

theorem value_eq (hl : l ∈ F.Λ) (z : Label) :
    F.value (l,z) = (F.u l hl).solution.r z := dif_pos hl

theorem initial_good (h : Weighted.Incoming (-2) b 1 U r)
    (hU : U ⊆ F.Λ) (hb : 2 ≤ b) (he : EqOn r F.value (strip (-2) 2 U))
    (hl : l ∈ U) (ht : t ∈ Icc (-2) 2) (y : Plane) :
    good (strip (-2) b U) r (l,t,y) := by
  have hL := hU hl
  have hi := Local.Maximal.domain_prefix
    (show (2:ℝ) ∈ domain (-2) (F.S l) from ⟨by norm_num,F.last _ hL⟩)
  have hh (s) (hs : s ∈ Icc (-2:ℝ) 2) (x : Plane) :
      r (l,s,x) = (F.u l hL).solution.r (s,x) :=
    (he (show (l,s,x) ∈ strip (-2) 2 U from ⟨hl,hs,mem_univ _⟩)).trans (F.value_eq hL _)
  obtain ⟨hg,hv⟩ := fields h hl (F.u l hL).solution (by norm_num) hb hi hh ht y
  unfold good
  rw [hg,hv]
  exact ⟨(F.u l hL).slope _ (hi ht) y,(F.u l hL).speed _ (hi ht) y⟩

end Family
end Curvature.Initial.Continuity.Parameters
