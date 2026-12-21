import Curvature.Initial.Strip.Charts.Overlap
import Curvature.Initial.GraphExtension.Geometry
import Curvature.Initial.Continuity.Flat.Agreement

/-!
# The open domain of the inverse graph

Part 1 of `st:PI-regx:forced-strip:theorem`. The time inverse uses
the whole maximal solution and the affine continuation below its
initial face. For any chosen upper time, restrict that one function
to the subgraph below its height at the upper time.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Initial.Strip.Charts

open Parabolic
open Parabolic.Graph (Field Plane Ambient Label Φ speed slope strip vertical horizontal point)
open Continuity (Incoming region times)
open GraphExtension (U plus Phi_at)
open Sobolev (axis)

def below (T : ℝ) (f : Label → ℝ) : Set Ambient :=
  {x | vertical x < f (T,horizontal x)}

variable {T t : ℝ} {S : WithTop ℝ} {g k : Field} (u : Incoming g k S)

theorem identity (ht : (t:WithTop ℝ) < S) (y : Plane) :
    phase S u.solution.f (Φ (plus u.solution.f) (t,y)) = t := by
  rw [phase,Continuity.Transport.extended,Graph.vertical_Φ]
  rcases lt_or_ge t (-2) with h|h
  · rw [GraphExtension.below h,if_pos h]
  have hi : t ∈ Continuation.domain (-2) S := ⟨h,ht⟩
  have hp := u.solution.regular.time
  have he := hp.phase_apply (fun w hw => u.speed _ hw.1 _) 0
    (show (t,y) ∈ strip (Continuation.domain (-2) S) from ⟨hi,trivial⟩)
  have hh : -2 ≤ u.solution.f (t,y) := by
    have hh := (hp.strictMono (fun w hw => u.speed _ hw.1 _) y).monotoneOn
      u.solution.start hi h
    simpa only [u.initial,add_zero] using hh
  rw [GraphExtension.plus_at h,if_neg hh.not_gt,Phi_at h,he,zero_add]

theorem agrees (h : Graph.Rising (Iio T) (plus u.solution.f))
    (hT : (T:WithTop ℝ) < S) :
    EqOn (phase S u.solution.f) (GraphExtension.time T (plus u.solution.f))
      (U T (plus u.solution.f)) := by
  rintro _ ⟨⟨t,y⟩,hw,rfl⟩
  rw [identity u ((WithTop.coe_lt_coe.mpr (show t < T from hw.1)).trans hT),
    GraphExtension.time,h.time.phase_apply h.positive 0 hw,zero_add]

theorem range_eq (hd : Local.Prepared 1 g k) (h₂ : 2 < T) (hT : (T:WithTop ℝ) < S) :
    U T (plus u.solution.f) = below T u.solution.f := by
  obtain ⟨c,hc,hc'⟩ := Local.Maximal.later hT
  have ht : -2 ≤ T := by linarith
  have ht' : ((-1:ℝ):WithTop ℝ) < S :=
    (WithTop.coe_lt_coe.mpr (by linarith : (-1:ℝ) < T)).trans hT
  have hf := (Continuity.Flat.collar u hd ht').height
  have H := GraphExtension.rising u hf hc'
  have hm := H.time.strictMono H.positive
  ext x
  constructor
  · rintro ⟨⟨s,y⟩,hs,rfl⟩
    have hs' : s < T := hs.1
    change vertical (Φ _ _) < _
    rw [Graph.vertical_Φ,Graph.horizontal_Φ,← GraphExtension.plus_at (f := u.solution.f) ht]
    exact hm y (hs'.trans hc) hc hs'
  · intro hx
    let y := horizontal x
    let z := vertical x
    let a := min (-3) (z-1)
    have ha : a < -2 := by unfold a; exact lt_of_le_of_lt (min_le_left ..) (by norm_num)
    have ha' : a < z := by unfold a; exact lt_of_le_of_lt (min_le_right ..) (by linarith)
    have h₀ : a < T := ha.trans_le ht
    have hu : ContinuousOn (fun s => plus u.solution.f (s,y)) (Icc a T) :=
      fun s hs => (H.deriv (w := (s,y)) ⟨hs.2.trans_lt hc,trivial⟩).continuousAt.continuousWithinAt
    have h₁ : z < plus u.solution.f (T,y) := by rw [GraphExtension.plus_at ht]; exact hx
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc h₀.le hu
      (show z ∈ Icc (plus u.solution.f (a,y)) (plus u.solution.f (T,y)) from
        ⟨(GraphExtension.below ha y).trans_le ha'.le,h₁.le⟩)
    change plus u.solution.f (s,y) = z at he
    have hs' : s < T := lt_of_le_of_ne hs.2 (by rintro rfl; exact h₁.ne he.symm)
    exact ⟨(s,y),⟨hs',trivial⟩,by
      change point y (plus u.solution.f (s,y)) = x
      rw [he]; exact Graph.point_split x⟩

end Curvature.Initial.Strip.Charts
