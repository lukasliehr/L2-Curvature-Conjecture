import Curvature.Initial.StripSelection.Basic

/-!
# The closed and open strip in every basis

The physical inverse agrees on the full common continuation.
Intersecting with the time interval selects exactly the graph image,
and strict inequalities in the vertical coordinate select its interior.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.StripSelection
open Parabolic.Graph (Field Ambient Label Plane Φ strip)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open ForcedStrip (Phase S2)
open Continuity (times box Incoming)
open Extension.Classical (Setup Matrix3)
open Sobolev (axis)
open Local (rotate)
open Strip (Uniform Directional)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {e D CL CG : ℝ} {g k : Field}
open Continuity (region)
open Continuity.Transport (transpose_left transpose_right)
open Strip.Charts (whole physical physicalDomain)
open Parabolic.Graph (vertical horizontal)
open Parabolic.Continuation (domain)

variable {Q : Matrix3} {T : WithTop ℝ} {w : Sphere} {x : Ambient}

theorem mem_domain (v : Directional e D CL CG g k Q T) (x : Ambient) :
    x ∈ region 2 v.graph.solution.f ↔ x ∈ whole T v.graph.solution.f ∧
      Strip.Charts.phase T v.graph.solution.f x ∈ times 2 := by
  constructor
  · rintro ⟨⟨t,y⟩,ht,rfl⟩
    have hs := (WithTop.coe_le_coe.mpr ht.1.2).trans_lt v.later
    refine ⟨Or.inl ⟨(t,y),⟨⟨ht.1.1,hs⟩,trivial⟩,rfl⟩,?_⟩
    rw [← GraphExtension.Phi_at (f := v.graph.solution.f) ht.1.1 y,
      Strip.Charts.identity v.graph hs y]
    exact ht.1
  rintro ⟨hx,ht⟩
  have hv : ¬ vertical x < -2 := by
    intro hy
    rw [Strip.Charts.phase,Continuity.Transport.extended,if_pos hy] at ht
    exact hy.not_ge ht.1
  have hy : x ∈ Parabolic.Graph.image (domain (-2) T) v.graph.solution.f := Or.resolve_right hx hv
  obtain ⟨⟨t,y⟩,hz,rfl⟩ := hy
  rw [← GraphExtension.Phi_at (f := v.graph.solution.f) hz.1.1 y,
    Strip.Charts.identity v.graph hz.1.2 y] at ht
  exact ⟨(t,y),⟨ht,trivial⟩,rfl⟩

theorem mem_strict (v : Directional e D CL CG g k Q T) (x : Ambient) :
    (x ∈ region 2 v.graph.solution.f ∧
      Strip.Charts.phase T v.graph.solution.f x ∈ Ioo (-2:ℝ) 2) ↔
      -2 < vertical x ∧ vertical x < v.graph.solution.f (2,horizontal x) := by
  have hp := Continuity.incoming_prefix v.graph (right_mem_Icc.mpr (by norm_num)) v.later
  by_cases hx : x ∈ region 2 v.graph.solution.f
  · rw [and_iff_right hx]
    obtain ⟨⟨t,y⟩,ht,rfl⟩ := hx
    have hs := (WithTop.coe_le_coe.mpr ht.1.2).trans_lt v.later
    have he := Strip.Charts.identity v.graph hs y
    rw [GraphExtension.Phi_at ht.1.1] at he
    rw [he,Parabolic.Graph.vertical_Φ,Parabolic.Graph.horizontal_Φ]
    have hm := hp.time.strictMono hp.positive y
    have h₀ : (-2:ℝ) ∈ times 2 := left_mem_Icc.mpr (by norm_num)
    have h₂ : (2:ℝ) ∈ times 2 := right_mem_Icc.mpr (by norm_num)
    exact and_congr (by simpa only [hp.start] using (hm.lt_iff_lt h₀ ht.1).symm)
      (hm.lt_iff_lt ht.1 h₂).symm
  · exact iff_of_false (fun h => hx h.1)
      (fun h => hx ((hp.mem_region x).mpr ⟨h.1.le,h.2.le⟩))

variable (U : Uniform e D CL CG g k) (B : Frame)

theorem frame_region (w : Sphere) (x : Ambient) :
    x ∈ (phase U B).S w ↔
      euclideanOperator (B.Q w)ᵀ x ∈ region 2 ((phase U B).f w) := by
  rw [(phase U B).region w x,((phase U B).pre w).mem_region,← (phase U B).height w x]
  rfl

variable (hQ : Qᵀ * Q = 1) (hw : euclideanOperator Q (axis 2) = w.val)

include hw hQ

theorem compare :
    U.S (B.Q w) = U.S Q ∧
      physicalDomain Q (U.S Q) (U.member Q hQ).graph.solution.f =
        physicalDomain (B.Q w) (U.S (B.Q w)) ((phase U B).f w) ∧
      EqOn (physical Q (U.S Q) (U.member Q hQ).graph.solution.f) (fun x => (phase U B).u (x,w))
        (physicalDomain Q (U.S Q) (U.member Q hQ).graph.solution.f) :=
  U.overlap (B.orthogonal w) hQ (hw.trans (B.last w).symm)

theorem axes_region (x : Ambient) :
    x ∈ (phase U B).S w ↔ euclideanOperator Qᵀ x ∈ region 2 (U.member Q hQ).graph.solution.f := by
  obtain ⟨_,hd,hu⟩ := compare U B hQ hw
  rw [frame_region,show (phase U B).f w =
    (U.member (B.Q w) (B.orthogonal w)).graph.solution.f from rfl,mem_domain (U.member (B.Q w) (B.orthogonal w)),mem_domain (U.member Q hQ)]
  change (x ∈ physicalDomain (B.Q w) (U.S (B.Q w)) ((phase U B).f w) ∧ (phase U B).u (x,w) ∈ times 2) ↔
    (x ∈ physicalDomain Q (U.S Q) (U.member Q hQ).graph.solution.f ∧
      physical Q (U.S Q) (U.member Q hQ).graph.solution.f x ∈ times 2)
  rw [← hd]
  exact and_congr_right (fun hx => by rw [hu hx])

theorem axes_phase (hx : x ∈ (phase U B).S w) :
    (phase U B).u (x,w) = physical Q (U.S Q) (U.member Q hQ).graph.solution.f x :=
  ((compare U B hQ hw).2.2 ((mem_domain (U.member Q hQ) _).mp
    ((axes_region U B hQ hw x).mp hx)).1).symm

theorem axes_inside (x : Ambient) :
    x ∈ (phase U B).inside w ↔ -2 < vertical (euclideanOperator Qᵀ x) ∧
      vertical (euclideanOperator Qᵀ x) < (U.member Q hQ).graph.solution.f (2,horizontal (euclideanOperator Qᵀ x)) := by
  rw [Phase.inside,mem_setOf,← mem_strict (U.member Q hQ),← axes_region U B hQ hw]
  exact and_congr_right (fun hx => by rw [axes_phase U B hQ hw hx]; rfl)

end Curvature.Initial.StripSelection
