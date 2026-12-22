import Curvature.Initial.CutoffData.Phase
import Curvature.Initial.Continuity.Flat
import Curvature.Initial.Strip.Charts.Overlap

/-!
# The cutoff on a maximal incoming chart

For `st:fm057-2:cutoff-data`, retain only the times of the
maximal graph in the closed interval [-2,2]. The terminal
height at time two is used only if the graph reaches that time.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.CutoffData
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open ForcedStrip (Phase Types Direction AngularEstimates)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A}
open Continuity (Incoming Prepared times box)
open Continuity.Transport (transpose_left transpose_right)
open Parabolic.Graph (strip phase vertical)
open Parabolic.Continuation (domain)
open Sobolev (axis)
open Local (rotate)
open RicciCoordinates (Mat)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


structure Chart (D : Datum p) (w : Sphere) where
  C : ℝ
  prepared : Prepared C D.val.d.η.toReal D.val.g D.val.k
  Q : Mat 3
  orthogonal : Qᵀ * Q = 1
  last : euclideanOperator Q (axis 2) = w.val
  T : WithTop ℝ
  graph : Incoming (rotate Q D.val.g) (rotate Q D.val.k) T

namespace Chart

variable {D : Datum p} {w : Sphere}

theorem exists_chart {C : ℝ} (h : Prepared C D.val.d.η.toReal D.val.g D.val.k)
    {Q : Mat 3} (hQ : Qᵀ * Q = 1) (hw : euclideanOperator Q (axis 2) = w.val) :
    ∃ G : Chart D w, G.C = C ∧ G.Q = Q := by
  obtain ⟨T,v,_⟩ := Continuity.flat_start h hQ hw
  exact ⟨⟨C,h,Q,hQ,hw,T,v⟩,rfl,rfl⟩

variable (G : Chart D w)

abbrev f := G.graph.solution.f

def levels := domain (-2) G.T ∩ times 2
def X (z : Label) := euclideanOperator G.Q (Φ G.f z)
def S := G.X '' strip G.levels
def u := Strip.Charts.physical G.Q G.T G.f
def P (s : ℝ) := {x ∈ G.S | G.u x = s}
def R (x : Ambient) := G.u x - ⟪x,w.val⟫
def U (a : Spatial) := splice a w (interior G.S) G.u

theorem levels_eq (ht : ((2:ℝ) : WithTop ℝ) < G.T) : G.levels = times 2 :=
  inter_eq_right.mpr (Local.Maximal.domain_prefix ⟨by norm_num,ht⟩)

theorem u_X {z : Label} (hz : z.1 ∈ G.levels) : G.u (G.X z) = z.1 := by
  have ht := G.graph.solution.regular.time
  have h₀ : (-2:ℝ) ∈ domain (-2) G.T := ⟨le_rfl,
    (WithTop.coe_le_coe.mpr hz.1.1).trans_lt hz.1.2⟩
  have hi : -2 ≤ G.f z := by
    have hh := (ht.strictMono (fun _ hw => G.graph.speed _ hw.1 _) z.2).monotoneOn
      h₀ hz.1 hz.1.1
    simpa only [G.graph.initial,add_zero] using hh
  have hv : ¬ vertical (Φ G.f z) < -2 := by
    change ¬ vertical (Parabolic.Graph.point z.2 (G.f z)) < -2
    rw [Parabolic.Graph.vertical_point]
    exact not_lt.mpr hi
  rw [u,X,Strip.Charts.physical,Function.comp_apply,transpose_left G.orthogonal,
    Strip.Charts.phase,Continuity.Transport.extended,if_neg hv]
  exact (ht.phase_apply (fun _ hw => G.graph.speed _ hw.1 _) 0
    (show z ∈ strip (domain (-2) G.T) from ⟨hz.1,trivial⟩)).trans (zero_add _)

theorem level {s : ℝ} (hs : s ∈ G.levels) :
    G.P s = Set.range (fun y => G.X (s,y)) := by
  ext x
  constructor
  · rintro ⟨⟨⟨t,y⟩,ht,rfl⟩,he⟩
    have h : t = s := (G.u_X (z := (t,y)) ht.1).symm.trans he
    exact ⟨y,by rw [h]⟩
  · rintro ⟨y,rfl⟩
    exact ⟨⟨(s,y),⟨hs,trivial⟩,rfl⟩,G.u_X (z := (s,y)) hs⟩

theorem U_inside (a : Spatial) {x : Ambient} (hx : x ∈ interior G.S) :
    G.U a x = ⟪x,w.val⟫ + a.φ x * G.R x := splice_in a hx

theorem U_outside (a : Spatial) {x : Ambient} (hx : x ∉ interior G.S) :
    G.U a x = ⟪x,w.val⟫ := splice_out a hx

theorem U_exterior (a : Spatial) {x : Ambient} (hx : 3/2 ≤ ‖x‖) :
    G.U a x = ⟪x,w.val⟫ := splice_exterior a hx

end Chart
end Curvature.Initial.CutoffData
