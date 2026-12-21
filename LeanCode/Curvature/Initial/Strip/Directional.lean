import Curvature.Initial.Strip.Charts
import Curvature.Initial.Propagation
import Curvature.Initial.Annulus.Defects

/-!
# An incoming graph for each orthogonal frame

Theorem 53.32 (`st:PI-regx:forced-strip:theorem`). Retain the
endpoint and graph together. Each prefix uses the cap supplied by
the original solution, also in the case of zero size.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.Strip
open Parabolic.Graph (Field Plane Ambient Label Φ slope)
open Parabolic.Continuation (domain ε₀)
open Extension.Classical (Choices Setup Matrix3)
open Continuity (Incoming times box incoming_prefix)
open Annulus (Parameters CutoffInput)
open Local (rotate)
open Sobolev (axis)
local notation "εs" => Parabolic.Continuation.Threshold.ε

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

def threshold (C εL : ℝ) := min εL (min 1 (εs/(3*C)))

variable {c : Choices} {A : Setup c} {p : Parameters A} {C D CL CG εL e : ℝ}
    (h : Improvement.Witness p C D CL CG εL)

include h in
theorem threshold_pos : 0 < threshold C εL :=
  lt_min h.threshold.1 (lt_min zero_lt_one (div_pos Parabolic.Continuation.Threshold.positive
    (mul_pos (by norm_num) (zero_lt_one.trans_le h.constant))))

include h in
theorem threshold_bounds (he : e ≤ threshold C εL) :
    e ≤ εL ∧ e ≤ 1 ∧ 3*C*e ≤ εs ∧
    CG * e ≤ εs / 2 ∧ CG * e ≤ 1/4 ∧ CL * e ≤ 1/8 := by
  obtain ⟨hl,hu,ht⟩ := (show e ≤ εL ∧ e ≤ 1 ∧ e ≤ εs/(3*C) by
    simpa only [threshold,le_min_iff] using he)
  have hc := zero_lt_one.trans_le h.constant
  exact ⟨hl,hu,(le_div_iff₀' (by positivity)).mp ht,(h.geometry_small hl).1,
    (h.geometry_small hl).2,h.lapse_small hl⟩

theorem prefix_times {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 2) : b ∈ Icc (-2:ℝ) 2 :=
  ⟨(by norm_num : (-2:ℝ) ≤ -1).trans hb.1,hb.2⟩

structure Directional (e D CL CG : ℝ) (g k : Field) (Q : Matrix3) (S : WithTop ℝ) where
  graph : Incoming (rotate Q g) (rotate Q k) S
  later : ((2:ℝ) : WithTop ℝ) < S
  collar : ∀ t ∈ times (-1), ∀ y, graph.solution.f (t,y) = t
  zero : e = 0 → S = ⊤ ∧ ∀ t ∈ domain (-2) S, ∀ y, graph.solution.f (t,y) = t
  boot : 0 < e → ∀ b ∈ Icc (-1:ℝ) 2, Continuity.Bootstrap graph e D b
  bounds : ∀ b (hb : b ∈ Icc (-1:ℝ) 2),
    let hs : (b:WithTop ℝ) < S := (WithTop.coe_le_coe.mpr hb.2).trans_lt later
    SpatialBounds.Bounds b (incoming_prefix graph (prefix_times hb) hs).cap Q g
      graph.solution.f graph.solution.dt e D CL CG

namespace Directional
variable {g k : Field} {Q : Matrix3} {S : WithTop ℝ} (v : Directional e D CL CG g k Q S)

theorem caps (h₁ : CG*e ≤ εs/2) (h₂ : CG*e ≤ 1/4) (h₃ : CL*e ≤ 1/8)
    {z : Label} (hz : z ∈ box 2) :
    ‖slope v.graph.solution.f z‖ ≤ εs/2 ∧
    |v.graph.solution.f z - z.1| ≤ 1/4 ∧
    Continuity.a (rotate Q g) v.graph.solution.f v.graph.solution.dt z ∈ Icc (7/8:ℝ) (9/8) := by
  have B := (v.bounds 2 (right_mem_Icc.mpr (by norm_num))).geometry
  have ha := abs_le.mp ((B.lapse z hz).trans h₃)
  exact ⟨(Propagation.point_slope _ _ _ z).trans ((B.pointwise z hz).trans h₁),
    (B.height z hz).trans h₂,by linarith [ha.1],by linarith [ha.2]⟩

theorem chart (hd : Local.Prepared 1 g k) (hQ : Qᵀ*Q = 1)
    {s : ℝ} (h₂ : 2 < s) (hs : (s:WithTop ℝ) < S) :
    Charts.OpenChart S (rotate Q g) (rotate Q k) v.graph.solution.f s :=
  Charts.open_chart v.graph (Continuity.Rotation.prepared hQ hd) h₂ hs

theorem unique (hd : Local.Prepared 1 g k) (hQ : Qᵀ*Q = 1) {J : Set ℝ}
    (u : Local.Solution (rotate Q g) (rotate Q k) (-2) J)
    (hi : ∀ y, u.f (-2,y) = -2) :
    EqOn v.graph.solution.f u.f (Parabolic.Graph.strip (domain (-2) S ∩ J)) := by
  apply Local.Maximal.unique_interval (Continuity.Rotation.prepared hQ hd)
    (Local.Solution.ofHalfOpen v.graph.solution) u
  intro y
  exact (v.graph.initial y).trans ((add_zero _).trans (hi y).symm)

end Directional
end Curvature.Initial.Strip
