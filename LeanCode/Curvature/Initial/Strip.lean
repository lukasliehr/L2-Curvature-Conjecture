import Curvature.Initial.Strip.Frame

/-!
# Uniform spatial bounds on the auxiliary graph strip

Theorem 53.32 (`st:PI-regx:forced-strip:theorem`). The choice of
the data estimates depends only on the specified preparation.
The four numbers of the improvement witness are fixed before
the cutoff input, the direction and the horizontal basis.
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


variable {c : Choices} {A : Setup c} {p : Parameters A} {C D CL CG εL e : ℝ}

/-- The fixed collection includes the prefix estimates and the affine
solution at size zero. These statements specify the common phase
and the additional chart conclusions for that very collection. -/
structure Conclusions {g k : Field} (U : Uniform e D CL CG g k) : Prop where
  direction : ∀ w : Angular.Sphere, ∃ Q : Matrix3, Qᵀ*Q = 1 ∧ euclideanOperator Q (axis 2) = w.val
  chart : ∀ (Q : Matrix3) (hQ : Qᵀ*Q = 1) (s : ℝ), 2 < s → (s:WithTop ℝ) < U.S Q →
    Charts.OpenChart (U.S Q) (rotate Q g) (rotate Q k) (U.member Q hQ).graph.solution.f s
  unique : ∀ (Q : Matrix3) (hQ : Qᵀ*Q = 1) {J : Set ℝ},
    ∀ u : Local.Solution (rotate Q g) (rotate Q k) (-2) J,
      (∀ y, u.f (-2,y) = -2) →
      EqOn (U.member Q hQ).graph.solution.f u.f
        (Parabolic.Graph.strip (domain (-2) (U.S Q) ∩ J))
  overlap : ∀ (Q R : Matrix3) (hQ : Qᵀ*Q = 1) (hR : Rᵀ*R = 1),
    euclideanOperator R (axis 2) = euclideanOperator Q (axis 2) →
    let u := (U.member Q hQ).graph
    let v := (U.member R hR).graph
    U.S Q = U.S R ∧
      Charts.physicalDomain R (U.S R) v.solution.f = Charts.physicalDomain Q (U.S Q) u.solution.f ∧
      EqOn (Charts.physical R (U.S R) v.solution.f) (Charts.physical Q (U.S Q) u.solution.f)
        (Charts.physicalDomain R (U.S R) v.solution.f)
  caps : ∀ (Q : Matrix3) (hQ : Qᵀ*Q = 1) z, z ∈ box 2 →
    let u := (U.member Q hQ).graph
    ‖slope u.solution.f z‖ ≤ εs/2 ∧ |u.solution.f z - z.1| ≤ 1/4 ∧
      Continuity.a (rotate Q g) u.solution.f u.solution.dt z ∈ Icc (7/8:ℝ) (9/8)
  parameters : ∀ (Λ : Set Plane) (ho : IsOpen Λ) (B : Plane → Matrix3)
    (hB : ∀ l ∈ Λ, (B l)ᵀ * B l = 1) (hs : ContDiffOn ℝ ∞ B Λ),
      Charts.Joint (U.chartFamily Λ ho B hB hs)

theorem Uniform.conclusions {g k : Field} (U : Uniform e D CL CG g k) :
    Conclusions U where
  direction := Local.Rotation.exists_matrix
  chart Q hQ _ h₂ hs := (U.member Q hQ).chart U.local_data hQ h₂ hs
  unique Q hQ _ := (U.member Q hQ).unique U.local_data hQ
  overlap _ _ hQ hR he := U.overlap hQ hR he
  caps Q hQ _ hz := (U.member Q hQ).caps U.slope U.height U.lapse hz
  parameters := U.joint

theorem forced_strip_at {CD : ℝ} {T : ℕ → ℝ}
    (hc : 1 ≤ CD) (hd : ∀ d : CutoffInput p, Annulus.Defects.Conclusion d CD T)
    (hc₀ : √2 * CD ≤ C) (h : Improvement.Witness p C D CL CG εL) :
    0 < threshold C εL ∧
      ∀ d : CutoffInput p, d.d.η.toReal ≤ threshold C εL →
        ∃ U : Uniform d.d.η.toReal D CL CG d.g d.k, Conclusions U := by
  refine ⟨threshold_pos h,fun d hε => ?_⟩
  obtain ⟨U⟩ := uniform h d hε (hd d) hc hc₀
  exact ⟨U,U.conclusions⟩

theorem forced_strip (p : Parameters A) :
    ∃ (CD : ℝ) (T : ℕ → ℝ), 1 ≤ CD ∧ (∀ j, 2 ≤ j → 0 < T j) ∧
      (∀ d : CutoffInput p, Annulus.Defects.Conclusion d CD T) ∧
      ∀ C D CL CG εL : ℝ, √2 * CD ≤ C → Improvement.Witness p C D CL CG εL →
        0 < threshold C εL ∧
        ∀ d : CutoffInput p, d.d.η.toReal ≤ threshold C εL →
          ∃ U : Uniform d.d.η.toReal D CL CG d.g d.k, Conclusions U := by
  obtain ⟨CD,T,hc,hT,hd⟩ := Annulus.normalized_data p
  exact ⟨CD,T,hc,hT,hd,fun _ _ _ _ _ hC h => forced_strip_at hc hd hC h⟩

end Curvature.Initial.Strip
