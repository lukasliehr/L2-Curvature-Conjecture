import Curvature.Initial.Strip.Uniform

/-!
# Dependence on a moving frame

Choose the maximal member once for each orthogonal frame. The
rotation comparison identifies the two physical phases in different
horizontal bases, even on their extensions below the first slice.
A smooth frame on an open parameter set can therefore be used with
the same choices that furnished the spatial estimates.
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

namespace Uniform

variable {e D CL CG : ℝ} {g k : Field} (U : Uniform e D CL CG g k)
    {Q R : Matrix3}

theorem slope_bound (hQ : Qᵀ*Q = 1) {z : Label} (hz : z ∈ box 2) :
    ‖Parabolic.Graph.slope (U.member Q hQ).graph.solution.f z‖ ≤ εs/2 :=
  ((U.member Q hQ).caps U.slope U.height U.lapse hz).1

theorem overlap (hQ : Qᵀ*Q = 1) (hR : Rᵀ*R = 1)
    (hu : euclideanOperator R (axis 2) = euclideanOperator Q (axis 2)) :
    let u := (U.member Q hQ).graph
    let v := (U.member R hR).graph
    U.S Q = U.S R ∧
    Charts.physicalDomain R (U.S R) v.solution.f = Charts.physicalDomain Q (U.S Q) u.solution.f ∧
    EqOn (Charts.physical R (U.S R) v.solution.f) (Charts.physical Q (U.S Q) u.solution.f)
      (Charts.physicalDomain R (U.S R) v.solution.f) :=
  Charts.overlap U.local_data hQ hR hu (U.member Q hQ).graph (U.member R hR).graph

def chartFamily (Λ : Set Plane) (ho : IsOpen Λ) (B : Plane → Matrix3)
    (hB : ∀ l ∈ Λ, (B l)ᵀ * B l = 1) (hs : ContDiffOn ℝ ∞ B Λ) :
    Continuity.Parameters.Family where
  g := g
  k := k
  data := U.data
  small := U.small
  Λ := Λ
  isOpen := ho
  Q := B
  orthogonal := hB
  smooth := hs
  S := fun l => U.S (B l)
  last l hl := (U.member (B l) (hB l hl)).later
  u l hl := (U.member (B l) (hB l hl)).graph
  slope _ hl _ hz := U.slope_bound (hB _ hl) hz

theorem joint (Λ : Set Plane) (ho : IsOpen Λ) (B : Plane → Matrix3)
    (hB : ∀ l ∈ Λ, (B l)ᵀ * B l = 1) (hs : ContDiffOn ℝ ∞ B Λ) :
    Charts.Joint (U.chartFamily Λ ho B hB hs) :=
  Charts.joint _

theorem direction (w : Angular.Sphere) :
    ∃ (Q : Matrix3) (hQ : Qᵀ*Q = 1),
      euclideanOperator Q (axis 2) = w.val ∧
      ((2:ℝ):WithTop ℝ) < U.S Q ∧
      ∀ s : ℝ, 2 < s → (s : WithTop ℝ) < U.S Q →
        Charts.OpenChart (U.S Q) (rotate Q g) (rotate Q k)
          (U.member Q hQ).graph.solution.f s := by
  obtain ⟨Q,hQ,hQw⟩ := Local.Rotation.exists_matrix w
  exact ⟨Q,hQ,hQw,(U.member Q hQ).later,
    fun _ h₂ hs => (U.member Q hQ).chart U.local_data hQ h₂ hs⟩

end Uniform
end Curvature.Initial.Strip
