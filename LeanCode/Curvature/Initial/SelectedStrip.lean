import Curvature.Initial.SelectedStrip.Geometry

/-!
# Selected data for the normal-lapse estimates

Definition `st:fm069-2:strip`. One set of choices and the
normalized pair determine the family of maximal incoming graphs.
The affine convention includes zero-size inputs.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SelectedStrip
open Parabolic.Graph (Field Ambient Label Plane Φ slope speed strip)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open Extension.Classical (Setup Matrix3)
open Local (rotate)
open Continuity (times box Incoming Prepared)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}

namespace Datum

variable {P : Preparation p} (D : Datum P)

def basis (Q : Matrix3) := Qᵀ * Q = 1 ∧ euclideanOperator Q (axis 2) = D.w.val

theorem basis_exists : ∃ Q, D.basis Q := Local.Rotation.exists_matrix _

def graph {Q : Matrix3} (hQ : D.basis Q) :
    Incoming (rotate Q D.g) (rotate Q D.k) (D.uniform.S Q) :=
  (D.uniform.member Q hQ.1).graph

theorem through_two {Q : Matrix3} (hQ : D.basis Q) :
    ((2:ℝ) : WithTop ℝ) < D.uniform.S Q := (D.uniform.member Q hQ.1).later

theorem affine {Q : Matrix3} (hQ : D.basis Q) (hz : D.ε = 0) :
    D.g = Strip.Flat.I ∧ D.k = Strip.Flat.O ∧ D.uniform.S Q = ⊤ ∧
      ∀ t ∈ Parabolic.Continuation.domain (-2) (D.uniform.S Q), ∀ y, (D.graph hQ).solution.f (t,y) = t :=
  ⟨(D.uniform.zero hz).1,(D.uniform.zero hz).2,(D.uniform.member Q hQ.1).zero hz⟩

theorem trial {Q : Matrix3} (hQ : D.basis Q) (hp : 0 < D.ε) :
    TrialPrefix P.Cp D.ε D.g D.k Q (D.graph hQ) 2 P.D₀ :=
  P.trial D.input D.small hp D.uniform Q hQ.1

theorem direction {Q R : Matrix3} (hQ : D.basis Q) (hR : D.basis R) :
    D.uniform.S Q = D.uniform.S R ∧
      Strip.Charts.physicalDomain R (D.uniform.S R) (D.graph hR).solution.f =
        Strip.Charts.physicalDomain Q (D.uniform.S Q) (D.graph hQ).solution.f ∧
      EqOn (Strip.Charts.physical R (D.uniform.S R) (D.graph hR).solution.f)
        (Strip.Charts.physical Q (D.uniform.S Q) (D.graph hQ).solution.f)
        (Strip.Charts.physicalDomain R (D.uniform.S R) (D.graph hR).solution.f) :=
  D.uniform.overlap hQ.1 hR.1 (hR.2.trans hQ.2.symm)

end Datum

end Curvature.Initial.SelectedStrip
