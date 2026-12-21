import Curvature.Initial.Continuity.Flat.Bootstrap

/-!
# Geometric values on the entire incoming collar

For `st:initial-cont:flat-start`, all assertions are taken on the
same graph including its upper face. The frame is evaluated in the
original Cartesian coordinates.
-/

open Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Continuity.Flat.Collar
open Parabolic.Graph
open RicciCoordinates (Mat form)
open Sobolev (axis)
open Local (rotate)

variable {g k : Field} {Q : Mat 3} {ω : Ambient} {f dt : Label → ℝ}

theorem values (H : Flat.Collar (rotate Q g) (rotate Q k) f dt) (hp : Prefix (-1) f dt)
    (hQ : Qᵀ * Q = 1) (hω : euclideanOperator Q (axis 2) = ω) :
    ∀ w ∈ box (-1),
        let x := Φ f w
        phase 0 (times (-1)) f x = ⟪euclideanOperator Q x,ω⟫ ∧
        Parabolic.Graph.lapse (rotate Q g) (times (-1)) f dt x = 1 ∧
        euclideanOperator Q (Parabolic.Graph.normal (rotate Q g) f w) = ω ∧
        gauss (rotate Q g) f w = 0 ∧
        (∀ c, -1 ≤ c → ∀ v z,
          thetaExt c (rotate Q g) f dt w v z = 0) ∧
        ∀ i, form (g (euclideanOperator Q x)) ω (frame (g (euclideanOperator Q x)) i) = ω i := by
  intro w hw
  dsimp only
  have hn : euclideanOperator Q (Parabolic.Graph.normal (rotate Q g) f w) = ω := by
    rw [H.unit_normal hw]
    exact hω
  refine ⟨?_,?_,hn,H.gauss_zero hw,fun _ hc => H.theta_zero hc hw,fun i => ?_⟩
  · rw [H.phase_eq hp (show Φ f w ∈ region (-1) f from ⟨w,hw,rfl⟩)]
    exact (vertical_point _ _).trans (Local.height_axis hQ hω _ _).symm
  · rw [hp.time.lapse_apply hp.positive _ hw]
    exact H.unit_lapse hw
  have he := H.frame_pair hQ hω rfl hw i
  rwa [hn] at he

end Curvature.Initial.Continuity.Flat.Collar
