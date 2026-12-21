import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Array
import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Normal

/-!
# Planar trace control

Proposition 49.20 (`st:initial-angular:vector-trace-prop`), at a
point on any closed graph slice. The substitution of the Euclidean
trace leaves the factor CL ε on the second partials.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace.Elliptic

open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form Mat)
open Continuity (length frame times box)
open Norms (magnitude)
open Sobolev (axis)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {s : ℝ} {T : Ambient → AmbientTensor 0 2}

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

include H in
theorem planar_trace_le (hT : Regular (F.S w) T)
    (hsym : ∀ x ∈ F.S w, ∀ v z, covTwo (T x) v z = covTwo (T x) z v)
    (hsmall : CL * ε ≤ 1 / 2) (hs : s ∈ times 2) (y : Plane)
    (R : Block) (hR : ∀ i j, R i j = R j i) :
    let x := F.X w (s,y)
    let X := fun i => column F w s i y
    ‖∑ i, R i i‖ ≤ 4096 * (Low.vectorSize g (F.dP g w (trace g T)) x +
      F.tensorPLength g w (normalForm F g w T) x +
      magnitude g (F.thetaArray g w) x * magnitude g T x +
      (∑ i, ∑ j, ‖R i j - J F g w T x (X i) (X j)‖) +
      CL * ε * (∑ i, ∑ j, ‖R i j‖)) := by
  intro x X
  have hp := H.ambient.data.positive
  have hx : x ∈ F.S w := F.mem w ⟨hs,trivial⟩
  let G := F.gamma g w s y
  let N := F.N g w x
  let M := fun i => J F g w T x (X i) N
  let B := F.tensorPLength g w (normalForm F g w T) x +
    magnitude g (F.thetaArray g w) x * magnitude g T x
  let a := Low.vectorSize g (F.dP g w (trace g T)) x
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ B := add_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (Norms.length_nonneg _ _) (Norms.length_nonneg _ _))
  have hg : G.PosDef := EntireGraph.induced_pos (F.orthogonal w) hp _ _
  have hi := gamma_bounds hg (H.low.metric w s hs y) hsmall
  have ht (i) : F.du w x (X i) = 0 := column_tangent H.inverse hs i y
  have hX (i) : length (g x) (X i) ≤ 2 := column_length H hsmall hs y i
  have hM (i) : length (g x) (M i) ≤ 2 * B :=
    (J_normal_le H hT hx (X i) (ht i)).trans
      ((mul_le_mul_of_nonneg_left (hX i) hb).trans_eq (mul_comm _ _))
  rw [add_assoc a _ (magnitude g (F.thetaArray g w) x * magnitude g T x)]
  refine planar_array (g x) N X G⁻¹ R (fun i j => J F g w T x (X i) (X j)) M
    (fun i => fderivWithin ℝ (trace g T) (F.S w) x (X i)) ha hb
    ((norm_nonneg _).trans (H.low.metric w s hs y)) (fun i j => (hi i j).1)
    (fun i j => (hi i j).2) hR ?_ ?_ ?_ ?_ ?_ (J_trace_normal H hT hsym hs y)
    (J_trace_tangent H hT hsym hs y)
  · intro Z i
    exact (form_le (hp x) Z (X i)).trans
      ((mul_le_mul (length_le_norm H.ambient x Z) (hX i) (Real.sqrt_nonneg _)
        (by positivity)).trans_eq (by ring))
  · exact fun _ _ ht hn => columns_control H hs y ht hn
  · intro i
    exact (scalar_tangent_le H hx (X i) (ht i) _).trans
      ((mul_le_mul_of_nonneg_left (hX i) ha).trans_eq (mul_comm _ _))
  · intro i
    have hh := form_le (hp x) (M i) N
    rw [show length (g x) N = 1 from normal_length H hx,mul_one] at hh
    exact hh.trans (hM i)
  · intro i j
    exact (form_le (hp x) (M i) (X j)).trans
      ((mul_le_mul (hM i) (hX j) (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring))

end Curvature.Initial.ForcedStrip.VectorTrace.Elliptic
