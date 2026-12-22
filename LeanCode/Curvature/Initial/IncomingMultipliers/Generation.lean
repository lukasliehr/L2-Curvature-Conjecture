import Curvature.Initial.IncomingMultipliers.Derivatives

/-!
# Generation of all state derivatives

Lemma 53.22 (`st:fd067-2:incoming`). The graph Hessian is
the sum of a weighted second form and the connection correction,
with their actual signs. All connection entries are linear in the
ambient metric derivatives. This supplies the differentiable state
needed for the two multiplier tests.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.IncomingMultipliers
open Parabolic.Graph (Field Ambient Label Plane Φ slope)
open Continuity (times)
open RicciCoordinates (Mat grad form)
open Sobolev (axis classicalGradient)
open ForcedStrip.Norms (Horizontal Represents size)
open Horizontal.FourierDerivative (part)
open PlanarMultipliers (Action)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


namespace Formula

variable {ι : Type} {P : Samples ι} {f g : ι → Scalar}

theorem add (hf : Formula P f) (hg : Formula P g) : Formula P (fun s y => f s y + g s y) := by
  have hh : ∀ i : Fin 2, Formula P (![f,g] i) := by
    intro i
    fin_cases i
    · exact hf
    exact hg
  simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using sum hh

theorem const_mul (hf : Formula P f) (a : ℝ) : Formula P (fun s y => a * f s y) :=
  .mul (F := fun _ => a) (fun _ _ => contDiffAt_const) hf

theorem neg (hf : Formula P f) : Formula P (fun s y => -f s y) := by
  simpa only [neg_one_mul] using hf.const_mul (-1)

theorem sub (hf : Formula P f) (hg : Formula P g) : Formula P (fun s y => f s y - g s y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end Formula

namespace Slice
open Parabolic.Graph (q X)
open RicciCoordinates (coord)
variable {A B : ℝ}

theorem tangent_smooth (i : Fin 2) (n : Fin 3) :
    Smooth (samples A B) (fun z => State.tangent i z n) :=
  fun _ _ => ((EuclideanSpace.proj (𝕜 := ℝ) n).contDiff.comp (State.tangent_smooth i)).contDiffAt

theorem q_smooth (n : Fin 3) : Smooth (samples A B) (fun z => q (State.tilt z) n) :=
  fun _ _ => ((EuclideanSpace.proj (𝕜 := ℝ) n).contDiff.comp State.q_smooth).contDiffAt

theorem inverse_smooth (n m : Fin 3) : Smooth (samples A B) (fun z => (State.read z)⁻¹ n m) :=
  fun z hz => (coord n m).contDiff.contDiffAt.comp z (State.inverse_smooth hz)

theorem christoffel (k i j : Fin 3) :
    Formula (samples A B) (fun s y =>
      RicciCoordinates.G (s.metric y)⁻¹ (grad s.g (s.point y)) k i j) :=
  (Formula.sum (fun l => Formula.mul (inverse_smooth k l)
    (((dg_bound i j l).add (dg_bound j i l)).sub (dg_bound l i j)))).const_mul (1/2)

theorem connection (i j : Fin 2) :
    Formula (samples A B) (fun s y =>
      Parabolic.Graph.C (s.metric y) (grad s.g (s.point y)) (s.tilt y) i j) := by
  simp_rw [connection_expansion]
  exact Formula.sum fun k => Formula.mul (q_smooth k)
    (Formula.sum fun l => Formula.sum fun m => Formula.mul (tangent_smooth j m)
      (Formula.mul (tangent_smooth i l) (christoffel k l m)))

theorem second_form (i j : Fin 2) :
    Formula (samples A B) (fun s y => Parabolic.Graph.theta s.g s.f (s.atPoint y) i j) := by
  simp_rw [theta_expansion]
  exact Formula.sum fun n => Formula.sum fun m =>
    Formula.mul (tangent_smooth j n) (Formula.mul (tangent_smooth i m) (theta_bound m n))

theorem hessian (i j : Fin 2) :
    Formula (samples A B) (fun s y => Parabolic.Graph.hessian s.f (s.atPoint y) i j) := by
  have he (s : Slice A B) (y) : Parabolic.Graph.hessian s.f (s.atPoint y) i j =
      -State.weight (s.z y) * Parabolic.Graph.theta s.g s.f (s.atPoint y) i j -
      Parabolic.Graph.C (s.metric y) (grad s.g (s.point y)) (s.tilt y) i j :=
    ConnectionTrace.resolved s.pref.spatial_regular (s.inside y) s.data.metric s.data.positive i j
  simp_rw [he]
  have hw : Smooth (samples A B) (fun z => -State.weight z) :=
    fun _ hz => (State.weight_smooth hz).neg
  exact (Formula.mul hw (second_form i j)).sub (connection i j)

theorem generated : Generated (samples A B) := by
  intro i c
  rcases c with ⟨k,l⟩|j|_
  · change Formula (samples A B) (fun s y => along i (fun x => s.metric x k l) y)
    simp_rw [metric_derivative]
    exact Formula.sum fun n => Formula.mul (tangent_smooth i n) (dg_bound n k l)
  · change Formula (samples A B) (fun s y => along i (fun x => s.tilt x j) y)
    simp_rw [tilt_derivative]
    exact hessian i j
  · change Formula (samples A B) (fun s y => along i s.lapse y)
    simp_rw [lapse_derivative]
    exact Formula.sum fun n => Formula.mul (tangent_smooth i n) (v_bound n)

end Slice
end Curvature.Initial.IncomingMultipliers
