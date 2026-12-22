import Curvature.Initial.Incoming.Basic
import Curvature.Initial.PlanarMultipliers
import Curvature.Initial.ForcedStrip.Norms.Representative

/-!
# Multipliers of incoming graph coefficients

Lemma 53.22 (`st:fd067-2:incoming`). The first constant controls
the zeroth order size and all multiplier norms. The second controls
the sum of the half-order sizes of the two Cartesian derivatives.
For A and B both bounds carry the small factor.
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


abbrev Scalar := Plane → ℝ
abbrev embed (m : Scalar) := fun y => (m y : ℂ)

structure Bound (m : Scalar) (K J : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ m
  sup : ∀ y, |m y| ≤ K
  parts : ∑ i : Fin 2, size (1/2) (part i (embed m)) ≤ ENNReal.ofReal J
  action : ∀ r : ℝ, |r| ≤ 3/2 → Nonempty (Action (embed m) r K)

namespace Bound
variable {m : Scalar} {K J : ℝ} (h : Bound m K J)
include h

theorem enlarge {K' J' : ℝ} (hk : K ≤ K') (hj : J ≤ J') : Bound m K' J' :=
  ⟨h.smooth,fun y => (h.sup y).trans hk,h.parts.trans (ENNReal.ofReal_le_ofReal hj),
    fun r hr => (h.action r hr).elim fun A => A.enlarge hk⟩

omit h in
private theorem neg_rep {r : ℝ} {f : Plane → ℂ} {u : Horizontal r} (hf : Represents f u) :
    Represents (-f) (-u) := by
  simpa only [Finset.univ_unique,Finset.sum_singleton,neg_one_smul,neg_one_mul,Pi.neg_def]
    using Represents.sum (ι := Unit) (u := fun _ => u) (f := fun _ => f)
      (fun _ => hf) (fun _ => (-1:ℂ))

theorem neg : Bound (fun y => -m y) K J := by
  refine ⟨h.smooth.neg,fun y => (abs_neg _).trans_le (h.sup y),?_,?_⟩
  · refine (Finset.sum_le_sum fun i _ => ?_).trans h.parts
    have hh := (Finset.single_le_sum (f := fun j => size (1/2) (part j (embed m)))
      (fun _ _ => zero_le) (Finset.mem_univ i)).trans h.parts
    obtain ⟨u,hu⟩ := ForcedStrip.Norms.finite_iff.mp
      (hh.trans_lt ENNReal.ofReal_lt_top).ne
    have he : part i (embed (fun y => -m y)) = -part i (embed m) := by
      funext y
      have hm : embed (fun y => -m y) = fun y => -embed m y := funext fun _ => Complex.ofReal_neg _
      rw [hm,part,fderiv_fun_neg,neg_apply,Pi.neg_apply,part]
    rw [he,(neg_rep hu).size_eq,hu.size_eq,enorm_neg]
  · intro r hr
    obtain ⟨A⟩ := h.action r hr
    refine ⟨-A.op,?_,?_⟩
    · rw [norm_neg]
      exact A.bound
    intro f u hf hu
    have he : embed (fun y => -m y) * f = -(embed m * f) := by
      funext y
      simp [embed]
    rw [he,neg_apply]
    exact neg_rep (A.l2 hf hu)

end Bound

structure Result (b d ε : ℝ) (g : Field) (f dt : Label → ℝ) (K : ℝ) : Prop where
  metric : ∀ s ∈ times b, ∀ i j : Fin 3,
    Bound (fun y => g (Φ f (s,y)) i j) K (K * (d^2 * ε))
  inverse : ∀ s ∈ times b, ∀ i j : Fin 3,
    Bound (fun y => (g (Φ f (s,y)))⁻¹ i j) K (K * (d^2 * ε))
  X : ∀ s ∈ times b, ∀ i : Fin 2, ∀ j : Fin 3,
    Bound (fun y => Parabolic.Graph.X (slope f (s,y)) i j) K (K * (d^2 * ε))
  gamma : ∀ s ∈ times b, ∀ i j : Fin 2,
    Bound (fun y => Parabolic.Graph.metric g f (s,y) i j) K (K * (d^2 * ε))
  gamma_inv : ∀ s ∈ times b, ∀ i j : Fin 2,
    Bound (fun y => (Parabolic.Graph.metric g f (s,y))⁻¹ i j) K (K * (d^2 * ε))
  rho : ∀ s ∈ times b, Bound (fun y => Continuity.rho g f (s,y)) K (K * (d^2 * ε))
  rho_inv : ∀ s ∈ times b, Bound (fun y => (Continuity.rho g f (s,y))⁻¹) K (K * (d^2 * ε))
  lapse : ∀ s ∈ times b, Bound (fun y => Continuity.a g f dt (s,y)) K (K * (d^2 * ε))
  lapse_inv : ∀ s ∈ times b, Bound (fun y => (Continuity.a g f dt (s,y))⁻¹) K (K * (d^2 * ε))
  A : ∀ s ∈ times b, ∀ i j : Fin 2,
    Bound (fun y => ((Parabolic.Graph.metric g f (s,y))⁻¹ - 1) i j) (K * (d^2 * ε)) (K * (d^2 * ε))
  B : ∀ s ∈ times b, ∀ i : Fin 2,
    Bound (fun y => (Continuity.a g f dt (s,y) •
      Parabolic.Graph.horizontal (Parabolic.Graph.normal g f (s,y))) i) (K * (d^2 * ε)) (K * (d^2 * ε))

end Curvature.Initial.IncomingMultipliers
