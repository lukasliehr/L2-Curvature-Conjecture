import Curvature.Initial.AngularDecay.Algebra

/-!
# Vector and operator forms of rapid convergence

Reconstruct a linear first derivative from its values on a fixed
basis, in both the ambient Cartesian and graph coordinates.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.AngularDecay
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box)
open ForcedStrip (Phase Direction S2 Regular JointRegular AmbientTensor)
open Sobolev (axis)
open RicciCoordinates (Mat form field)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {f f' : Space → V} {a a' : ℝ → V} {u : Space → E} {b : ℝ → E} {n : ℕ}

namespace Fast

theorem apply (h : Fast f a) {φ : V → E} (hφ : ContDiff ℝ ∞ φ) :
    Fast (fun p => φ (f p)) (fun t => φ (a t)) := h.map hφ.contDiffAt

theorem linear (h : Fast f a) (L : V →L[ℝ] E) :
    Fast (fun p => L (f p)) (fun t => L (a t)) := h.apply L.contDiff

theorem add (h : Fast f a) (h' : Fast f' a') :
    Fast (fun p => f p + f' p) (fun t => a t + a' t) :=
  (h.pair h').apply (contDiff_fst.add contDiff_snd)

theorem sub (h : Fast f a) (h' : Fast f' a') :
    Fast (fun p => f p - f' p) (fun t => a t - a' t) :=
  (h.pair h').apply (contDiff_fst.sub contDiff_snd)

theorem smul {r : Space → ℝ} {s : ℝ → ℝ} (hr : Fast r s) (h : Fast f a) :
    Fast (fun p => r p • f p) (fun t => s t • a t) :=
  (hr.pair h).apply (contDiff_fst.smul contDiff_snd)

theorem mul {r r' : Space → ℝ} {s s' : ℝ → ℝ} (hr : Fast r s) (hr' : Fast r' s') :
    Fast (fun p => r p * r' p) (fun t => s t * s' t) :=
  (hr.pair hr').apply (contDiff_fst.mul contDiff_snd)

theorem clm_apply {L : Space → V →L[ℝ] E} {M : ℝ → V →L[ℝ] E}
    (hL : Fast L M) (h : Fast f a) :
    Fast (fun p => L p (f p)) (fun t => M t (a t)) :=
  (hL.pair h).apply (contDiff_fst.clm_apply contDiff_snd)

theorem clm_comp {L : Space → E →L[ℝ] G} {M : ℝ → E →L[ℝ] G}
    {L' : Space → V →L[ℝ] E} {M' : ℝ → V →L[ℝ] E} (hL : Fast L M) (hL' : Fast L' M') :
    Fast (fun p => (L p).comp (L' p)) (fun t => (M t).comp (M' t)) :=
  (hL.pair hL').apply (contDiff_fst.clm_comp contDiff_snd)

theorem sum {ι : Type*} (s : Finset ι) {U : ι → Space → V} {A : ι → ℝ → V}
    (h : ∀ i, Fast (U i) (A i)) :
    Fast (fun p => ∑ i ∈ s, U i p) (fun t => ∑ i ∈ s, A i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem euclidean {ι : Type*} [Fintype ι]
    {U : Space → EuclideanSpace ℝ ι} {A : ℝ → EuclideanSpace ℝ ι}
    (h : ∀ i, Fast (fun p => U p i) (fun t => A t i)) : Fast U A := by
  classical
  let e := EuclideanSpace.basisFun ι ℝ
  have he (v : EuclideanSpace ℝ ι) : (∑ i, v i • e i) = v := by
    simpa only [e,EuclideanSpace.basisFun_repr] using e.sum_repr v
  have hh := sum Finset.univ (fun i => (h i).smul (const (e i)))
  simp only [he] at hh
  exact hh

theorem clm {L : Space → V →L[ℝ] E} {M : ℝ → V →L[ℝ] E} [FiniteDimensional ℝ V]
    (h : ∀ v, Fast (fun p => L p v) (fun t => M t v)) : Fast L M := by
  let e := Module.finBasis ℝ V
  let A (i) := ContinuousLinearMap.smulRightL ℝ V E ((e.coord i).toContinuousLinearMap)
  have he (T : V →L[ℝ] E) : (∑ i, A i (T (e i))) = T := by
    ext v
    rw [_root_.sum_apply]
    change (∑ i, e.repr v i • T (e i)) = T v
    simpa only [map_sum,map_smul] using congrArg T (e.sum_repr v)
  have hh := sum Finset.univ (fun i => (h (e i)).linear (A i))
  simp only [he] at hh
  exact hh

end Fast

def horizontal (f : Space → V) (x : Space) :=
  (fderiv ℝ f x).comp (ContinuousLinearMap.inr ℝ ℝ Label)
def turn (f : Space → V) := diff (1,0) f

theorem Fast.horizontal (h : Fast f a) : Fast (horizontal f) (fun _ => 0) := by
  apply Fast.clm
  intro v
  refine (h.deriv (0,v)).right (.of_forall fun t => ?_)
  simp [refDiff]

theorem Fast.turn (h : Fast f a) : Fast (turn f) (_root_.deriv a) := h.deriv (1,0)

end Curvature.Initial.AngularDecay
