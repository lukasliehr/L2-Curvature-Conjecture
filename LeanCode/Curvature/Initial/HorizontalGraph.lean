import Curvature.Initial.HorizontalGraph.Coefficients
import Curvature.Initial.HorizontalGraph.Symbols

/-!
# Geometric and multiplier inputs for horizontal calculus

Lemma `st:fd062-2:products`. No angular regularity of the phase is
needed. The chart and orientation are those of the given trial
prefix at one direction. Use the same constant at every time,
including the incoming and outgoing planar faces.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.HorizontalGraph
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ slope metric horizontal)
open RicciCoordinates (Mat form)
open Sobolev (axis)
open Local (rotate)
open Continuity (times box)
open ForcedStrip (Phase)
open HorizontalCalculus (Coeff LeafData symbols)
open StripParabolic.Transport (position)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open FirstOrder.Metric (metricCost)

def constant (C : ℝ) := max (9 * IncomingAll.constant C) (54 * metricCost C)

theorem constant_one (C : ℝ) : 1 ≤ constant C :=
  (show 1 ≤ 9 * IncomingAll.constant C by linarith [IncomingAll.constant_one C]).trans
    (le_max_left ..)

theorem enlarged (C : ℝ) : IncomingAll.constant C ≤ constant C :=
  (show IncomingAll.constant C ≤ 9 * IncomingAll.constant C by
    linarith [IncomingAll.constant_one C]).trans (le_max_left ..)

variable {C ε d : ℝ} {g k : Field} {F : Phase} {w : Sphere} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    (H : TrialPrefix C ε g k (F.Q w) u 2 d) (he : EqOn (F.f w) u.solution.f (box 2))

variable (hs : d^2 * ε ≤ 1) {s : ℝ} (ht : s ∈ times 2)
include H he hs ht

theorem lower (i j : Fin 3) : Coeff (fun y => g (F.X w (s,y)) i j) (constant C) := by
  let V := fun y => rotate (F.Q w) g (Φ u.solution.f (s,y))
  have hm := (IncomingAll.estimates H hs).multipliers.metric s ht
  have hh (y) : g (F.X w (s,y)) = F.Q w * V y * (F.Q w)ᵀ := by
    rw [position he (show (s,y) ∈ box 2 from ⟨ht,trivial⟩)]
    exact matrix_eq _ (F.orthogonal w) _ _
  simp_rw [hh]
  exact enlarge (matrix (F.orthogonal w) (V := V) (fun i j => of_bound (hm i j)) i j)
    (le_max_left ..)

theorem upper (i j : Fin 3) : Coeff (fun y => (g (F.X w (s,y)))⁻¹ i j) (constant C) := by
  let V := fun y => (rotate (F.Q w) g (Φ u.solution.f (s,y)))⁻¹
  have hm := (IncomingAll.estimates H hs).multipliers.inverse s ht
  have hh (y) : (g (F.X w (s,y)))⁻¹ = F.Q w * V y * (F.Q w)ᵀ := by
    rw [position he (show (s,y) ∈ box 2 from ⟨ht,trivial⟩)]
    exact matrix_inv _ (F.orthogonal w) _ _
  simp_rw [hh]
  exact enlarge (matrix (F.orthogonal w) (V := V) (fun i j => of_bound (hm i j)) i j)
    (le_max_left ..)

theorem column (i : Fin 2) (j : Fin 3) :
    Coeff (fun y => F.push w s y (axis i) j) (constant C) := by
  have hm := (IncomingAll.estimates H hs).multipliers.X s ht i
  simp_rw [push he ht]
  exact enlarge (vector (F.orthogonal w)
    (v := fun y => Parabolic.Graph.X (slope u.solution.f (s,y)) i)
    (fun k => of_bound (hm k)) j)
      ((show 3 * IncomingAll.constant C ≤ 9 * IncomingAll.constant C by
        linarith [IncomingAll.constant_one C]).trans (le_max_left ..))

omit he hs ht in
theorem leafData (hs : d^2 * ε ≤ 1) (he : EqOn (F.f w) u.solution.f (box 2))
    {s : ℝ} (ht : s ∈ times 2) : LeafData (constant C) ε d g F w s := by
  have ho := enlarged C
  have hm := (IncomingAll.estimates H hs).multipliers.enlarge H.positive.le ho
  have hc := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (show 54 * metricCost C ≤ constant C from le_max_right ..) H.positive.le)
  refine ⟨ht,constant_one _,⟨H.positive,H.prepared.unit_size⟩,H.prepared.positive,
    H.prepared.metric,H.prepared.bounds,?_,?_,smooth_u H he,regular H he,lower H he hs ht,
    upper H he hs ht,?_,column H he hs ht,?_,?_,?_,?_,
    (symbol_lp H he ht (.inl rfl)).trans hc,(symbol_lp H he ht (.inr rfl)).trans hc,
    symbol_top H he ht⟩
  · intro y
    rw [slope_eq he ht]
    exact H.slope (s,y) ⟨ht,trivial⟩
  · intro y
    rw [rho_eq H he ht]
    exact H.measures.rho_bounds _ ⟨ht,trivial⟩
  · intro i j
    rw [gamma_eq H he ht]
    exact of_bound (hm.gamma_inv s ht i j)
  · rw [funext (rho_eq H he ht)]
    exact of_bound (hm.rho s ht)
  · rw [funext (rho_eq H he ht)]
    exact of_bound (hm.rho_inv s ht)
  · have hh (y : Plane) := (normal_lapse H he (show (s,y) ∈ box 2 from ⟨ht,trivial⟩)).1
    simp_rw [hh]
    exact of_bound (hm.lapse s ht)
  intro i
  have hh (y : Plane) := drift H he (show (s,y) ∈ box 2 from ⟨ht,trivial⟩)
  simp_rw [hh]
  exact of_bound (hm.B s ht i).neg

end Curvature.Initial.HorizontalGraph
