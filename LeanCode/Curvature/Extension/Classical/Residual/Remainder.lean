import Curvature.Extension.Classical.Residual.FirstOrder
import Curvature.Extension.Classical.Residual.Smooth

/-!
# Identifying the remainder of each Cartesian contraction

The constant inverse-metric slots give exactly the linear contractions.
Each remaining summand contains either a pair of first-order factors
or a decaying coefficient times a source. The weak derivative of the
trace correction is treated before forming the divergence.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

namespace Curvature.Extension.Classical.Residual

attribute [local instance] inputSpace correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 550000

theorem traceRest_estimate : FirstOrder traceRest := by
  unfold traceRest
  apply FirstOrder.sum
  intro i
  apply FirstOrder.sum
  intro j
  exact FirstOrder.prodAT (regular_inverseEntry i j) (regular_wEntry i j) scalarMul

theorem traceFull_estimate : FirstOrder traceFull :=
  traceRest_estimate.congr fun y hy => by rw [traceFull, trace_correction hy, zero_add]

theorem tracePart_estimate : FirstOrder tracePart := by
  have ha := traceFull_estimate.map (ContinuousLinearMap.toSpanSingleton ℝ eSym)
  have hb := FirstOrder.prodAT regular_h regular_traceFull scaleSym
  exact ha.add hb

theorem k_matches (i l j : Spatial) :
    Matches (fun y => dT ℝ i (kEntry l j y)) (fun y => dT ℝ i (wEntry l j y)) := by
  have ha := ((tracePart_estimate.map (entry l j)).smul (-(1/3):ℝ)).derivative i
  refine ha.congr fun y _ => ?_
  simp only [kEntry, wEntry, k, map_sub, map_smul, neg_smul, map_neg]
  abel

theorem connection_rest (a i j : Spatial) :
    FirstOrder (fun y => connection a i j y - flatConnection a i j y) := by
  have h : FirstOrder (fun y =>
      ∑ l, mulAT scalarMul (inverseEntry a l y) (lower l i j y)) :=
    FirstOrder.sum (w := fun l y => mulAT scalarMul (inverseEntry a l y) (lower l i j y))
      (fun l => FirstOrder.prodAT (regular_inverseEntry a l) (regular_lower l i j) scalarMul)
  apply (h.smul (1/2:ℝ)).congr
  intro y _
  simp only [connection, liftT, flatConnection, Finset.sum_add_distrib,
    δ_sum a (fun l => lower l i j y), smul_add, add_sub_cancel_left]

theorem connection_matches (t a i j : Spatial) :
    Matches (fun y => dT ℝ t (connection a i j y))
      (fun y => dT ℝ t (flatConnection a i j y)) :=
  ((connection_rest a i j).derivative t).congr fun _ _ => map_sub (dT ℝ t) _ _

theorem ricci_matches (l j : Spatial) : Matches (ricciEntry l j) (flatRicci l j) := by
  unfold ricciEntry flatRicci
  apply Matches.add_quad
  · apply Matches.sum
    intro i
    exact (connection_matches i i j l).sub (connection_matches j i i l)
  · apply Quadratic.sum
    intro i
    apply Quadratic.sum
    intro a
    exact (Quadratic.prodTT (regular_connection i i a) (regular_connection a j l) scalarMul).sub
      (Quadratic.prodTT (regular_connection i j a) (regular_connection a i l) scalarMul)

theorem scalar_matches : Matches scalar (fun y => scalarLinear (h y)) := by
  have he (y : Input) : scalarLinear (h y) =
      ∑ l, ∑ j, δ l j • flatRicci l j y := by
    rw [← flat_scalar]
    exact Finset.sum_congr rfl fun l _ => (δ_sum l (fun j => flatRicci l j y)).symm
  simp only [he]
  unfold scalar
  apply Matches.sum
  intro l
  apply Matches.sum
  intro j
  exact (ricci_matches l j).lift (regular_ricci l j) inverseEntry regular_inverseEntry l j

theorem liftZ_quadratic {u : Input → Z ℝ} (hu : Regular τ u) (hq : Quadratic u) (i j : Spatial) :
    Quadratic (fun y => liftZ i j y (u y)) :=
  (hq.smul _).add (Quadratic.prodAZ (regular_inverseEntry i j) hu scalarMul)

theorem square_estimate : Quadratic square := by
  unfold square
  apply Quadratic.sum
  intro i
  apply Quadratic.sum
  intro a
  apply Quadratic.sum
  intro j
  apply Quadratic.sum
  intro b
  have h := regular_times (regular_kEntry i j) (regular_kEntry a b)
  have hq := Quadratic.prodTT (regular_kEntry i j) (regular_kEntry a b) scalarMul
  exact liftZ_quadratic (regular_liftZ j b h) (liftZ_quadratic h hq j b) i a

theorem covariant_matches (i l j : Spatial) :
    Matches (covariant i l j) (fun y => dT ℝ i (wEntry l j y)) := by
  unfold covariant
  apply Matches.sub_quad (k_matches i l j)
  apply Quadratic.sum
  intro a
  exact (Quadratic.prodTT (regular_connection a i l) (regular_kEntry a j) scalarMul).add
    (Quadratic.prodTT (regular_connection a i j) (regular_kEntry l a) scalarMul)

theorem momentum_matches (j : Spatial) :
    Matches (momentum j) (fun y => vectorLinear j (W y)) := by
  have he (y : Input) : vectorLinear j (W y) =
      ∑ i, ∑ l, δ i l • dT ℝ i (wEntry l j y) := by
    rw [← flat_vector]
    exact Finset.sum_congr rfl fun i _ => (δ_sum i (fun l => dT ℝ i (wEntry l j y))).symm
  simp only [he]
  unfold momentum
  apply Matches.sum
  intro i
  apply Matches.sum
  intro l
  exact (covariant_matches i l j).lift (regular_covariant i l j) inverseEntry regular_inverseEntry i l

theorem vector_matches : Matches (fun y => assembleZ (fun j => momentum j y))
    (fun y => momentumLinear (W y)) := by
  simp only [momentumLinear_apply, assembleZ]
  apply Matches.sum
  intro j
  exact (momentum_matches j).map (ContinuousLinearMap.toSpanSingleton ℝ (Sobolev.axis j))

theorem quadratic_first : Quadratic (fun y => (F y).fst) := by
  have hq := (scalar_matches.sub_quad square_estimate).remainder.smul (-1)
  apply hq.congr
  intro y hy
  rw [h_correction hy, neg_one_smul, neg_sub]
  rfl

theorem quadratic_second : Quadratic (fun y => (F y).snd) := by
  have hq := vector_matches.remainder.smul (-1)
  apply hq.congr
  intro y hy
  rw [W_correction hy, neg_one_smul, neg_sub]
  rfl

end Curvature.Extension.Classical.Residual
