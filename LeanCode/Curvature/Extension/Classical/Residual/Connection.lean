import Curvature.Extension.Classical.Residual.Projection

/-!
# Christoffel symbols and the first weak derivatives of the metric

Each inverse metric entry acts by a constant multiplier plus the
product with its decaying correction. The formulas for the connection
therefore live in the first-order space.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

noncomputable section

namespace Curvature.Extension.Classical.Residual

open Weighted

attribute [local instance] inputSpace correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

def δ (i j : Spatial) : ℝ := (1 : Matrix3) i j

theorem δ_eq (i j : Spatial) : δ i j = if i = j then 1 else 0 := Matrix.one_apply

def liftT (i j : Spatial) (y : Input) (u : T ℝ) : T ℝ :=
  δ i j • u + mulAT scalarMul (inverseEntry i j y) u

def liftZ (i j : Spatial) (y : Input) (u : Z ℝ) : Z ℝ :=
  δ i j • u + mulAZ scalarMul (inverseEntry i j y) u

variable {y : Input}

theorem realizes_liftT (hy : y ∈ ball (0 : Input) τ) (i j : Spatial)
    {u : T ℝ} {a : X → ℝ} (hu : Realizes u a) :
    Realizes (liftT i j y u) (fun x => (metric y.fst y.snd x)⁻¹ i j * a x) := by
  apply ((hu.smul (δ i j)).add
    ((realizes_inverseEntry i j y).prodAT hu scalarMul)).congr
  intro x
  rw [inverse_eq hy, Matrix.add_apply, add_mul]
  rfl

theorem realizes_liftZ (hy : y ∈ ball (0 : Input) τ) (i j : Spatial)
    {u : Z ℝ} {a : X → ℝ} (hu : Realizes u a) :
    Realizes (liftZ i j y u) (fun x => (metric y.fst y.snd x)⁻¹ i j * a x) := by
  apply ((hu.smul (δ i j)).add
    ((realizes_inverseEntry i j y).prodAZ hu scalarMul)).congr
  intro x
  rw [inverse_eq hy, Matrix.add_apply, add_mul]
  rfl

def dh (i j l : Spatial) (y : Input) : T ℝ := dA ℝ i (hEntry j l y)

def lower (l i j : Spatial) (y : Input) : T ℝ :=
  dh i j l y + dh j i l y - dh l i j y

def connection (a i j : Spatial) (y : Input) : T ℝ :=
  (1/2:ℝ) • ∑ l, liftT a l y (lower l i j y)

theorem metric_apply (y : Input) (x : X) (j l : Spatial) :
    metric y.fst y.snd x j l = δ j l + entries ((h y).representative x).val j l := by
  have he := (congrArg (fun q : Sym => entries q.val) (metricField_eq y x)).trans
    (metric_entries_eq _)
  exact congrArg (fun M => M j l) he

theorem metric_derivative (y : Input) (i j l : Spatial) :
    HasPartial i (fun x => metric y.fst y.snd x j l) ∧
      Realizes (dh i j l y) (weakD i (fun x => metric y.fst y.snd x j l)) := by
  simp only [metric_apply]
  exact (realizes_hEntry j l y).derivative_A (δ j l) i

theorem realizes_connection (hy : y ∈ ball (0 : Input) τ) (a i j : Spatial) :
    Realizes (connection a i j y) (christoffel weakD (metric y.fst y.snd) a i j) := by
  unfold connection christoffel
  apply Realizes.smul
  apply Realizes.sum
  intro l
  exact realizes_liftT hy a l
    (((metric_derivative y i j l).2.add (metric_derivative y j i l).2).sub
      (metric_derivative y l i j).2)

theorem weak_data (hy : y ∈ ball (0 : Input) τ) : WeakConstraintData y.fst y.snd where
  positive := (elliptic hy).positive
  metric_partial i j l := (metric_derivative y i j l).1
  connection_first i j l := ((realizes_connection hy i j l).derivative_T i).1
  connection_second i j l := ((realizes_connection hy i i l).derivative_T j).1
  second_partial i l j := ((realizes_kEntry hy l j).derivative_T i).1

end Curvature.Extension.Classical.Residual
