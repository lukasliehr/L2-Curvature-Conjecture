import Curvature.Extension.Classical.Residual.Realization

/-!
# Projection onto the metric trace-free second form

The correction and seed are added before projection. The inverse
coefficient is split into its constant and decaying parts, so all
pointwise products are represented by bounded operations on classes.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

noncomputable section

namespace Curvature.Extension.Classical.Residual

open Weighted

attribute [local instance] inputSpace correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

def scalarMul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ

def inverseEntry (i j : Spatial) (y : Input) : A ℝ :=
  mapA (EuclideanSpace.proj (i,j)) (inverse y)

def hEntry (i j : Spatial) (y : Input) : A ℝ := mapA (entry i j) (h y)

def wEntry (i j : Spatial) (y : Input) : T ℝ := mapT (entry i j) (W y)

def traceRest (y : Input) : T ℝ :=
  ∑ i, ∑ j, mulAT scalarMul (inverseEntry i j y) (wEntry i j y)

def traceFull (y : Input) : T ℝ := mapT traceSym (W y) + traceRest y

def scaleSym : Sym →L[ℝ] ℝ →L[ℝ] Sym := (ContinuousLinearMap.lsmul ℝ ℝ).flip

def tracePart (y : Input) : T Sym :=
  mapT (ContinuousLinearMap.toSpanSingleton ℝ eSym) (traceFull y) +
    mulAT scaleSym (h y) (traceFull y)

def k (y : Input) : T Sym := W y - (1/3:ℝ) • tracePart y

def kEntry (i j : Spatial) (y : Input) : T ℝ := mapT (entry i j) (k y)

def J (y : Input) : P := WithLp.toLp 2 (h y, k y)

def sumField (y : Input) (x : X) : Sym := y.snd.snd.repr x + y.fst.val.snd.repr x

theorem realizes_W (y : Input) : Realizes (W y) (sumField y) :=
  on_volume (Space.repr_add y.snd.snd y.fst.val.snd)

theorem realizes_inverseEntry (i j : Spatial) (y : Input) :
    Realizes (inverseEntry i j y)
      (fun x => entries ((inverse y).representative x) i j) :=
  (realizes_A _).congr (fun x => congrFun (mapA_rep (EuclideanSpace.proj (i,j)) (inverse y)) x)

theorem realizes_hEntry (i j : Spatial) (y : Input) :
    Realizes (hEntry i j y) (fun x => entries ((h y).representative x).val i j) :=
  (realizes_A _).congr (fun x => congrFun (mapA_rep (entry i j) (h y)) x)

theorem realizes_wEntry (i j : Spatial) (y : Input) :
    Realizes (wEntry i j y) (fun x => entries (sumField y x).val i j) :=
  (realizes_W y).map_T (entry i j)

theorem realizes_traceRest (y : Input) :
    Realizes (traceRest y) (fun x => ∑ i, ∑ j,
      entries ((inverse y).representative x) i j * entries (sumField y x).val i j) := by
  apply Realizes.sum
  intro i
  apply Realizes.sum
  intro j
  exact (realizes_inverseEntry i j y).prodAT (realizes_wEntry i j y) scalarMul

private theorem trace_sum (U : MatArray) (V : Sym) :
    traceSym V + (∑ i, ∑ j, entries U i j * entries V.val i j) =
      ∑ i, ∑ j, (1 + entries U) i j * entries V.val i j := by
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  change trace V.val = _
  rw [trace_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.one_apply]

def rawTrace (y : Input) (x : X) : ℝ :=
  ∑ i, ∑ j, (metric y.fst y.snd x)⁻¹ i j * entries (sumField y x).val i j

theorem realizes_traceFull {y : Input} (hy : y ∈ ball (0 : Input) τ) :
    Realizes (traceFull y) (rawTrace y) := by
  apply (((realizes_W y).map_T traceSym).add (realizes_traceRest y)).congr
  intro x
  rw [rawTrace, inverse_eq hy]
  exact trace_sum _ _

theorem realizes_tracePart {y : Input} (hy : y ∈ ball (0 : Input) τ) :
    Realizes (tracePart y) (fun x => rawTrace y x • metricField y.fst y.snd x) := by
  have ht := realizes_traceFull hy
  apply ((ht.map_T (ContinuousLinearMap.toSpanSingleton ℝ eSym)).add
    ((realizes_A (h y)).prodAT ht scaleSym)).congr
  intro x
  rw [metricField_eq, smul_add]
  rfl

theorem realizes_k {y : Input} (hy : y ∈ ball (0 : Input) τ) :
    Realizes (k y) (fun x => sumField y x - (1/3:ℝ) • rawTrace y x • metricField y.fst y.snd x) :=
  (realizes_W y).sub ((realizes_tracePart hy).smul (1/3:ℝ))

theorem k_matrix {y : Input} (hy : y ∈ ball (0 : Input) τ) :
    matrixField (k y).repr =ᵐ[volume] joinedK y.fst y.snd := by
  filter_upwards [(realizes_k hy).ae] with x hx
  have he : entries (sumField y x).val = matrixField y.snd.snd.repr x +
      matrixField y.fst.val.snd.repr x := map_add entries _ _
  rw [matrixField, hx, smul_smul, joinedK, project, ← he]
  change entries ((sumField y x).val - ((1/3:ℝ) * rawTrace y x) •
    (metricField y.fst y.snd x).val) = _
  rw [map_sub, map_smul]
  rfl

theorem realizes_kEntry {y : Input} (hy : y ∈ ball (0 : Input) τ) (i j : Spatial) :
    Realizes (kEntry i j y) (fun x => joinedK y.fst y.snd x i j) := by
  refine (mapT_rep (entry i j) (k y)).trans ?_
  filter_upwards [k_matrix hy] with x hx
  exact congrArg (fun M => M i j) hx

end Curvature.Extension.Classical.Residual
