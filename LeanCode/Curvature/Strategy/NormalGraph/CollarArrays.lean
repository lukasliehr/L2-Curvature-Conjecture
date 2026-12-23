import Curvature.Optical.Lapse.Leaf.Norms
import Curvature.Strategy.CapSpaces.ClosedGraph
import Curvature.Strategy.CapSpaces.CollarGradient
import Curvature.Strategy.NormalGraph.Collars
import Curvature.Strategy.NormalGraph.ConnectionArrays

/-!
# Arrays and derivatives on a collar

For the callers of `st:fm039-2:reference-collars`. The Euclidean length of the derivatives of a
field of forms does not depend on the arrangement of the entries. Derivatives within a collar are
derivatives within the whole slab, and the coefficients of a collar cover are bounded on each of
its intervals.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.Strategy.NormalGraph
open Bel (ChartPoint)
open Coulomb (Mat₃)
open Coulomb.Window (BoundedPath)
open Harmonic (X)
open Optical (Lapse.slab)
open Optical.Lapse (Framed)
open Restart.Completed (arr₃ norm_arr₃_sq)
open Sobolev (axis classicalGradient)

section Entries

/-- The matrix of entries of a form in the Cartesian basis. -/
def cartesian : Chart.Form X →L[ℝ] Mat₃ := LinearMap.toContinuousLinearMap {
  toFun := fun B : Chart.Form X => Matrix.of fun i j => B (axis i) (axis j)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl }

theorem cartesian_apply (B : Chart.Form X) (i j : Fin 3) :
    cartesian B i j = B (axis i) (axis j) := rfl

/-- A linear isometry does not change the length of the gradient. -/
theorem gradient_isometry {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (A : V →L[ℝ] W) (hA : ∀ v, ‖A v‖ = ‖v‖) {f : X → V}
    {x : X} (hf : DifferentiableAt ℝ f x) :
    ‖classicalGradient (fun y => A (f y)) x‖ = ‖classicalGradient f x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Sobolev.gradient_norm_sq,Sobolev.gradient_norm_sq]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : classicalGradient (fun y => A (f y)) x l = A (classicalGradient f x l) :=
    DFunLike.congr_fun (A.hasFDerivAt.comp x hf.hasFDerivAt).fderiv (axis l)
  rw [h,hA]

variable {f : X → Chart.Form X} {x : X} (hf : DifferentiableAt ℝ f x)
include hf

/-- The square sum of all first derivatives of all entries. -/
theorem cartesian_gradient_sq : ‖classicalGradient (fun y => cartesian (f y)) x‖ ^ 2 =
    ∑ l, ∑ i, ∑ j, fderiv ℝ f x (axis l) (axis i) (axis j) ^ 2 := by
  rw [Sobolev.gradient_norm_sq]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : classicalGradient (fun y => cartesian (f y)) x l =
      cartesian (fderiv ℝ f x (axis l)) := by
    exact DFunLike.congr_fun (cartesian.hasFDerivAt.comp x hf.hasFDerivAt).fderiv (axis l)
  rw [h,← real_inner_self_eq_norm_sq,Coulomb.frobenius_inner]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (sq _).symm

/-- The three arrangements of the array of first derivatives have the same length. -/
theorem cartesian_gradient_norm :
    ‖classicalGradient (fun y => cartesian (f y)) x‖ = ‖arr₃ (fderiv ℝ f x)‖ ∧
      ‖classicalGradient (fun y => cartesian (f y)) x‖ = ‖formArray (fderiv ℝ f x)‖ := by
  refine ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_,
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  · rw [cartesian_gradient_sq hf,norm_arr₃_sq]
  · rw [cartesian_gradient_sq hf,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    have hb (i : Fin 3) : Harmonic.ExteriorChart.basis i = axis i := by
      simp [Harmonic.ExteriorChart.basis,axis]
    rw [← hb,← hb,← hb]
    rfl

end Entries

variable {S : ℝ} (B : Framed S)

theorem metricArray_eq (t : ℝ) : metricArray B t = fun x => cartesian (B.g (t,x)) := rfl

/-- The matrix of the second form. -/
theorem secondArray_eq (t : ℝ) (x : X) : secondArray B t x = cartesian (B.product.k (t,x)) := by
  ext i j
  exact (B.product_k (t,x) (axis i) (axis j)).symm

/-- The Cartesian matrix of the leaf metric. -/
theorem metricArray_matrix (t : ℝ) :
    metricArray B t = MetricWeights.matrix (B.leafMetric t) := by
  funext x
  ext i j
  have hb (i : Fin 3) : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i = axis i := by simp [axis]
  have h := Chart.gram_apply (B.g (t,x)) (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i j
  rw [hb,hb] at h
  exact h.symm

section Window

variable {B} {a b : ℝ}

/-- Derivatives within a collar are derivatives within the slab. -/
theorem windowDerivative_eq (hab : a < b) (hs : Icc a b ⊆ Icc 0 S) {Y : ChartPoint → ChartPoint}
    {z : ChartPoint} (hz : z ∈ Icc a b ×ˢ univ)
    (hY : DifferentiableWithinAt ℝ Y (Lapse.slab S) z) (u : ChartPoint) :
    windowDerivative B a b Y z u = B.derivative Y z u := by
  have hu : UniqueDiffWithinAt ℝ (Icc a b ×ˢ univ) z :=
    ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ) z hz
  have h : fderivWithin ℝ Y (Icc a b ×ˢ univ) z = fderivWithin ℝ Y (Lapse.slab S) z :=
    (hY.hasFDerivWithinAt.mono (prod_mono_left hs)).fderivWithin hu
  rw [windowDerivative,h]
  rfl

theorem Collar.first_path (C : Collar B a b) : BoundedPath a b 0 1 (metricArray B) := by
  obtain ⟨F,hF,he⟩ := C.bounded_metric 1
  refine ⟨F,?_,he⟩
  unfold Connection.Buffer.Path at hF ⊢
  split_ifs at hF ⊢ with h
  · exact contDiff_const
  · exact hF.of_le (by simp)

end Window

namespace CollarCover

variable {B} (C : CollarCover B)

theorem subset (j : Fin C.N) : Icc (C.a j) (C.b j) ⊆ Icc 0 S := by
  rw [← C.cover]
  exact subset_iUnion (fun j => Icc (C.a j) (C.b j)) j

include C in
/-- The lapse lies in `(0,1]` on the slab. -/
theorem lapse_mem {z : ChartPoint} (hz : z ∈ Lapse.slab S) : 0 < B.n z ∧ B.n z ≤ 1 := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp (C.cover ▸ hz.1 : z.1 ∈ ⋃ j, Icc (C.a j) (C.b j))
  have h := (C.collar j).lapse z.1 hj z.2
  exact ⟨(C.collar j).c_pos.trans_le h.1,h.2⟩

include C in
/-- Lemma `st:fd039-1:collar-gradient` for the metric of a collar cover. -/
theorem gradient_bounds {B₂ : ℝ} (h₂ : ∀ t ∈ Icc 0 S,
      eLpNorm (classicalGradient (metricArray B t)) 2 volume ≤ ENNReal.ofReal B₂) :
    let D := ⨆ t ∈ Icc 0 S, eLpNorm (classicalGradient (metricArray B t)) ⊤ volume
    D < ⊤ ∧ ⨆ t ∈ Icc 0 S, eLpNorm (classicalGradient (metricArray B t)) 3 volume ≤
      ENNReal.ofReal B₂ ^ (2/3:ℝ) * D ^ (1/3:ℝ) :=
  CapSpaces.collar_gradient C.lt C.cover (fun j => (C.collar j).first_path) h₂

end CollarCover

end Curvature.Strategy.NormalGraph
