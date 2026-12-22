import Curvature.Optical.Bootstrap.WeakRay.Geometry.Lists
import Curvature.Extension.Ball.Density.Approximation

/-!
# Mixed norms of the two kinds of product terms

For `st:fd112-2:weak-ray`, a derivative of a coframe column is
controlled in the spatial L² norm of its temporal supremum.
Pair this with the ray bound before taking the spatial norm.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.WeakRay.Columns

open Sharp (X time slab xt Q)
open Planar (strip)
open Sobolev (Gradient)

variable {s : ℝ} {E V W : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V]
    [NormedAddCommGroup W] {u : PlaneEvent → E} {v : PlaneEvent → V} {w : PlaneEvent → W}

theorem mixed_le {b : ℝ} (p q : ℝ≥0∞)
    (h : ∀ z ∈ strip s, ‖u z‖ ≤ b * ‖v z‖) :
    xt s p q u ≤ ENNReal.ofReal b * xt s p q v := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := b.toNNReal) (.of_forall fun x => ?_) _
  rw [enorm_eq_self,enorm_eq_self]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => h (t,x) (ClosedData.mem ht)) _

theorem measurable (hf : ContinuousOn u (strip s)) :
    AEStronglyMeasurable u (slab s) := by
  rw [Sharp.slab_closed]
  exact hf.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)

theorem product (hs : 0 < s) (hu : ContinuousOn u (strip s))
    (hv : ContinuousOn v (strip s)) (hw : ContinuousOn w (strip s))
    (h : ∀ z ∈ strip s, ‖w z‖ ≤ ‖u z‖ * ‖v z‖) :
    eLpNorm w 2 (slab s) ≤ xt s 2 ⊤ u * Q s v := by
  have he : xt s 2 ⊤ u = eLpNorm (RaySup.maximum s (fun z => ‖u z‖)) 2 volume := by
    rw [← RaySup.xt_eq hs hu.norm]
    simp only [xt,eLpNorm_norm]
  rw [← Sharp.xt_two (measurable hw),he,mul_comm]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _
    (RaySup.maximum_measurable hs hu.norm).aestronglyMeasurable ?_
  filter_upwards [enorm_ae_le_eLpNormEssSup
    (fun x => eLpNorm (fun t => v (t,x)) 2 (time s)) volume] with x hx
  rw [enorm_eq_self] at hx
  rw [enorm_eq_self,enorm_eq_self,mul_comm]
  refine le_trans ?_ (mul_le_mul_right hx _)
  have hc : AEStronglyMeasurable (fun t => v (t,x)) (time s) :=
    (RaySup.ray hv x).aestronglyMeasurable measurableSet_Icc
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ hc ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (h (t,x) (ClosedData.mem ht))).trans ?_
  rw [ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm,ofReal_norm]
  exact mul_le_mul_left ((enorm_norm (u (t,x))).ge.trans
    (RaySup.maximum_ge ht x (fun z => ‖u z‖))) _

theorem gradient_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedSpace ℝ E] {G : α → Gradient 2 E} {B : ℝ≥0∞}
    (hm : ∀ i, AEStronglyMeasurable (fun x => G x i) μ)
    (hb : ∀ i, eLpNorm (fun x => G x i) 2 μ ≤ B) :
    eLpNorm G 2 μ ≤ B+B := by
  let f (i : Fin 2) (x : α) := ‖G x i‖
  refine le_trans (b := eLpNorm (f 0 + f 1) 2 μ) (eLpNorm_mono fun x => ?_) ?_
  · rw [Pi.add_apply,Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (Extension.Ball.Density.norm_gradient_le_sum (G x)).trans_eq (Fin.sum_univ_two _)
  refine (eLpNorm_add_le (hm 0).norm (hm 1).norm (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
  rw [eLpNorm_norm,eLpNorm_norm]
  exact add_le_add (hb 0) (hb 1)

end Curvature.Optical.Bootstrap.WeakRay.Columns
