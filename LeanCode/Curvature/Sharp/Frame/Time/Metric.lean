import Curvature.Sharp.Frame.Time.Coordinates

/-!
# Time variation of the metric in the coordinate basis

Metric compatibility removes the differentiated metric tensor
inside the double contraction. Both fixed vector slots contribute
their own connection term.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame

variable {K T t : ℝ} {p q p' q' : ℕ}
open SlabField

namespace Slab

variable (A : Slab K T)

theorem lower_metric (Y : SlabField 1 0) (t : ℝ) (x : X) (b : Fin 2) :
    lower (down A.timeMetric Y) (t,x) b =
      ∑ a, (A.P t).g x (basis a) (basis b) * upper Y (t,x) a := by
  rw [lower,down_components]
  refine Finset.sum_congr rfl fun a _ => congrArg (· * _) ?_
  rw [timeMetric,Tensor.components_eq_evaluate]
  erw [Tensor.ofBilinear_apply]
  rfl

theorem lower_metric_coordinate (t : ℝ) (x : X) (a b : Fin 2) :
    lower (down A.timeMetric (coordinate a)) (t,x) b =
      (A.P t).g x (basis a) (basis b) := by
  simp [A.lower_metric,upper_coordinate]

end Slab

namespace TimeConnection

variable {A : Slab K T} (D : TimeConnection A)

theorem metric_derivative (ht : t ∈ Icc 0 T) (x : X) (a b : Fin 2) :
    HasDerivWithinAt (fun s => (A.P s).g x (basis a) (basis b))
      (∑ i, ((A.P t).g x (basis i) (basis b) * D.matrix t x i a +
        (A.P t).g x (basis a) (basis i) * D.matrix t x i b)) (Icc 0 T) t := by
  let U := down A.timeMetric (coordinate a)
  have hu : Smooth T U := A.smooth_timeMetric.down (smooth_coordinate a)
  have he : D.D U (t,x) = down A.timeMetric (D.D (coordinate a)) (t,x) := by
    unfold U
    rw [D.down_rule A.smooth_timeMetric (smooth_coordinate a) ht]
    simp [down,SlabField.contract,SlabField.product,D.metric _ ht,Tensor.product]
  have h := D.scalar (hu.down (smooth_coordinate b)) t ht x
  rw [D.down_rule hu (smooth_coordinate b) ht,map_add,pairing_down_coordinate,pairing_down] at h
  have ha : lower (D.D U) (t,x) b = lower (down A.timeMetric (D.D (coordinate a))) (t,x) b :=
    congrArg (fun F => Tensor.components basis 0 1 F (Fin.elim0,single b)) he
  rw [ha,A.lower_metric] at h
  simp only [U,pairing_down_coordinate,A.lower_metric_coordinate] at h
  rw [Finset.sum_add_distrib]
  exact h

theorem metric_formula (ht : t ∈ Icc 0 T) (x : X) (a b : Fin 2) :
    derivWithin (fun s => (A.P s).g x (basis a) (basis b)) (Icc 0 T) t =
      ∑ i, ((A.P t).g x (basis i) (basis b) * D.matrix t x i a +
        (A.P t).g x (basis a) (basis i) * D.matrix t x i b) :=
  (D.metric_derivative ht x a b).derivWithin (uniqueDiffOn_Icc A.time.1 _ ht)

end TimeConnection
end Curvature.Sharp.Frame
