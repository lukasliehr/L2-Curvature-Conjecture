import Curvature.Extension.Classical.Residual.Inverse

/-!
# Pointwise trace of the projected second form

On the entire small ball the inverse is the ordinary matrix inverse
at every spatial point, so the trace identity holds pointwise even
for an arbitrary choice of the second input representative.
-/

open Filter MeasureTheory Metric Set
open scoped Matrix.Norms.Frobenius

noncomputable section

namespace Curvature.Extension.Classical.Residual

theorem project_trace {g : Matrix3} (hg : g.PosDef) (hs : g.IsSymm) (W : Matrix3) :
    (∑ i, ∑ j, g⁻¹ i j * project g W i j) = 0 := by
  let c := (1/3:ℝ) * (∑ i, ∑ j, g⁻¹ i j * W i j)
  have he (i : Spatial) : ∑ j, g⁻¹ i j * g i j = 1 := by
    calc
      _ = (g⁻¹ * g) i i := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun j _ => congrArg (g⁻¹ i j * ·) (hs.apply j i)
      _ = 1 := by rw [Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),
        Matrix.one_apply_eq]
  have h (i : Spatial) : ∑ j, g⁻¹ i j * project g W i j = (∑ j, g⁻¹ i j * W i j) - c := by
    calc
      _ = ∑ j, (g⁻¹ i j * W i j - c * (g⁻¹ i j * g i j)) :=
        Finset.sum_congr rfl fun j _ => by
          change g⁻¹ i j * (W i j - c * g i j) = _
          ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, he i, mul_one]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show (Fintype.card Spatial : ℝ) = 3 by simp [Spatial]]
  unfold c
  ring

theorem metricTrace_joinedK {y : Input} (hy : y ∈ ball (0 : Input) τ) (x : X) :
    metricTrace (metric y.fst y.snd) (joinedK y.fst y.snd) x = 0 :=
  project_trace ((elliptic hy).positive x (mem_univ _))
    ((mem_Sym _).mp (metricField y.fst y.snd x).property) _

end Curvature.Extension.Classical.Residual
