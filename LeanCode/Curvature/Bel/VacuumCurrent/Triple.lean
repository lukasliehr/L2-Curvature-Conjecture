import Curvature.Bel.VacuumCurrent.Expression

/-!
# Differentiating the three normal slots

For `st:fd021-1:vacuum-current`, use the unit normal as the time
vector at the centre only. Its three derivatives contribute equally.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Bel.Region.Current
open Tensor

theorem triple_deriv {F : ℝ → Components} {D : Components}
    {x : ℝ → Slot → ℝ} {d : Slot → ℝ}
    (hf : ∀ i j k l, HasDerivAt (fun t => F t i j k l) (D i j k l) 0)
    (hx : ∀ i, HasDerivAt (fun t => x t i) (d i) 0)
    (he : ∀ i, x 0 i = if i = 0 then 1 else 0)
    (hs : ∀ i j, F 0 i 0 j 0 = F 0 i j 0 0)
    (ht : ∀ i j, F 0 i 0 0 j = F 0 i j 0 0)
    (i : Slot) :
    HasDerivAt (fun t => triple (F t) (x t) i)
      (D i 0 0 0 + 3 * ∑ j, F 0 i j 0 0 * d j) 0 := by
  have hh := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
        ((((hf i j k l).mul (hx j)).mul (hx k)).mul (hx l))
  convert! hh using 1
  simp only [he,Pi.mul_apply,mul_ite,ite_mul,mul_zero,zero_mul,mul_one,
    Finset.sum_add_distrib,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,hs,ht]
  ring

variable (e : Basis Slot ℝ ChartPoint) (G : Metric) (p v : ChartPoint) (Y : ChartPoint → ChartPoint)

def coordinates (t : ℝ) (i : Slot) :=
  e.repr (motion (Chart.christoffel G p v) t (Y (p + t • v))) i

theorem coordinates_deriv (hy : DifferentiableAt ℝ Y p) (j : Slot) :
    HasDerivAt (fun t => coordinates e G p v Y t j)
      (e.repr (fderiv ℝ Y p v + Chart.christoffel G p v (Y p)) j) 0 := by
  have hd := (motion_deriv (Chart.christoffel G p v)).clm_apply
    (hy.hasFDerivAt.hasLineDerivAt v)
  simp only [motion_zero,ContinuousLinearMap.id_apply,zero_smul,add_zero] at hd
  rw [add_comm (Chart.christoffel G p v (Y p))] at hd
  exact (e.coord j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd

end Curvature.Bel.Region.Current
