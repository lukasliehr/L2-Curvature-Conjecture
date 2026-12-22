import Curvature.Sharp.Frame.Components
import Curvature.Sharp.Frame.Slots

/-!
# Connection coefficients of the horizontal frame

The connection matrix is skew in the moving orthonormal frame.
Its square sum in any direction is controlled by the metric
length of that direction times the full frame gradient.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)

namespace Leaf
variable {K : ℝ} {M : ℝ≥0∞} (L : Leaf K M)


def omega (x v : X) (i j : Fin 2) := L.P.g x (frameGradient L.P L.e x v j) (L.e x i)

theorem omega_coord (x v : X) (i j : Fin 2) :
    L.omega x v i j = (L.e x).repr (frameGradient L.P L.e x v j) i :=
  (L.orthogonal x).coord _ _

theorem omega_skew (x v : X) (i j : Fin 2) : L.omega x v i j = -L.omega x v j i := by
  let f := fun y => L.P.g y (L.e y j) (L.e y i)
  have he : f = fun _ => if j = i then 1 else 0 := funext fun _ => L.ortho _ _ _
  have hz : fderiv ℝ f x v = 0 := by rw [he]; simp
  have hg := L.P.smooth.differentiable (by simp) x
  have hd (k) := (L.smooth k).differentiable (by simp) x
  have h := (hg.hasFDerivAt.clm_apply (hd j).hasFDerivAt).clm_apply (hd i).hasFDerivAt
  have hh := DFunLike.congr_fun h.fderiv v
  change fderiv ℝ f x v = _ at hh
  simp only [hz,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    L.P.chart.compatible (mem_univ x)] at hh
  unfold omega frameGradient
  rw [map_add,map_add,add_apply,add_apply,L.P.symm x _ (L.e x j),L.P.symm x _ (L.e x j)]
  linarith

theorem omega_smooth (v : X) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun x => L.omega x v i j) :=
  (L.P.smooth.clm_apply ((L.gradient_smooth j).comp
    (contDiff_id.prodMk contDiff_const))).clm_apply (L.smooth i)

def linearGradient (x : X) (i : Fin 2) : X →L[ℝ] X :=
  fderiv ℝ (fun y => L.e y i) x + (Chart.christoffel L.P.g x).flip (L.e x i)

theorem omega_sum (x v : X) (i j : Fin 2) :
    L.omega x v i j = ∑ a, (L.e x).repr v a * L.omega x (L.e x a) i j := by
  let d : X →L[ℝ] ℝ := ((L.P.g x).flip (L.e x i)).comp (L.linearGradient x j)
  change d v = ∑ a, (L.e x).repr v a * d (L.e x a)
  conv_lhs => rw [← (L.e x).sum_repr v]
  simp only [map_sum,map_smul,smul_eq_mul]

theorem square_length (x : X) :
    L.length x ^ 2 = ∑ a, ∑ j, ∑ i, L.omega x (L.e x a) i j ^ 2 := by
  have he (v : X) : L.P.g x v v = ∑ i, ((L.e x).repr v i)^2 := (L.orthogonal x).squared v
  unfold length frameLength
  simp only [L.omega_coord,he]
  exact Real.sq_sqrt (by positivity)

theorem omega_bound (x v : X) :
    (∑ i, ∑ j, L.omega x v i j ^ 2) ≤ L.P.g x v v * L.length x ^ 2 := by
  have he : L.P.g x v v = ∑ a, ((L.e x).repr v a)^2 := (L.orthogonal x).squared v
  rw [he,L.square_length]
  have hi (i j) : L.omega x v i j ^ 2 ≤
      (∑ a, ((L.e x).repr v a)^2) * ∑ a, L.omega x (L.e x a) i j ^ 2 := by
    rw [L.omega_sum x v i j]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hi i j).trans_eq ?_
  simp only [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem omega_axis (x : X) (a : Fin 2) :
    (∑ i, ∑ j, L.omega x (axis a) i j ^ 2) ≤ (√K * L.length x)^2 := by
  have hu := (L.P.bounds x (axis a)).2
  rw [Sobolev.norm_axis,one_pow,mul_one] at hu
  rw [mul_pow,Real.sq_sqrt L.P.pos.le]
  exact (L.omega_bound x (axis a)).trans (mul_le_mul_of_nonneg_right hu (sq_nonneg _))

def correction {r : ℕ} (x v : X) (z : ListSpace r) :=
  Slot.action (L.omega x v) z

theorem correction_bound {r : ℕ} (x : X) (a : Fin 2) (z : ListSpace r) :
    ‖L.correction x (axis a) z‖ ≤ r * (√K * L.length x) * ‖z‖ :=
  Slot.action_bound _ (mul_nonneg (Real.sqrt_nonneg _) (L.length_nonneg x))
    (L.omega_axis x a) z

end Leaf
end Curvature.Sharp.Frame
