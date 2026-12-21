import Curvature.Weighted.Anchored.Projection
import Curvature.Sobolev.Operators

/-!
# Solving the weighted column equations

Use a uniform threshold for both the Neumann inverse and the
eventual Frobenius estimate. No argument divides by the size of
the perturbation, so the identity coefficient is included.

See `st:fd204-1:anchored-correction`.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Anchored

open Sobolev (axis)
open RicciCoordinates (Mat)

def τ : ℝ := min ((1/2) / (18 * P)) ((1/4) / (2 * Real.sqrt 3 * M * 18))

def Cstar : ℝ := 2 * Real.sqrt 3 * 18 * (1 + M)

theorem τ_pos : 0 < τ := by
  have := P_pos
  have := M_pos
  unfold τ
  positivity

theorem Cstar_pos : 0 < Cstar := by
  have := M_pos
  unfold Cstar
  positivity

theorem perturbation_small : 18 * P * τ ≤ 1/2 := by
  rw [mul_comm]
  exact (le_div_iff₀ (mul_pos (by norm_num) P_pos)).mp (min_le_left _ _)

theorem derivative_small : 2 * Real.sqrt 3 * M * 18 * τ ≤ 1/4 := by
  have := M_pos
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)

theorem metric_small : M * τ ≤ 1/2 := by
  have hm := mul_pos M_pos τ_pos
  have h := derivative_small
  have hr : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right hr hm.le]

variable {p : X → Mat 3} (L : Source →L[ℝ] Scalar) (hL : ‖L‖ ≤ 7)
    (hp : MemA p) (ht : size p ≤ τ)

local instance : InnerProductSpace ℝ (Mat 3) := Harmonic.InteriorHessian.frobeniusInner 3

include hp ht in
theorem elliptic (hc : Continuous p) (x : X) : ‖p x‖ ≤ 1/2 :=
  (sup_bound hp hc x).trans ((mul_le_mul_of_nonneg_left ht M_pos.le).trans metric_small)

include hL hp ht in
theorem perturbation_norm :
    ‖(project L).comp (multiply hp)‖ ≤ 1/2 := by
  refine ((project L).opNorm_comp_le (multiply hp)).trans ?_
  refine (mul_le_mul (project_bound L hL) (multiply_norm hp) (norm_nonneg (multiply hp)) (by norm_num)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left ht (mul_nonneg (by norm_num) P_pos.le)).trans
    perturbation_small

private theorem neumann_solve {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (B : F →L[ℝ] F) (hb : ‖B‖ ≤ 1/2) (u : F) :
    ∃ v, v + B v = u ∧ ‖v‖ ≤ 2 * ‖u‖ := by
  obtain ⟨_,_,he,_,hn⟩ := Sobolev.neumann B (hb.trans_lt (by norm_num))
  let J := Ring.inverse (1 + B)
  have hj : ‖J‖ ≤ 2 := hn.trans (by
    rw [inv_le_iff_one_le_mul₀ (show 0 < 1 - ‖B‖ by linarith)]
    linarith)
  refine ⟨J u,?_,J.le_of_opNorm_le hj u⟩
  exact DFunLike.congr_fun he u

include hL hp ht in
theorem solve (i : Fin 3) :
    ∃ U Z : Column, ‖U‖ ≤ 2 * 18 * size p ∧ project L Z = -U ∧
      Hs.repr Z =ᵐ[volume] fun x => euclideanOperator (p x) (axis i + Hs.repr U x) := by
  let v : Column := (column_mem hp i).toHs ℝ
  have hv : ‖v‖ ≤ size p := ((column_mem hp i).norm_toHs ℝ).trans_le (column_size hp i)
  obtain ⟨U,hu,hb⟩ := neumann_solve _ (perturbation_norm L hL hp ht) (-project L v)
  let Z := v + multiply hp U
  refine ⟨U,Z,?_,?_,?_⟩
  · rw [norm_neg] at hb
    rw [mul_assoc]
    exact hb.trans (mul_le_mul_of_nonneg_left (((project L).le_of_opNorm_le (project_bound L hL) v).trans
      (mul_le_mul_of_nonneg_left hv (by norm_num))) (by norm_num))
  · change U + project L (multiply hp U) = -project L v at hu
    rw [show Z = _ from rfl,map_add,← neg_eq_iff_eq_neg.mpr hu]
    abel
  · rw [← vol_top]
    filter_upwards [Hs.repr_add v (multiply hp U),(column_mem hp i).repr_toHs ℝ,
      multiply_ae hp U] with x he hv' hm
    change Hs.repr v x = _ at hv'
    rw [show Z = _ from rfl,he,Pi.add_apply,hv',hm,map_add]
    rfl

end Curvature.Weighted.Anchored
