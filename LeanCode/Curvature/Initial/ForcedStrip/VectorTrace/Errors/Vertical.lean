import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Frame
import Curvature.Initial.ForcedStrip.VectorTrace.Geometry.Basic
import Curvature.Initial.ForcedStrip.Levels.Joint

/-!
# Vertical derivatives of the graph columns

For `st:initial-angular:vector-trace-prop`, horizontal projection of
a column is constant. On the kernel of this projection, recover a vector
from its normal component by subtracting the tangential lift of the
horizontal part of the unit normal. This also works on the caps.
-/

open Filter MeasureTheory Set
open scoped Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form field form_symm)
open Continuity (frame length times)
open Low (symbols symbolLength)
open Norms (magnitude)
open Sobolev (sum_coord_axis axis classicalGradient)

namespace Errors
open Elliptic

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {V : Ambient → Ambient} {T : Ambient → AmbientTensor 0 2} {B : Ambient → AmbientTensor 1 1}
    {c x : Ambient} {s : ℝ}

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)
    (h : Fields F g w V T B c ε) (hs : s ∈ times 2)

local notation "X" => F.X w
local notation "Y" => column F w s
local notation "N" => F.N g w
local notation "Θ" => magnitude g (F.thetaArray g w)
local notation "G" => symbolLength g
local notation "Γ" => Chart.christoffel (field g)

theorem foot_component (F : Phase) (w : Sphere) (u : Ambient) (i : Fin 2) :
    |F.foot w u i| ≤ ‖u‖ := by
  have hQ : ((F.Q w)ᵀ)ᵀ * (F.Q w)ᵀ = 1 := by
    rw [Matrix.transpose_transpose,mul_eq_one_comm.mpr (F.orthogonal w)]
  exact (PiLp.norm_apply_le (euclideanOperator (F.Q w)ᵀ u) i.castSucc).trans_eq
    (Local.norm_map hQ u)

include hs in
theorem derivative_vertical (F : Phase) (w : Sphere) (i j : Fin 2) (y : Plane) :
    F.foot w (fderiv ℝ (column F w s j) y (axis i)) = 0 := by
  let A := Parabolic.Graph.horizontal ∘L euclideanOperator (F.Q w)ᵀ
  have he : A ∘ column F w s j = fun _ => axis j :=
    funext fun z => F.foot_push w hs z _
  have hd := A.hasFDerivAt.comp y
    ((smooth_column F w hs j).differentiable (by simp) y).hasFDerivAt
  have hh := hd.fderiv
  rw [he,fderiv_const_apply] at hh
  exact DFunLike.congr_fun hh.symm (axis i)

theorem theta_form (F : Phase) (g : Field) (w : Sphere) (x : Ambient) :
    covTwo (F.thetaArray g w x) = F.thetaForm g w x := by
  ext u z
  conv_lhs => rw [← sum_coord_axis u,← sum_coord_axis z]
  conv_rhs => rw [← sum_coord_axis u,← sum_coord_axis z]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,covTwo_axis]
  rfl

include H

theorem normal_norm (hx : x ∈ F.S w) : ‖N x‖ ≤ 2 :=
  (norm_le_length H.ambient x (N x)).trans_eq (by rw [normal_length H hx,mul_one])

theorem normal_pair (hx : x ∈ F.S w) (u : Ambient) :
    |form (g x) (N x) u| ≤ 2 * ‖u‖ := by
  refine (form_le (H.ambient.data.positive x) _ _).trans ?_
  rw [normal_length H hx,one_mul]
  exact length_le_norm H.ambient x u

theorem projection_norm (hx : x ∈ F.S w) (u : Ambient) :
    ‖F.projection g w x u‖ ≤ 5 * ‖u‖ := by
  rw [Phase.projection,form_symm (H.ambient.data.metric_symm x)]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact (add_le_add le_rfl (mul_le_mul (normal_pair H hx u) (normal_norm H hx)
    (norm_nonneg _) (by positivity))).trans_eq (by ring)

include hs hsmall

theorem column_norm (i : Fin 2) (y : Plane) : ‖Y i y‖ ≤ 4 :=
  (norm_le_length H.ambient (X (s,y)) (Y i y)).trans
    ((mul_le_mul_of_nonneg_left (column_length H hsmall hs y i (w := w))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by norm_num))

theorem theta_columns (i j : Fin 2) (y : Plane) :
    |F.theta g w (X (s,y)) (Y i y) (Y j y)| ≤ 4 * Θ (X (s,y)) := by
  let z := X (s,y)
  have ht := covTwo_le (H.ambient.data.positive z) (F.thetaArray g w z) (Y i y) (Y j y)
  rw [theta_form,Phase.thetaForm_apply] at ht
  have hn := Norms.length_nonneg (g z) (F.thetaArray g w z)
  refine ht.trans ?_
  have hi := column_length H hsmall hs y i (w := w)
  have hj := column_length H hsmall hs y j (w := w)
  unfold magnitude
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hi hn) hj (Real.sqrt_nonneg _)
    (mul_nonneg hn (by norm_num))).trans_eq (by ring)

theorem vertical_le (y : Plane) (u : Ambient) (hu : F.foot w u = 0) :
    ‖u‖ ≤ 18 * |form (g (X (s,y))) (N (X (s,y))) u| := by
  let z := X (s,y)
  let A := Parabolic.Graph.horizontal ∘L euclideanOperator (F.Q w)ᵀ
  let P := F.push w s y
  let r := form (g z) u (N z)
  have hz : (s,y) ∈ Continuity.box 2 := ⟨hs,trivial⟩
  have hx : z ∈ F.S w := F.mem w hz
  have hn := normal_norm H hx
  have hp : ‖P (A (N z))‖ ≤ 16 := by
    rw [← sum_coord_axis (A (N z)),map_sum]
    refine (norm_sum_le ..).trans ?_
    have hi (i : Fin 2) : |A (N z) i| ≤ 2 := (foot_component F w _ i).trans hn
    simp only [map_smul,norm_smul,Real.norm_eq_abs]
    exact (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul (hi i) (column_norm H hsmall hs i y (w := w)) (norm_nonneg _)
        (by norm_num)).trans_eq (by norm_num)
  have hpr := F.push_foot w H.inverse hx _ (F.projected_tangent w H.ambient.data.positive
    H.inverse hx u)
  rw [F.u_X w hz,F.foot_X] at hpr
  change P (A (u - r • N z)) = u - r • N z at hpr
  change A u = 0 at hu
  rw [map_sub,map_smul,hu,zero_sub,map_neg,map_smul] at hpr
  have he : u = r • (N z - P (A (N z))) := by
    rw [smul_sub,sub_eq_add_neg, hpr]
    abel
  rw [form_symm (H.ambient.data.metric_symm _)]
  conv_lhs => rw [he,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add hn hp))
    (abs_nonneg r)).trans_eq (by dsimp only [r,z]; ring)

end Errors
end Curvature.Initial.ForcedStrip.VectorTrace
