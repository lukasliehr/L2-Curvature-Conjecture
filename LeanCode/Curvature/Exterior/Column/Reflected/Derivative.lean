import Curvature.Exterior.Column.Reflected.Geometry

/-!
# Derivative and canonical data of the reflected column

For `st:fd094-1:comparison`, each reflected derivative has three
signs and one scale factor. The signs disappear in the array length.
At the initial face the time derivative changes sign, so the model
velocity on the spatial block is twice the rescaled second form.
-/

open Filter Metric Set
open scoped Matrix Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Column.Reflected

open Einstein (X SpatialVector Sym point spacePart metric jet)
open Einstein.FixedCylinder (Development)
open Registration.SmallGraph (entryLength)
open Registration.EndModel (Base)
open Sobolev (axis)

variable {ρ τ a : ℝ} {M : ℕ → ℝ} {h k : Einstein.ConstraintFields.Field}
    {V : Set X} {G : X → Sym 4} {p : SpatialVector} {z : X}

theorem derivative (d : Development τ a M h k V G) (hz : C ρ p z ∈ V) (u v w : X) :
    fderiv ℝ (model ρ p G) z u v w =
      ρ * fderiv ℝ (metric G) (C ρ p z) (D u) (D v) (D w) := by
  have hd := ((Einstein.metric_smooth d.smooth).contDiffAt (d.opened.mem_nhds hz)).differentiableAt
    (by simp)
  have he := both.hasFDerivAt.comp z (hd.hasFDerivAt.comp z (C_deriv ρ p z))
  change fderiv ℝ (both ∘ (metric G ∘ C ρ p)) z u v w = _
  rw [he.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    smul_apply,map_smul,both_apply,smul_apply,smul_apply,smul_eq_mul]

theorem length (d : Development τ a M h k V G) (hz : C ρ p z ∈ V) (hρ : 0 ≤ ρ) :
    entryLength (fderiv ℝ (model ρ p G) z) =
      ρ * entryLength (fderiv ℝ (metric G) (C ρ p z)) := by
  have hs (i : Fin 4) : (if i = 0 then (-1:ℝ) else 1)^2 = 1 := by
    split <;> norm_num
  have he (i j k : Fin 4) :
      (fderiv ℝ (model ρ p G) z (axis i) (axis j) (axis k))^2 =
        ρ^2 * (fderiv ℝ (metric G) (C ρ p z) (axis i) (axis j) (axis k))^2 := by
    rw [derivative d hz]
    simp only [D_axis,map_smul,smul_apply,smul_eq_mul,mul_pow,hs,one_mul]
  simp only [entryLength,he,← Finset.mul_sum,Real.sqrt_mul (sq_nonneg ρ),Real.sqrt_sq hρ]

variable (d : Development τ a M h k V G) (e : ModelData.Matching τ a M h k G)
    (hρ : ρ ∈ Ioc (0:ℝ) (min (1/32) (τ/4))) (hp : p ∈ ball (0:SpatialVector) (1/2))

private theorem base_point {x : SpatialVector} (hx : ‖x‖ < 6) : point 0 x ∈ box :=
  ⟨by simp,by simpa using hx⟩

include hρ hp

theorem base_space {x : SpatialVector} (hx : ‖x‖ < 6) :
    p + ρ • x ∈ ball (0:SpatialVector) (5/4) := by
  simpa only [C_space,Einstein.spacePart_point] using (image hρ hp (base_point hx)).2

include e

theorem row (hz : z ∈ box) (ht : z 0 = 0) (v : X) :
    model ρ p G z (axis 0) v = -v 0 := by
  have hx := (image hρ hp hz).2
  have he : C ρ p z = point 0 (spacePart (C ρ p z)) := by
    rw [← Einstein.point_spacePart (C ρ p z)]
    simp [ht]
  rw [model_apply,D_zero,map_neg,neg_apply]
  change -RicciCoordinates.form (G (C ρ p z)).val (axis 0) (D v) = _
  rw [he,e.value _ hx,Registration.EndModel.temporal_form,D_time,neg_neg]

include d

theorem base : Base (model ρ p G)
    (fun x => RicciCoordinates.form (h (p + ρ • x)))
    (fun x => RicciCoordinates.form (ρ • k (p + ρ • x))) := by
  constructor
  · intro x hx v w
    rw [model_apply,C_point,mul_zero,D_spatial,D_spatial]
    exact e.induced (base_space hρ hp hx) v w
  intro x hx v w
  have hu := base_space hρ hp hx
  have hm := maps d hρ hp (base_point hx)
  rw [C_point,mul_zero] at hm
  have hd := (d.smooth.contDiffAt (d.opened.mem_nhds hm)).differentiableAt (by simp)
  rw [derivative d (maps d hρ hp (base_point hx)),D_zero,D_spatial,D_spatial,
    C_point,mul_zero,map_neg,neg_apply,neg_apply,Registration.EndModel.derivative_form hd]
  change ρ * -RicciCoordinates.form (jet G (point 0 (p + ρ • x)) 0).val
    (point 0 v) (point 0 w) = _
  rw [e.velocity _ hu,Registration.EndModel.spatial_form]
  change ρ * -(v.ofLp ⬝ᵥ ((-2:ℝ) • k (p + ρ • x)) *ᵥ w.ofLp) = _
  have he (A : Einstein.Mat 3) : RicciCoordinates.form A v w = v.ofLp ⬝ᵥ A *ᵥ w.ofLp := by
    rw [RicciCoordinates.form_apply,dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec,dotProduct,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he,Matrix.smul_mulVec,Matrix.smul_mulVec,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul]
  ring

end Curvature.Exterior.Column.Reflected
