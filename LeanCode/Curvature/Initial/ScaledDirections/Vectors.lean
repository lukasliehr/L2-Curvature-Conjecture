import Curvature.Initial.ScaledDirections.Regularity

/-!
# Covariant derivatives of the scaled directions

Lemma 62.14 (`st:fd084-1:scalar-rows`). Differentiating the
difference of normals produces the difference of the shape
operators. The remaining normal components have a factor of the
separation scale, which cancels the division in the difference.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Double
open Parabolic.Graph (Ambient)

namespace Metric
variable (M : Metric) {x : Ambient} {V W : Ambient → Ambient}

theorem nabla_product {f : Ambient → ℝ} (hf : DifferentiableAt ℝ f x)
    (hV : DifferentiableAt ℝ V x) (v : Ambient) :
    M.nabla (fun y => f y • V y) x v =
      fderiv ℝ f x v • V x + f x • M.nabla V x v := by
  rw [nabla_apply,fderiv_fun_smul hf hV,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,nabla_apply,map_smul,smul_add]
  abel

theorem nabla_add (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) (v : Ambient) :
    M.nabla (fun y => V y + W y) x v = M.nabla V x v + M.nabla W x v := by
  rw [nabla_apply,fderiv_fun_add hV hW,add_apply,map_add,nabla_apply,nabla_apply]
  abel

theorem nabla_sub (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) (v : Ambient) :
    M.nabla (fun y => V y - W y) x v = M.nabla V x v - M.nabla W x v := by
  rw [nabla_apply,fderiv_fun_sub hV hW,sub_apply,map_sub,nabla_apply,nabla_apply]
  abel

end Metric

namespace Data
variable {M : Metric} (D : Data M) {x : Ambient} {d : ℝ}

theorem raise_T (d : ℝ) (x v : Ambient) :
    M.raise x (D.T d x) v =
      d⁻¹ • (M.raise x (D.second.theta x) v - M.raise x (D.first.theta x) v) := by
  simp only [Metric.raise,T,δ,ContinuousLinearMap.comp_apply,smul_apply,sub_apply,map_smul,map_sub]

theorem nabla_R (d : ℝ) (hx : x ∈ D.U) (v : Ambient) :
    M.nabla (D.R d) x v = d⁻¹ • (M.nabla D.first.N x v - M.nabla D.second.N x v) := by
  have hn := D.first.normal_diff hx.1
  have hm := D.second.normal_diff hx.1
  change M.nabla (fun y => d⁻¹ • (D.first.N y - D.second.N y)) x v = _
  rw [M.nabla_product (V := fun y => D.first.N y - D.second.N y) (differentiableAt_const d⁻¹) (hn.sub hm),fderiv_const_apply,zero_apply,
    zero_smul,zero_add,M.nabla_sub hn hm]

theorem nabla_first_U₁ (_hd : 0 < d) (hx : x ∈ D.U) :
    M.nabla D.first.N x (D.U₁ d x) = M.raise x (D.first.theta x) (D.U₁ d x) := by
  rw [D.first.nabla_normal hx.1,D.U₁_first d hx,zero_smul,add_zero]

theorem nabla_second_U₂ (_hd : 0 < d) (hx : x ∈ D.U) :
    M.nabla D.second.N x (D.U₂ d x) = M.raise x (D.second.theta x) (D.U₂ d x) := by
  rw [D.second.nabla_normal hx.1,D.U₂_second d hx,zero_smul,add_zero]

variable (hd : 0 < d) (hx : x ∈ D.U)
include hd hx

theorem nabla_first_U₂ :
    M.nabla D.first.N x (D.U₂ d x) =
      M.raise x (D.first.theta x) (D.U₂ d x) + (d * D.H d x) • D.first.alpha x := by
  rw [D.first.nabla_normal hx.1,D.U₂_first hd hx]

theorem nabla_second_U₁ :
    M.nabla D.second.N x (D.U₁ d x) =
      M.raise x (D.second.theta x) (D.U₁ d x) + (d * D.H d x) • D.second.alpha x := by
  rw [D.second.nabla_normal hx.1,D.U₁_second hd hx]

theorem nabla_R_U₁ :
    M.nabla (D.R d) x (D.U₁ d x) =
      -(M.raise x (D.T d x) (D.U₁ d x)) - D.H d x • D.second.alpha x := by
  rw [D.nabla_R d hx,D.nabla_first_U₁ hd hx,D.nabla_second_U₁ hd hx,
    sub_add_eq_sub_sub,smul_sub,smul_smul,inv_mul_cancel_left₀ hd.ne',D.raise_T,
    ← smul_neg,neg_sub]

theorem nabla_R_U₂ :
    M.nabla (D.R d) x (D.U₂ d x) =
      -(M.raise x (D.T d x) (D.U₂ d x)) + D.H d x • D.first.alpha x := by
  rw [D.nabla_R d hx,D.nabla_first_U₂ hd hx,D.nabla_second_U₂ hd hx,
    add_sub_right_comm,smul_add,smul_smul,inv_mul_cancel_left₀ hd.ne',D.raise_T,
    ← smul_neg,neg_sub]

omit hd hx in
private theorem nabla_dS (d : ℝ) (hx : x ∈ D.U) (p : Phase M) (v : Ambient) :
    M.nabla (fun y => (d * D.S d y) • p.N y) x v =
      (d * fderiv ℝ (D.S d) x v) • p.N x + (d * D.S d x) • M.nabla p.N x v := by
  have he := (D.S_diff d hx).hasFDerivAt.const_mul d
  rw [M.nabla_product he.differentiableAt (p.normal_diff hx.1),he.fderiv,smul_apply,smul_eq_mul]

theorem nabla_U₁ (v : Ambient) :
    M.nabla (D.U₁ d) x v =
      (d * fderiv ℝ (D.S d) x v) • D.first.N x +
      (d * D.S d x) • M.nabla D.first.N x v - M.nabla (D.R d) x v := by
  rw [funext (D.U₁_eq hd),M.nabla_sub (V := fun y => (d * D.S d y) • D.first.N y) (((D.S_diff d hx).const_mul d).smul
    (D.first.normal_diff hx.1)) (D.R_diff d hx),D.nabla_dS d hx]

theorem nabla_U₂ (v : Ambient) :
    M.nabla (D.U₂ d) x v = M.nabla (D.R d) x v +
      ((d * fderiv ℝ (D.S d) x v) • D.second.N x +
        (d * D.S d x) • M.nabla D.second.N x v) := by
  rw [funext (D.U₂_eq hd),M.nabla_add (W := fun y => (d * D.S d y) • D.second.N y) (D.R_diff d hx)
    (((D.S_diff d hx).const_mul d).smul (D.second.normal_diff hx.1)),D.nabla_dS d hx]

end Data
end Curvature.Initial.Double
