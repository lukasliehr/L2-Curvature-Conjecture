import Curvature.Initial.ScaledDirections.Basic

/-!
# Local regularity of the scaled directions

For Lemma 62.14 (`st:fd084-1:scalar-rows`), a C² metric and C³
phases suffice. Their scaled vector fields are C², while their
second fundamental forms and accelerations are C¹.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Double
open Parabolic.Graph (Ambient)
open Chart (Lin)

set_option maxHeartbeats 450000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

namespace Metric
variable (M : Metric)

theorem Γ_regular : ContDiffOn ℝ 1 M.Γ M.Ω := by
  have hd := M.dot_regular.fderiv_of_isOpen M.open_set (m := 1) (by norm_num)
  let L' : Lin (Lin Ambient (Chart.Form Ambient)) (Lin Ambient (Chart.Form Ambient)) :=
    (ContinuousLinearMap.flipₗᵢ ℝ Ambient Ambient (Lin Ambient ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hf := L'.contDiff.comp_contDiffOn hd
  let L : Lin (Chart.Form Ambient) (Chart.Form Ambient) :=
    (ContinuousLinearMap.flipₗᵢ ℝ Ambient Ambient ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ContDiffOn ℝ 1 (fun _ : Ambient => L) M.Ω := contDiffOn_const
  have hk : ContDiffOn ℝ 1 (fun y => Chart.koszul (fderiv ℝ M.dot y)) M.Ω :=
    ((hd.add hf).sub (hL.clm_comp hf)).const_smul (1 / 2 : ℝ)
  exact ((ContinuousLinearMap.compL ℝ Ambient (Lin Ambient ℝ) Ambient).contDiff.comp_contDiffOn
    (M.inverse_regular.of_le (by norm_num : (1:ℕ∞ω) ≤ 2))).clm_comp hk

theorem nabla_regular {V : Ambient → Ambient} (hV : ContDiffOn ℝ 2 V M.Ω) :
    ContDiffOn ℝ 1 (M.nabla V) M.Ω := by
  let L : Lin (Lin Ambient (Lin Ambient Ambient)) (Lin Ambient (Lin Ambient Ambient)) :=
    (ContinuousLinearMap.flipₗᵢ ℝ Ambient Ambient Ambient).toContinuousLinearEquiv.toContinuousLinearMap
  exact (hV.fderiv_of_isOpen M.open_set (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).add
    ((L.contDiff.comp_contDiffOn M.Γ_regular).clm_apply (hV.of_le (by norm_num)))

end Metric

namespace Phase
variable {M : Metric} (p : Phase M)

theorem normal_diff {x : Ambient} (hx : x ∈ M.Ω) : DifferentiableAt ℝ p.N x :=
  (p.normal_regular.contDiffAt (M.open_set.mem_nhds hx)).differentiableAt (by norm_num)

theorem project_regular : ContDiffOn ℝ 2 p.project M.Ω :=
  contDiffOn_const.sub ((M.dot_regular.clm_apply p.normal_regular).smulRight p.normal_regular)

theorem alpha_regular : ContDiffOn ℝ 1 p.alpha M.Ω :=
  (M.nabla_regular p.normal_regular).clm_apply (p.normal_regular.of_le (by norm_num))

theorem theta_regular : ContDiffOn ℝ 1 p.theta M.Ω := by
  have hπ := p.project_regular.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)
  have he := (M.dot_regular.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).clm_comp
    ((M.nabla_regular p.normal_regular).clm_comp hπ)
  let L : Lin (Chart.Form Ambient) (Chart.Form Ambient) :=
    (ContinuousLinearMap.flipₗᵢ ℝ Ambient Ambient ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  exact L.contDiff.comp_contDiffOn ((L.contDiff.comp_contDiffOn he).clm_comp hπ)

end Phase

namespace Data
variable {M : Metric} (D : Data M) (d : ℝ)

theorem R_regular : ContDiffOn ℝ 2 (D.R d) M.Ω :=
  (D.first.normal_regular.sub D.second.normal_regular).const_smul _

theorem U₁_regular : ContDiffOn ℝ 2 (D.U₁ d) M.Ω := D.X_regular.const_smul _
theorem U₂_regular : ContDiffOn ℝ 2 (D.U₂ d) M.Ω := D.Y_regular.const_smul _

theorem S_regular : ContDiffOn ℝ 2 (D.S d) M.Ω :=
  (contDiffOn_const.sub D.s_regular).div_const _

theorem H_regular : ContDiffOn ℝ 2 (D.H d) M.Ω := D.h_regular.div_const _

theorem T_regular : ContDiffOn ℝ 1 (D.T d) M.Ω :=
  (D.second.theta_regular.sub D.first.theta_regular).const_smul _

theorem H_inv_regular {d : ℝ} (hd : 0 < d) :
    ContDiffOn ℝ 2 (fun y => (D.H d y)⁻¹) D.U :=
  ((D.H_regular d).mono (fun _ hy => hy.1)).inv (fun _ hy => (D.H_pos hd hy).ne')

variable {x : Ambient} (hx : x ∈ D.U)
include hx

theorem s_diff : DifferentiableAt ℝ D.s x :=
  (D.s_regular.contDiffAt (M.open_set.mem_nhds hx.1)).differentiableAt (by norm_num)

theorem R_diff : DifferentiableAt ℝ (D.R d) x :=
  ((D.R_regular d).contDiffAt (M.open_set.mem_nhds hx.1)).differentiableAt (by norm_num)

theorem U₁_diff : DifferentiableAt ℝ (D.U₁ d) x :=
  ((D.U₁_regular d).contDiffAt (M.open_set.mem_nhds hx.1)).differentiableAt (by norm_num)

theorem U₂_diff : DifferentiableAt ℝ (D.U₂ d) x :=
  ((D.U₂_regular d).contDiffAt (M.open_set.mem_nhds hx.1)).differentiableAt (by norm_num)

theorem S_diff : DifferentiableAt ℝ (D.S d) x :=
  ((D.S_regular d).contDiffAt (M.open_set.mem_nhds hx.1)).differentiableAt (by norm_num)

theorem H_diff : DifferentiableAt ℝ (D.H d) x :=
  ((D.H_regular d).contDiffAt (M.open_set.mem_nhds hx.1)).differentiableAt (by norm_num)

theorem T_diff : DifferentiableAt ℝ (D.T d) x :=
  ((D.T_regular d).contDiffAt (M.open_set.mem_nhds hx.1)).differentiableAt one_ne_zero

omit hx in
theorem H_inv_diff {d : ℝ} (hd : 0 < d) (hx : x ∈ D.U) :
    DifferentiableAt ℝ (fun y => (D.H d y)⁻¹) x :=
  (D.H_diff d hx).inv (D.H_pos hd hx).ne'

end Data
end Curvature.Initial.Double
