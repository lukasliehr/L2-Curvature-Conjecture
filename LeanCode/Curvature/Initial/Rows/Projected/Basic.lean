import Curvature.Initial.Rows.Fields
import Curvature.Initial.ScaledDirections

/-!
# Projections of the complex differential

Lemma 62.14 (`st:fd084-1:scalar-rows`). Use complex-valued
covectors on the real tangent space. The logarithm of the lapse
is included via the real embedding, so its projected differential
pairs with minus the acceleration.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Double.Phase
open Parabolic.Graph (Ambient)
open RicciCoordinates (axis)

variable {M : Metric} (q : Phase M)

def tan (f : Ambient → ℂ) (x : Ambient) : Ambient →L[ℝ] ℂ :=
  (fderiv ℝ f x).comp (q.project x)

def normal (f : Ambient → ℂ) (x : Ambient) := fderiv ℝ f x (q.N x)

theorem tan_apply (f : Ambient → ℂ) (x v : Ambient) :
    q.tan f x v = fderiv ℝ f x (q.project x v) := rfl

theorem differential_split (f : Ambient → ℂ) (x v : Ambient) :
    fderiv ℝ f x v = q.tan f x v + (M.dot x (q.N x) v : ℂ) * q.normal f x := by
  rw [tan_apply,project_apply,map_sub,map_smul,Complex.real_smul,normal,sub_add_cancel]

theorem tan_coordinates (f : Ambient → ℂ) (x v : Ambient) :
    q.tan f x v = ∑ i : Fin 3, (v i : ℂ) * q.tan f x (axis i) := by
  conv_lhs => rw [← Sobolev.sum_coord_axis v]
  simp only [map_sum,map_smul,Complex.real_smul]
  rfl

theorem logA_regular : ContDiffOn ℝ 2 q.logA M.Ω :=
  q.a_regular.log fun _ hy => (q.a_pos hy).ne'

variable {x : Ambient} (hx : x ∈ M.Ω)
include hx

theorem logA_complex : ContDiffAt ℝ 2 (fun y => (q.logA y : ℂ)) x :=
  Complex.ofRealCLM.contDiff.comp_contDiffAt x
    (q.logA_regular.contDiffAt (M.open_set.mem_nhds hx))

theorem logA_fderiv (v : Ambient) :
    fderiv ℝ (fun y => (q.logA y : ℂ)) x v = (fderiv ℝ q.logA x v : ℂ) := by
  have hd := (q.logA_regular.contDiffAt (M.open_set.mem_nhds hx)).differentiableAt (by norm_num)
  exact DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv v

theorem tan_logA (v : Ambient) :
    q.tan (fun y => (q.logA y : ℂ)) x v = -(M.dot x (q.alpha x) v : ℂ) := by
  have he := q.alpha_pair hx (q.project_mem hx v)
  conv_lhs at he => rw [q.project_apply,map_sub,map_smul,q.alpha_tangent hx,smul_zero,sub_zero]
  rw [q.tan_apply,q.logA_fderiv hx,he,Complex.ofReal_neg,neg_neg]

variable {f : Ambient → ℂ} (hf : ContDiffAt ℝ 2 f x)
include hf

theorem diff_tan : DifferentiableAt ℝ (q.tan f) x := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hp := (q.project_regular.contDiffAt (M.open_set.mem_nhds hx)).differentiableAt (by norm_num)
  exact hd.clm_comp hp

theorem diff_tan_apply {V : Ambient → Ambient} (hV : DifferentiableAt ℝ V x) :
    DifferentiableAt ℝ (fun y => q.tan f y (V y)) x :=
  (q.diff_tan hx hf).clm_apply hV

theorem diff_normal : DifferentiableAt ℝ (q.normal f) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (q.normal_diff hx)

end Curvature.Initial.Double.Phase
