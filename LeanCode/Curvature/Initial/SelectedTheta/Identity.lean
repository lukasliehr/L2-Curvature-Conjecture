import Curvature.Initial.SelectedCartesian.Basic

/-!
# Differentiating the extended second fundamental form

For `st:fd089-2:selected-graphs`, the auxiliary estimates can be taken
globally once the normal derivatives are available. Orthogonality to
the normal eliminates the output projection in the scalar pairing.
The derivative of the input projection is retained for every pair
of ambient arguments, including normal arguments.
-/

open Filter MeasureTheory Set
open scoped Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedTheta
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Inversion (Seed)
open SelectedCartesian (normal_smooth firstLength second secondLength)
open Continuity (norm₂ norm₃)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

variable {g : Field} {u : Seed} (r : Bounds.Regular g u) (w : Sphere)
local notation "M" => r.cartesian
local notation "N" => r.N w
local notation "A" => r.cartesian.nabla (r.N w)
local notation "B" => second r.cartesian (r.N w)
local notation "θ" => r.theta w

def thetaLength (x : Ambient) := norm₂ (g x) (fun v z => r.theta w x v z)

def nablaThetaLength (x : Ambient) := norm₃ (g x) (Chart.formD r.cartesian.dot (r.theta w) x)

include r in
theorem data : Local.SmoothData g g :=
  ⟨r.metric.smooth,r.metric.smooth,r.metric.positive,
    fun x => Matrix.isHermitian_iff_isSymm.mp (r.metric.positive x).isHermitian⟩

theorem christoffel : ContDiff ℝ ∞ r.cartesian.Γ :=
  contDiffOn_univ.mp (data r).patch.chart.smooth_christoffel

theorem nabla : ContDiff ℝ ∞ A := by
  have hn := normal_smooth r w
  refine contDiffOn_univ.mp (contDiffOn_clm_apply.mpr fun v => ?_)
  exact (((hn.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
    (contDiff_const (c := v))).add
      (((christoffel r).clm_apply (contDiff_const (c := v))).clm_apply hn)).contDiffOn

theorem scalar (x v z : Ambient) :
    θ x v z = r.cartesian.dot x (A x v) z - r.cartesian.dot x (N x) v * r.cartesian.dot x (A x (N x)) z := by
  change (r.phase w).theta x v z = _
  rw [Double.Phase.theta_apply,Double.Phase.project_apply _ x z,map_sub,map_smul,
    (r.phase w).normal_orthogonal (mem_univ x),smul_eq_mul,mul_zero,sub_zero,
    Double.Phase.project_apply,map_sub,map_smul,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]

theorem smooth : ContDiff ℝ ∞ θ := by
  have hn := normal_smooth r w
  have ha := nabla r w
  have hg : ContDiff ℝ ∞ r.cartesian.dot :=
    contDiffOn_univ.mp (RicciCoordinates.field_regular r.metric.smooth.contDiffOn)
  refine contDiffOn_univ.mp (contDiffOn_clm_apply.mpr fun v =>
    contDiffOn_clm_apply.mpr fun z => ?_)
  simp only [scalar]
  have hv := contDiff_const (𝕜 := ℝ) (n := ∞) (c := v) (E := Ambient)
  have hz := contDiff_const (𝕜 := ℝ) (n := ∞) (c := z) (E := Ambient)
  exact (((hg.clm_apply (ha.clm_apply hv)).clm_apply hz).sub
    (((hg.clm_apply hn).clm_apply hv).mul
      ((hg.clm_apply (ha.clm_apply hn)).clm_apply hz))).contDiffOn

private theorem slot {X : Ambient → Ambient} {x : Ambient} (hx : DifferentiableAt ℝ X x)
    (a : Ambient) :
    r.cartesian.nabla (fun y => A y (X y)) x a = B x a (X x) + A x (r.cartesian.nabla X x a) := by
  have hd := ((nabla r w).differentiable (by simp) x).hasFDerivAt.clm_apply hx.hasFDerivAt
  rw [Double.Metric.nabla_apply,hd.fderiv,second,Double.Metric.nabla_apply M X,map_add]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  abel

private theorem constant_slot (x a Z : Ambient) :
    r.cartesian.nabla (fun _ => Z) x a = r.cartesian.Γ x a Z := by
  rw [Double.Metric.nabla_apply,fderiv_const_apply,zero_apply,zero_add]

theorem derivative (x a v z : Ambient) :
    Chart.formD r.cartesian.dot θ x a v z =
      r.cartesian.dot x (B x a v) z - r.cartesian.dot x (A x a) v * r.cartesian.dot x (A x (N x)) z -
        r.cartesian.dot x (N x) v * r.cartesian.dot x (B x a (N x) + A x (A x a)) z := by
  have hd := (smooth r w).differentiable (by simp) x
  have hn := (normal_smooth r w).differentiable (by simp) x
  have ha := (nabla r w).differentiable (by simp) x
  have hg := r.cartesian.dot_diff (mem_univ x)
  have hz := differentiableAt_const (𝕜 := ℝ) (x := x) z
  have hv := differentiableAt_const (𝕜 := ℝ) (x := x) v
  have h₀ := (hg.clm_apply (ha.clm_apply hv)).clm_apply hz
  have h₁ := (hg.clm_apply hn).clm_apply hv
  have h₂ := (hg.clm_apply (ha.clm_apply hn)).clm_apply hz
  have he := ((hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x)).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) z x)).fderiv
  have hθ : fderiv ℝ (fun y => θ y v z) x a = fderiv ℝ θ x a v z := by
    rw [he]
    simp
  rw [Chart.formD_apply hd,← hθ]
  simp only [scalar]
  have h₁₂ : DifferentiableAt ℝ (fun y => r.cartesian.dot y (N y) v *
    r.cartesian.dot y (A y (N y)) z) x := h₁.mul h₂
  rw [fderiv_fun_sub h₀ h₁₂,fderiv_fun_mul h₁ h₂,sub_apply,add_apply,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    r.cartesian.vector_compatible (mem_univ x) (ha.clm_apply hv) hz,
    r.cartesian.vector_compatible (mem_univ x) hn hv,
    r.cartesian.vector_compatible (mem_univ x) (ha.clm_apply hn) hz,
    slot r w hv,slot r w hn,constant_slot r,constant_slot r]
  simp only [map_add,add_apply]
  unfold Double.Metric.Γ
  ring

end Curvature.Initial.SelectedTheta
