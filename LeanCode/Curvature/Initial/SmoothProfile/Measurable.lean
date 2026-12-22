import Curvature.Initial.SmoothProfile.Lapse

/-!
# Measurability of the mixed Hessian seminorm

A maximizing pair extends to nearby points by projecting the
second vector onto the new tangent plane and normalizing both
lengths. This gives lower semicontinuity without making a
measurable choice of maximizing vectors.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ContDiff Topology Manifold Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SmoothProfile
open Angular (Sphere Space planeAt)
open CapArea (frame)
open Bounds (State)
open PacketInput (Parameters Input Word)
open Optical.NormalData (plus)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

open ForcedStrip.Low (symbolLength symbols)

variable {P : Parameters} {ε : ℝ} (D : Input P ε) (w : Sphere)

theorem dot_continuous : Continuous D.geometry.metric.dot :=
  continuousOn_univ.mp D.geometry.metric.dot_regular.continuousOn

theorem length_continuous {V : Space → Space} (hv : Continuous V) :
    Continuous (fun x => D.geometry.metric.length x (V x)) :=
  (((dot_continuous D).clm_apply hv).clm_apply hv).sqrt

theorem gradLog_continuous : Continuous (gradLog D w) := by
  have hi := continuousOn_univ.mp D.geometry.metric.inverse_regular.continuousOn
  exact length_continuous D (hi.clm_apply ((log_smooth D w).continuous_fderiv (by simp)))

theorem symbols_continuous : Continuous (symbolLength D.g) := by
  suffices hh : ContDiff ℝ ∞ (symbols D.g) from hh.continuous.norm
  refine (contDiff_piLp 2).mpr ?_
  rintro ⟨i,j,k⟩
  have hm := RicciCoordinates.chart_metric D.geometry.metric.metric₂ D.graph.metric.smooth.contDiffOn
  have hc := contDiffOn_univ.mp hm.smooth_christoffel
  have he (x : Space) : symbols D.g x (i,j,k) =
      D.geometry.metric.Γ x (Sobolev.axis j) (Sobolev.axis k) i :=
    RicciCoordinates.Γ_chart D.geometry.metric.metric₂ D.graph.metric.smooth.contDiffOn (mem_univ x) i j k
  simp_rw [he]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    ((hc.clm_apply contDiff_const).clm_apply contDiff_const)

theorem normalized_length (x v : Space) (hv : D.geometry.metric.length x v ≠ 0) :
    D.geometry.metric.length x ((D.geometry.metric.length x v)⁻¹ • v) = 1 := by
  apply (sq_eq_sq₀ (Metric.nonneg ..) zero_le_one).mp
  rw [D.geometry.metric.length_sq (mem_univ x),map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,
    ← D.geometry.metric.length_sq (mem_univ x),one_pow]
  field_simp

theorem hessian_lsc {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    LowerSemicontinuous ((D.geometry.phase w).realSize f) := by
  let p := D.geometry.phase w
  have hm := RicciCoordinates.chart_metric D.geometry.metric.metric₂ D.graph.metric.smooth.contDiffOn
  have hc : Continuous (D.geometry.metric.hess f) := continuousOn_univ.mp
    (hm.smooth_scalarHessian hf.contDiffOn).continuousOn
  have hn : Continuous p.N := continuousOn_univ.mp p.normal_regular.continuousOn
  intro x c h
  obtain ⟨⟨a,b⟩,⟨ha,hb,hp⟩,he,_⟩ := p.real_attained (mem_univ x) f
  change D.geometry.metric.length x a = 1 at ha
  change D.geometry.metric.length x b = 1 at hb
  let V := fun y => p.project y b
  have hv : Continuous V := continuous_const.sub
    (((dot_continuous D).clm_apply hn).clm_apply continuous_const |>.smul hn)
  have heq : V x = b := p.project_fixed (mem_univ x) ((p.mem_plane (mem_univ x) b).mpr hp)
  have hz : D.geometry.metric.length x (V x) = 1 := by rw [heq,hb]
  let A := fun y => (D.geometry.metric.length y a)⁻¹ • a
  let B := fun y => (D.geometry.metric.length y (V y))⁻¹ • V y
  have h₁ := length_continuous D (V := fun _ => a) continuous_const
  have h₂ := length_continuous D hv
  have hA : ContinuousAt A x :=
    (h₁.continuousAt.inv₀ (by rw [ha]; norm_num)).smul continuousAt_const
  have hB : ContinuousAt B x :=
    (h₂.continuousAt.inv₀ (by rw [hz]; norm_num)).smul hv.continuousAt
  have hi : ContinuousAt (fun y => ‖D.geometry.metric.hess f y (A y) (B y)‖) x :=
    ((hc.continuousAt.clm_apply hA).clm_apply hB).norm
  have hj : c < ‖D.geometry.metric.hess f x (A x) (B x)‖ := by
    simp only [A,B,ha,hb,inv_one,one_smul,heq]
    exact h.trans_eq he.symm
  filter_upwards [hi.eventually (lt_mem_nhds hj),
    h₁.continuousAt.eventually_ne (show D.geometry.metric.length x a ≠ 0 by rw [ha]; norm_num),
    h₂.continuousAt.eventually_ne (show D.geometry.metric.length x (V x) ≠ 0 by rw [hz]; norm_num)] with y hy hy₁ hy₂
  obtain ⟨_,_,_,hl⟩ := p.real_attained (mem_univ y) f
  refine lt_of_lt_of_le hy (hl (A y,B y) ⟨normalized_length D _ _ hy₁,normalized_length D _ _ hy₂,?_⟩)
  exact (p.mem_plane (mem_univ y) _).mp ((p.plane y).smul_mem _ (p.project_mem (mem_univ y) b))

theorem hessLog_measurable : Measurable (hessLog D w) :=
  (hessian_lsc D w (log_smooth D w)).measurable

end Curvature.Initial.SmoothProfile
