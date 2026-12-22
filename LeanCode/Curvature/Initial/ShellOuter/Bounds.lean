import Curvature.Initial.ShellOuter.Norm

/-!
# Exterior first-order estimates in Euclidean volume

Use the decaying cap rows for all spatial derivatives. For the auxiliary
metric, the two angular differences of order zero vanish outside radius
3/2. Their pointwise estimates on the remaining band are integrable
against the same weight.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace Real Manifold ENNReal
noncomputable section

namespace Curvature.Initial.ShellOuter
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Inversion (Seed)
open CapArea (Frame frame)
open Extension.Classical (Choices Setup)
open Annulus (CutoffInput Parameters)
open Cap.Outer (Phase Chosen Result actual V F band region)
open Sobolev (directional classicalGradient axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Choices} {A : Setup c} {p : Parameters A} {D C η : ℝ}
    {g k : Field} {u : Seed} {w : Sphere}

open SelectedCartesian (core outer FirstBounds)
open Cap.Outer (mass mass_nonneg weight weight_pos)

open SelectedCartesian (da dN dTheta da_smooth dN_smooth dTheta_smooth angular_normal)
open Cap.Outer (restriction theta reference angular angular_zero angular_one)

namespace Control
variable {r : Bounds.Regular g u} (h : Control r k C η)
local notation "Z" => actual g k u

include h

theorem cost_nonneg : 0 ≤ cost C * η := by
  rw [cost,mul_assoc]
  exact mul_nonneg (by have := mass_nonneg 3; positivity) h.nonneg

theorem dominant : 54 * (C * η) ≤ cost C * η := by
  rw [cost,mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (mass_nonneg _))) h.nonneg

theorem normal_point (w : Sphere) {x : Ambient} (hx : x ∈ coreᶜ) :
    ‖classicalGradient (r.N w) x‖ ≤ cost C * η :=
  (h.derivative_le w x).trans ((mul_le_mul_of_nonneg_left (h.F_le (frame w) (outer_subset hx))
    (by norm_num)).trans h.dominant)

variable {E : Type*} [NormedAddCommGroup E] {f : Ambient → E}

theorem volume (w : Sphere) (he : ∀ x, ‖f x‖ ≤ 54 * ‖F (frame w) Z x‖) :
    eLpNorm f 2 outer ≤ ENNReal.ofReal (cost C * η) := by
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono outer_subset le_rfl)).trans ?_
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall he) 2).trans
    ((mul_le_mul_right (h.volume_le (frame w)) _).trans ?_)
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 54)]
  exact ENNReal.ofReal_le_ofReal h.dominant

theorem support (flat : ∀ x : Ambient, 1 ≤ ‖x‖ → g x = 1) {x : Ambient}
    (hx : 3/2 < ‖x‖) (w : Sphere) : r.a w x = 1 ∧ r.N w x = w.val := by
  obtain ⟨_,q⟩ := h.phase
  have he : (fun y => u (y,w)) =ᶠ[𝓝 x] fun y => ⟪y,w.val⟫ :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono
      fun y hy => q.flat _ (le_of_lt hy) w
  have hg : classicalGradient (fun y => u (y,w)) x = w.val := by
    refine PiLp.ext fun i => ?_
    change fderiv ℝ (fun y => u (y,w)) x (axis i) = _
    rw [he.fderiv_eq,Cap.Outer.flat_first]
  have hm := flat x (by linarith)
  have hc : Cap.Outer.State.G (Cap.Outer.state g k u (x,w.val)) = 1 := hm
  rw [← q.a_eq r k,← q.Y_eq r k,Cap.Outer.State.Y,Cap.Outer.State.a,Cap.Outer.State.square,
    q.covector,hg,hc,inv_one,Parabolic.Graph.form_one,real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere,one_pow,Real.sqrt_one,inv_one,one_smul,euclideanOperator_one]
  exact ⟨rfl,rfl⟩

theorem compact (w : Sphere) (he : ∀ x, ‖f x‖ ≤ 6 * ‖V (frame w) Z x‖)
    (hz : ∀ x : Ambient, 3/2 < ‖x‖ → f x = 0) :
    eLpNorm f 2 outer ≤ ENNReal.ofReal (cost C * η) := by
  have hn := h.nonneg
  have ha (x) (hx : x ∈ region) : ‖f x‖ ≤ 24 * (C * η) * weight x := by
    rcases le_or_gt ‖x‖ (3/2) with hy|hy
    · have h₁ := Cap.Outer.weight_band (show x ∈ band from ⟨hx,hy⟩)
      refine (he x).trans ((mul_le_mul_of_nonneg_left (h.V_le (frame w) hx)
        (by norm_num)).trans ?_)
      exact (le_mul_of_one_le_right (by positivity : 0 ≤ 6 * (C * η)) h₁).trans_eq (by ring)
    rw [hz x hy,norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hn) (weight_pos _).le
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono outer_subset le_rfl)).trans
    ((Cap.Outer.restrict_bound ha MeasureTheory.volume).trans ?_)
  rw [Cap.Outer.mass_eq 3 le_rfl,← ENNReal.ofReal_mul (by positivity),cost,mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  nlinarith only [hn]

theorem normal (w : Sphere) :
    FirstBounds outer (classicalGradient (r.N w)) (cost C) η :=
  ⟨h.volume w (h.derivative_le w),h.volume w (h.second_le w)⟩

theorem theta (w : Sphere) :
    FirstBounds outer (dTheta r w) (cost C) η :=
  ⟨h.volume w (h.dTheta_le w),h.volume w (h.DdTheta_le w)⟩

theorem lapse (w : Sphere) (flat : ∀ x : Ambient, 1 ≤ ‖x‖ → g x = 1) :
    FirstBounds outer (da r w) (cost C) η := by
  refine ⟨h.compact w (h.da_le w) ?_,h.volume w (h.Dda_le w)⟩
  intro x hx
  have ha : (fun z => r.a z x) = fun _ => 1 := funext fun z => (h.support flat hx z).1
  refine PiLp.ext fun i => ?_
  rw [SelectedCartesian.da_apply,ha]
  simp [AngularChain.d,Function.comp_def]

theorem error (w : Sphere) (flat : ∀ x : Ambient, 1 ≤ ‖x‖ → g x = 1) :
    FirstBounds outer (dN r w) (cost C) η := by
  refine ⟨h.compact w (h.dN_le w) ?_,h.volume w (h.DdN_le w)⟩
  intro x hx
  have ha : (fun z => r.N z x - z.val) = fun _ => 0 :=
    funext fun z => sub_eq_zero.mpr (h.support flat hx z).2
  refine PiLp.ext fun ⟨i,j⟩ => ?_
  rw [SelectedCartesian.dN_apply,ha]
  simp [AngularChain.d,Function.comp_def]

end Control

end Curvature.Initial.ShellOuter
