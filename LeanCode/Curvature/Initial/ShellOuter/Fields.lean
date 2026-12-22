import Curvature.Initial.ShellOuter.Identification

/-!
# Pointwise exterior slots and the derivatives of the lapse

All angular slots use the chosen round frame. In particular the
second derivatives are those of the normal minus the identity map.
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

open SelectedCartesian (da dN dTheta da_smooth dN_smooth dTheta_smooth angular_normal)
open Cap.Outer (restriction theta reference angular angular_zero angular_one)

namespace Control
variable {r : Bounds.Regular g u} (h : Control r k C η)
local notation "Z" => actual g k u

theorem project_gradient {ι : Type} [Fintype ι] {f : Ambient → EuclideanSpace ℝ ι}
    (hf : ContDiff ℝ ∞ f) (x : Ambient) (j : Fin 3) (i : ι) :
    fderiv ℝ (fun y => f y i) x (axis j) = classicalGradient f x j i :=
  DFunLike.congr_fun
    (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
      (hf.differentiable (by simp) x).hasFDerivAt).fderiv) (axis j)

theorem angular_error (r : Bounds.Regular g u) (x : Ambient) :
    ContMDiff (𝓡 2) 𝓘(ℝ,Ambient) ∞ (fun z => r.N z x - z.val) :=
  (angular_normal r x).sub (contMDiff_coe_sphere (n := 2))

include h

theorem V_a (w : Sphere) (x : Ambient) :
    V (frame w) Z x (Cap.Outer.lapse,none) = r.a w x - 1 := by
  rw [Cap.Outer.V_entry h.smooth h.homogeneous _ _ x rfl [] rfl,h.lapse_error,angular_zero]

theorem V_da (w : Sphere) (x : Ambient) (i : Fin 2) :
    V (frame w) Z x (Cap.Outer.lapse,some (.inr i,none)) = da r w x i := by
  rw [Cap.Outer.V_entry h.smooth h.homogeneous _ _ x rfl [i] rfl,h.lapse_error,angular_one]
  change fderiv ℝ (fun v => r.a (Coercivity.radial v) x - 1) w.val _ = _
  rw [fderiv_sub_const]
  rfl

theorem V_N (w : Sphere) (x : Ambient) (j : Fin 3) :
    V (frame w) Z x (Cap.Outer.normal j,none) = (r.N w x - w.val) j := by
  rw [Cap.Outer.V_entry h.smooth h.homogeneous _ _ x rfl [] rfl,h.normal_error,angular_zero]

theorem V_dN (w : Sphere) (x : Ambient) (i : Fin 2) (j : Fin 3) :
    V (frame w) Z x (Cap.Outer.normal j,some (.inr i,none)) = dN r w x (i,j) := by
  rw [Cap.Outer.V_entry h.smooth h.homogeneous _ _ x rfl [i] rfl,h.normal_error,angular_one]
  have he := AngularChain.first_at (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
    (angular_error r x w) (frame w i)
  rw [ContinuousLinearMap.fderiv] at he
  exact he

theorem V_ddN (w : Sphere) (x : Ambient) (i l : Fin 2) (j : Fin 3) :
    V (frame w) Z x (Cap.Outer.normal j,some (.inr i,some (.inr l))) =
      AngularChain.H (fun z => r.N z x - z.val) w (frame w i) (frame w l) j := by
  rw [Cap.Outer.V_entry h.smooth h.homogeneous _ _ x rfl [i,l] rfl,h.normal_error]
  let T : Ambient →L[ℝ] ℝ := EuclideanSpace.proj j
  let f := fun z : Sphere => r.N z x - z.val
  have ht : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (T ∘ f) w :=
    T.contMDiff.contMDiffAt.comp w (angular_error r x w)
  have he := AngularChain.second_at T.contDiff.contDiffAt (angular_error r x w)
    (frame w i) (frame w l)
  have hT : fderiv ℝ T = (fun _ => T) := funext fun _ => T.fderiv
  rw [hT,fderiv_const_apply,zero_apply,zero_apply,zero_add] at he
  exact (Cap.Outer.angular_two (AngularChain.extension ht) (frame w i) (frame w l)).trans he

theorem F_a (w : Sphere) (x : Ambient) (j : Fin 3) :
    F (frame w) Z x (Cap.Outer.lapse,some (.inl j,none)) =
      classicalGradient (r.a w) x j := by
  rw [Cap.Outer.F_entry h.smooth h.homogeneous _ _ x rfl [j] [] rfl,h.a_eq]
  simp_rw [show angular (frame w) (fun z => r.a z.2 z.1) [] = r.a w from
    funext fun _ => angular_zero ..]
  rfl

theorem F_da (w : Sphere) (x : Ambient) (j : Fin 3) (i : Fin 2) :
    F (frame w) Z x (Cap.Outer.lapse,some (.inl j,some (.inr i))) =
      classicalGradient (da r w) x j i := by
  rw [Cap.Outer.F_entry h.smooth h.homogeneous _ _ x rfl [j] [i] rfl,h.a_eq]
  exact project_gradient (da_smooth r w) x j i

end Control

end Curvature.Initial.ShellOuter
