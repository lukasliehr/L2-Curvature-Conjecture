import Curvature.Initial.ShellOuter.Fields

/-!
# Exterior Cartesian derivatives of the normal and shape tensor

For the mixed normal row subtracting the reference has no effect after
spatial differentiation. The shape tensor slots use the full projected
ambient extension before angular differentiation.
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

include h

theorem F_N (w : Sphere) (x : Ambient) (a j : Fin 3) :
    F (frame w) Z x (Cap.Outer.normal j,some (.inl a,none)) =
      classicalGradient (r.N w) x a j := by
  rw [Cap.Outer.F_entry h.smooth h.homogeneous _ _ x rfl [a] [] rfl,h.N_eq]
  rw [show angular (frame w) (fun z => r.N z.2 z.1 j) [] =
    (fun y => r.N w y j) from funext fun _ => angular_zero ..]
  exact project_gradient (SelectedCartesian.normal_smooth r w) x a j

theorem F_NN (w : Sphere) (x : Ambient) (b a j : Fin 3) :
    F (frame w) Z x (Cap.Outer.normal j,some (.inl b,some (.inl a))) =
      classicalGradient (classicalGradient (r.N w)) x b a j := by
  rw [Cap.Outer.F_entry h.smooth h.homogeneous _ _ x rfl [b,a] [] rfl,h.N_eq]
  rw [show angular (frame w) (fun z => r.N z.2 z.1 j) [] =
    (fun y => r.N w y j) from funext fun _ => angular_zero ..]
  have hs := SelectedCartesian.normal_smooth r w
  change fderiv ℝ (fun y => fderiv ℝ (fun z => r.N w z j) y (axis a)) x (axis b) = _
  simp_rw [project_gradient hs]
  let T := (EuclideanSpace.proj (𝕜 := ℝ) j).comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => Ambient) a)
  exact DFunLike.congr_fun (T.hasFDerivAt.comp x
    ((Cap.gradient_smooth hs).differentiable (by simp) x).hasFDerivAt).fderiv (axis b)

theorem F_dN (w : Sphere) (x : Ambient) (a : Fin 3) (i : Fin 2) (j : Fin 3) :
    F (frame w) Z x (Cap.Outer.normal j,some (.inl a,some (.inr i))) =
      classicalGradient (dN r w) x a (i,j) := by
  rw [Cap.Outer.F_entry h.smooth h.homogeneous _ _ x rfl [a] [i] rfl,h.N_eq,
    ← project_gradient (dN_smooth r w)]
  have he (y : Ambient) :
      dN r w y (i,j) = angular (frame w) (fun z => r.N z.2 z.1 j) [i] y -
        AngularChain.d (fun z => z.val j) w (frame w i) := by
    rw [← h.V_dN,Cap.Outer.V_entry h.smooth h.homogeneous _ _ y rfl [i] rfl,
      h.normal_error,angular_one,angular_one]
    have hn := AngularChain.extension (((EuclideanSpace.proj (𝕜 := ℝ) j).contMDiff.comp
      (angular_normal r y)) w)
    have hw := AngularChain.extension (((EuclideanSpace.proj (𝕜 := ℝ) j).contMDiff.comp
      (contMDiff_coe_sphere (n := 2))) w)
    have hd := fderiv_fun_sub (hn.differentiableAt (by simp)) (hw.differentiableAt (by simp))
    exact DFunLike.congr_fun hd (frame w i).val
  rw [funext he,fderiv_sub_const]
  rfl

theorem F_dTheta (w : Sphere) (x : Ambient) (i : Fin 2) (j l : Fin 3) :
    F (frame w) Z x (theta j l,some (.inr i,none)) = dTheta r w x (i,j,l) := by
  rw [Cap.Outer.F_entry h.smooth h.homogeneous _ _ x rfl [] [i] rfl,h.theta_eq]
  rfl

theorem F_DdTheta (w : Sphere) (x : Ambient) (a : Fin 3) (i : Fin 2) (j l : Fin 3) :
    F (frame w) Z x (theta j l,some (.inl a,some (.inr i))) =
      classicalGradient (dTheta r w) x a (i,j,l) := by
  rw [Cap.Outer.F_entry h.smooth h.homogeneous _ _ x rfl [a] [i] rfl,h.theta_eq]
  exact project_gradient (dTheta_smooth r w) x a (i,j,l)

end Control

end Curvature.Initial.ShellOuter
