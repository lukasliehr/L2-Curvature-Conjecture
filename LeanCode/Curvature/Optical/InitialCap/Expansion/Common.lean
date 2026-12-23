import Curvature.Optical.InitialCap.Expansion.Identify

/-!
# The bounds of one slice at all directions

For Lemma `st:fd096-3:expansion`. At zero size the seed is affine and all these bounds hold with
zero on the right side.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (Mat form field)
open Sobolev (axis Gradient classicalGradient)
open Sharp (X)
open DiagonalCaps (H1real)
open CutTrace (Weak)
open SelectedCartesian (da dN dTheta)
open CapArea (frame)
open Cap.Outer (ρ)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The bounds for one slice that enter the expansion, at all directions. -/
structure Common (C : Slice) (K η : ℝ) : Prop where
  regular : ∀ x z, Dx C.u z x ≠ 0
  close : ∀ w x, ‖Dx C.u w x - innerSL ℝ w.val‖ ≤ K * η
  error : ∀ w x, ShellPointwise.errors (C.regular regular) w x ≤ K * η
  dnormal : ∀ w, H1real (classicalGradient ((C.regular regular).N w)) ≤ ENNReal.ofReal (K * η)
  dtheta : ∀ w, H1real (dTheta (C.regular regular) w) ≤ ENNReal.ofReal (K * η)
  trace : ∀ w v (S : Section C.u w v),
    S.two (C.lapseLength w) univ ≤ ENNReal.ofReal (K * η)
  near : ∀ w x, |C.tau w x| ≤ K * η
  core : ∀ w, ∀ x ∈ ball (0:Ambient) (3/4), C.tau w x = C.b w x - 1
  outer_tau : ∀ w, H1real (fun x => (1 - ρ x) • classicalGradient (C.tau w) x) ≤
    ENNReal.ofReal (K * η)
  outer_b : ∀ w, H1real (fun x => (1 - ρ x) • classicalGradient (C.b w) x) ≤
    ENNReal.ofReal (K * η)
  normal : ∀ w v (S : Section C.u w v), ∃ q : X → ℝ, ContDiff ℝ ∞ q ∧ Weak (1/2) q (K * η) ∧
    ∀ y, S.X y ∈ ball (0:Ambient) (3/4) → C.normal w (S.X y) (C.b w) = q y

theorem weak_zero {B : ℝ} (hB : 0 ≤ B) : Weak (1/2) (fun _ : X => (0:ℝ)) B := by
  refine ⟨hB,continuous_const,fun φ => ?_⟩
  have h : CutTrace.test (fun _ : X => (0:ℝ)) φ = 0 := by simp [CutTrace.test]
  rw [h,norm_zero]
  positivity

theorem h1_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : Ambient → E} (hf : ∀ x, f x = 0) (b : ℝ≥0∞) :
    H1real f ≤ b := by
  obtain rfl : f = fun _ => 0 := funext hf
  have hg : classicalGradient (fun _ : Ambient => (0:E)) = fun _ => 0 := by
    funext x
    exact PiLp.ext fun i => by
      rw [classicalGradient,fderiv_fun_const]
      rfl
  have h := SelectedCartesian.h1 (f := fun _ : Ambient => (0:E)) (a := 0) (b := 0)
    contDiff_const (by simp) (by rw [hg]; simp)
  exact h.trans (by simp)

theorem jet_two_zero (w : Sphere) : Coercivity.jet (fun _ : Sphere => (0:ℝ)) 2 w.val = 0 := by
  have h₁ : Coercivity.jet (fun _ : Sphere => (0:ℝ)) 1 = fun _ => 0 := by
    funext x
    change (continuousMultilinearCurryFin1 ℝ Ambient ℝ).symm
      (fderiv ℝ (fun _ : Ambient => (0:ℝ)) x) = 0
    rw [fderiv_fun_const]
    exact map_zero _
  ext v
  change Chart.covDeriv _ (Coercivity.jet (fun _ : Sphere => (0:ℝ)) 1) w.val v = 0
  rw [h₁,Chart.covDeriv_apply,fderiv_fun_const]
  simp

namespace Slice.Affine
variable {C : Slice} (h : C.Affine) (r : Bounds.Regular C.g C.u) (w : Sphere) (x : Ambient)
include h

theorem a_one : r.a w x = 1 := (bridge_b C r w x).symm.trans (h.lapses w x).1

theorem N_eq : r.N w x = w.val := by
  have hn := (bridge_N C r w x).symm.trans (h.normals w x).1
  exact neg_injective hn

theorem DN_zero : C.DN w x = 0 := by
  have hN : C.N w = fun _ => -w.val := funext fun y => (h.normals w y).1
  have hg : (C.phys w).dot = fun _ => form 1 := funext fun y => by
    change form (C.g y) = _
    rw [h.g]
  have hΓ : (C.phys w).Γ x = 0 := by
    ext1 v
    ext1 z
    rw [Double.Metric.Γ,Chart.christoffel_apply,← koszulL_apply,hg,fderiv_fun_const,
      Pi.zero_apply,map_zero]
    exact map_zero _
  rw [Slice.DN,Double.Metric.nabla,hΓ,hN,fderiv_fun_const]
  simp

include r in
theorem theta_zero : C.theta w x = 0 := by
  ext v z
  rw [theta_eq C r,h.DN_zero]
  change -(field C.g x (0:Ambient) _) = 0
  rw [map_zero]
  exact neg_zero

include r in
theorem tau_zero : C.tau w x = 0 := by
  have hk : field C.k x = 0 := by
    ext v z
    rw [field,h.k]
    simp [RicciCoordinates.form_apply]
  have hz : (C.phys w).trace x (0 : Chart.Form Ambient) = 0 := by
    rw [trace_entries C r]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => mul_zero _
  rw [tau_eq C r,h.theta_zero r,hk,hz]
  change -(0:ℝ) - (0 - 0) = 0
  ring

theorem lapseLength_zero : C.lapseLength w x = 0 := by
  have hg (i) : (C.phys w).grad (fun y => delta C.b w y (frame w i)) x = 0 := by
    rw [Double.Metric.grad,Chart.scalarGradient,
      (h.lapse_derivatives w x (.inl rfl) (frame w i) (frame w i)).2.2]
    exact map_zero _
  rw [Slice.lapseLength]
  simp only [hg,map_zero]
  have hl : (C.phys w).length x 0 = 0 := by
    change Continuity.length (C.g x) 0 = 0
    rw [h.g]
    exact (unit_length 0).trans norm_zero
  simp [hl]

theorem errors_zero : ShellPointwise.errors r w x = 0 := by
  have ha : (fun z => r.a z x) = fun _ => 1 := funext fun z => h.a_one r z x
  have hN : (fun z : Sphere => r.N z x - z.val) = fun _ => 0 :=
    funext fun z => sub_eq_zero.mpr (h.N_eq r z x)
  have h₁ : da r w x = 0 := PiLp.ext fun i => by
    change AngularChain.d (fun z => r.a z x) w _ = 0
    rw [ha,angle_const]
  have h₂ : dN r w x = 0 := PiLp.ext fun i => by
    change AngularChain.d (fun z : Sphere => r.N z x - z.val) w _ i.2 = 0
    rw [hN,angle_const]
    rfl
  have h₃ : ShellPointwise.ddN r w x = 0 := by
    rw [ShellPointwise.ddN,hN,Bounds.length]
    have hj (i : Fin 3) : Bounds.jets (fun _ : Sphere => (0:Ambient)) 2 w i = 0 := jet_two_zero w
    simp [hj,Coercivity.square]
  rw [ShellPointwise.errors,h.a_one r,h.N_eq r,h₁,h₂,h₃]
  simp

theorem dTheta_zero : dTheta r w x = 0 := PiLp.ext fun i => by
  change AngularChain.d (fun z => r.theta z x (axis i.2.1) (axis i.2.2)) w _ = 0
  have ht : (fun z => r.theta z x (axis i.2.1) (axis i.2.2)) = fun _ => 0 := funext fun z => by
    rw [← bridge_theta C r,h.theta_zero r]
    rfl
  rw [ht,angle_const]

/-- All bounds hold at zero size. -/
theorem common (K : ℝ) : Common C K 0 := by
  have hr : ∀ x z, Dx C.u z x ≠ 0 := fun x z => by
    rw [h.u]
    exact flat_regular z x
  have hb (w : Sphere) : C.b w = fun _ => 1 := funext fun x => (h.lapses w x).1
  have ht (w : Sphere) : C.tau w = fun _ => 0 := funext fun x => h.tau_zero (C.regular hr) w x
  have hg (c : ℝ) (x : Ambient) : classicalGradient (fun _ : Ambient => c) x = 0 :=
    PiLp.ext fun i => by
      rw [classicalGradient,fderiv_fun_const]
      rfl
  refine ⟨hr,fun w x => ?_,fun w x => ?_,fun w => ?_,fun w => ?_,fun w v S => ?_,fun w x => ?_,
    fun w x _ => ?_,fun w => ?_,fun w => ?_,fun w v S => ?_⟩
  · rw [(h.covector w x).1,sub_self,norm_zero,mul_zero]
  · rw [h.errors_zero,mul_zero]
  · refine h1_zero (fun x => ?_) _
    rw [show (C.regular hr).N w = fun _ => w.val from funext (h.N_eq _ w)]
    exact PiLp.ext fun i => by
      rw [classicalGradient,fderiv_fun_const]
      rfl
  · exact h1_zero (h.dTheta_zero _ w) _
  · rw [Section.two,show C.lapseLength w = fun _ => 0 from funext (h.lapseLength_zero w)]
    simp
  · rw [ht,abs_zero,mul_zero]
  · rw [ht,hb,sub_self]
  · exact h1_zero (fun x => by rw [ht,hg,smul_zero]) _
  · exact h1_zero (fun x => by rw [hb,hg,smul_zero]) _
  · refine ⟨fun _ => 0,contDiff_const,weak_zero (by rw [mul_zero]),fun y _ => ?_⟩
    rw [Slice.normal,hb,fderiv_fun_const]
    rfl

end Slice.Affine

end Curvature.Optical.InitialCap
