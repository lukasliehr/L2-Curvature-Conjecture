import Curvature.Geometry.FoliatedMetric
import Curvature.Geometry.Optical.Bundle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Optical phases in normal coordinates

Definition 10.57 (st:geometry:optical-def), with the time and spatial
manifolds of st:geometry:normal-foliation. All smoothness and eikonal
hypotheses are imposed on the given open set alone.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical
open NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "S" => 𝓘(ℝ,E)

/-- An optical function with the positive time sign. -/
structure Phase (a : Data (E := E) I M) (U : Set (I × M)) where
  dimension : 3 ≤ finrank ℝ (ℝ × E)
  isOpen : IsOpen U
  u : I × M → ℝ
  smooth : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ u U
  null : ∀ p ∈ U, a.metric p (gradient A a.metric u p) (gradient A a.metric u p) = 0
  regular : ∀ p ∈ U, mvfderiv A u p ≠ 0
  positive : ∀ p ∈ U, 0 < act a.T u p

namespace Phase

variable {a : Data (E := E) I M} {U : Set (I × M)} (f : Phase a U)
    {p : I × M}

def b (p : I × M) := (act a.T f.u p)⁻¹

/-- Spatial gradient as an ambient vector. The leaf identity is proved below. -/
def spatialGradient : TangentField (ℝ × E) (I × M) :=
  gradient A a.metric f.u + act a.T f.u • a.T

def N : TangentField (ℝ × E) (I × M) := (-f.b) • f.spatialGradient

def L : TangentField (ℝ × E) (I × M) := a.T + f.N

def Lbar : TangentField (ℝ × E) (I × M) := a.T - f.N

def sectionAt (t : I) (c : ℝ) : Set (I × M) := {p ∈ U | p.1 = t ∧ f.u p = c}

theorem smooth_timeDerivative : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ (act a.T f.u) U :=
  smooth_action a.smooth f.isOpen a.T_smooth.contMDiffOn f.smooth

theorem smooth_b : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ f.b U :=
  f.smooth_timeDerivative.inv₀ (fun p hp => (f.positive p hp).ne')

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem positive_b (hp : p ∈ U) : 0 < f.b p := inv_pos.mpr (f.positive p hp)

theorem smooth_spatialGradient : SmoothOn f.spatialGradient U :=
  (smooth_gradient a.smooth f.isOpen f.smooth).add_section
    (f.smooth_timeDerivative.smul_section a.T_smooth.contMDiffOn)

theorem smooth_N : SmoothOn f.N U := f.smooth_b.neg.smul_section f.smooth_spatialGradient

theorem smooth_L : SmoothOn f.L U := a.T_smooth.contMDiffOn.add_section f.smooth_N

theorem smooth_Lbar : SmoothOn f.Lbar U := a.T_smooth.contMDiffOn.sub_section f.smooth_N

theorem spatialGradient_perp (p : I × M) :
    a.metric p (a.T p) (f.spatialGradient p) = 0 := by
  change a.metric p (a.T p) (gradient A a.metric f.u p + act a.T f.u p • a.T p) = _
  rw [map_add, map_smul, smul_eq_mul, a.unit, a.metric_symm, a.smooth.gradient_pairing]
  unfold act
  ring

theorem spatialGradient_sq (hp : p ∈ U) :
    a.metric p (f.spatialGradient p) (f.spatialGradient p) = (act a.T f.u p)^2 := by
  have he : f.spatialGradient p = gradient A a.metric f.u p + act a.T f.u p • a.T p := rfl
  nth_rw 1 [he]
  rw [map_add, add_apply, map_smul, smul_apply, f.spatialGradient_perp, smul_zero, add_zero,
    he, map_add, f.null p hp, map_smul, a.smooth.gradient_pairing, smul_eq_mul]
  unfold act
  ring

theorem orthogonal (p : I × M) : a.metric p (a.T p) (f.N p) = 0 := by
  change a.metric p (a.T p) ((-f.b p) • f.spatialGradient p) = _
  rw [map_smul, f.spatialGradient_perp, smul_zero]

theorem unit (hp : p ∈ U) : a.metric p (f.N p) (f.N p) = 1 := by
  change a.metric p ((-f.b p) • f.spatialGradient p) ((-f.b p) • f.spatialGradient p) = _
  rw [map_smul (a.metric p), smul_apply, map_smul, smul_eq_mul, smul_eq_mul, f.spatialGradient_sq hp, b]
  have h := f.positive p hp
  field_simp

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem horizontal_iff (a : Data (E := E) I M) (p : I × M) (v : TangentSpace A p) :
    a.metric p (a.T p) v = 0 ↔ (v : ℝ × E).1 = 0 := by
  let w : TangentSpace S p.2 := (v : ℝ × E).2
  let y : TangentSpace A p := (0,w)
  have he : v = (v : ℝ × E).1 • Data.timeField E p + y :=
    NormalFoliation.split (v : ℝ × E)
  have hz : a.metric p (a.T p) y = 0 := by
    have H := a.orthogonal p.1 p.2 w
    rw [leaf_deriv] at H
    exact H
  nth_rw 1 [he]
  rw [map_add, map_smul, a.normal_time, hz, add_zero, smul_eq_mul]
  simp [(a.lapse_pos p).ne']

theorem horizontal_N (p : I × M) : (f.N p : ℝ × E).1 = 0 :=
  (horizontal_iff a p _).mp (f.orthogonal p)

theorem spatialGradient_leaf (hp : p ∈ U) :
    f.spatialGradient p =
      (0, gradient S (a.h p.1) (fun x => f.u (p.1,x)) p.2) := by
  let v : TangentSpace S p.2 := (f.spatialGradient p : ℝ × E).2
  have he : f.spatialGradient p = (0,v) :=
    Prod.ext ((horizontal_iff a p _).mp (f.spatialGradient_perp p)) rfl
  rw [he]
  have h : v = gradient S (a.h p.1) (fun x => f.u (p.1,x)) p.2 := by
    have hh := (a.riemannian p.1 p.1.property).toSmoothMetric
    apply hh.nondegenerate p.2
    ext w
    rw [hh.gradient_pairing]
    have hu := (f.smooth.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
    have hD := mfderiv_comp p.2 hu ((leaf_smooth p.1).mdifferentiable (by simp) p.2)
    have H : a.metric p (f.spatialGradient p) (mfderiv S A (fun x => (p.1,x)) p.2 w) =
        mvfderiv S (fun x => f.u (p.1,x)) p.2 w := by
      change a.metric p (gradient A a.metric f.u p + act a.T f.u p • a.T p) _ =
        mfderiv S 𝓘(ℝ,ℝ) (f.u ∘ fun x => (p.1,x)) p.2 w
      rw [map_add, add_apply, map_smul, smul_apply, a.smooth.gradient_pairing,
        a.orthogonal, smul_zero, add_zero, hD]
      rfl
    rw [he, leaf_deriv, a.metric_apply] at H
    simpa only [mul_zero, zero_mul, zero_add] using H
  rw [h]

theorem screen_valid (hp : p ∈ U) : (Screen.mk (a.smooth.flat p) (a.T p) (f.N p)).Valid := by
  refine ⟨a.metric_symm p, a.unit p, f.unit hp, f.orthogonal p, ?_⟩
  intro x hx
  obtain ⟨c,hc⟩ := a.lorentzian.frame p
  have H := hc.observer_pos (a.metric_symm p) (a.unit p) (v := x.val)
    (fun h => hx (Subtype.ext h))
  have hz : (a.metric p).toBilinForm x.val (a.T p) = 0 :=
    (a.metric_symm p _ _).trans x.property.1
  rw [Observer.form_apply, hz, mul_zero, add_zero] at H
  exact H

def screen : ScreenField a.smooth U where
  isOpen := f.isOpen
  T := a.T
  N := f.N
  smoothT := a.T_smooth.contMDiffOn
  smoothN := f.smooth_N
  valid _ hp := f.screen_valid hp

theorem screen_dim (hp : p ∈ U) :
    finrank ℝ (f.screen.fibre p).plane = finrank ℝ (ℝ × E) - 2 := by
  letI := tangent_finite A p
  rw [(f.screen.validAt hp).finrank_plane, tangent_finrank (I := A) p]

end Phase
end Curvature.Optical
