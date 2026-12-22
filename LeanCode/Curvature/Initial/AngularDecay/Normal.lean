import Curvature.Initial.AngularDecay.Exterior

/-!
# Rapid convergence of the lapse, normal and second form

The moving reference for the normal is the actual direction.
The spatial derivative of this reference vanishes, and hence
the full array of the second form tends rapidly to zero.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.AngularDecay
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box)
open ForcedStrip (Phase Direction S2 Regular JointRegular AmbientTensor)
open Sobolev (axis)
open RicciCoordinates (Mat form field)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Parabolic.Graph (Data form_one)
namespace ArcChart

variable (B : ArcChart F w d)

variable (hg : Data 1 g k) (hs : S2 F)
include hg hs

theorem gradient :
    B.Joint (F.gradient g) (fun t => (d.arc t).val) := by
  have hh := (B.inverse_metric hg).apply (B.du hs)
  have he : (form (1:Mat 3)).IsInvertible := RicciCoordinates.form_invertible
    (by simp : (1:Mat 3).det ≠ 0)
  simp only [he.inverse_apply_self] at hh
  exact hh

theorem normSq :
    B.Joint (fun z x => form (g x) (F.gradient g z x) (F.gradient g z x))
      (fun _ => 1) := by
  have hh := ((B.metric hg).apply (B.gradient hg hs)).apply (B.gradient hg hs)
  simp only [form_one,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow] at hh
  exact hh

theorem lapse : B.Joint (F.a g) (fun _ => 1) := by
  let ψ := fun x : ℝ => (Real.sqrt x)⁻¹
  have hf : ContDiffAt ℝ ∞ ψ 1 :=
    (contDiffAt_id.sqrt (by norm_num : (1:ℝ) ≠ 0)).inv (by simp)
  have hh := B.normSq hg hs
  have he := Fast.map hh.limit hf
  simp only [Function.comp_def,ψ,Real.sqrt_one,inv_one] at he
  exact ⟨hh.regular.inv_sqrt (fun z _ hx => hs.gradient_pos hg.positive z hx),he⟩

theorem normal :
    B.Joint (F.N g) (fun t => (d.arc t).val) := by
  have hh := (B.lapse hg hs).smul (B.gradient hg hs)
  simp only [one_smul] at hh
  exact hh

def project (d : Direction w) (v : Ambient) (t : ℝ) :=
  v - form 1 v (d.arc t).val • (d.arc t).val

theorem projection (v : Ambient) :
    B.Joint (fun z x => F.projection g z x v) (project d v) :=
  (Joint.const B v).sub
    ((((B.metric hg).apply (Joint.const B v)).apply (B.normal hg hs)).smul (B.normal hg hs))

theorem vectorDP (v : Ambient) :
    B.Joint (fun z x => F.vectorDP g z (F.N g z) x v) (fun _ => 0) := by
  have hn := B.normal hg hs
  have hp := B.projection hg hs v
  have hh := ((hn.differential hs).apply hp).add (((B.symbols hg).apply hp).apply hn)
  simp only [zero_apply,add_zero] at hh
  exact hh

theorem theta (v u : Ambient) :
    B.Joint (fun z x => F.theta g z x v u) (fun _ => 0) := by
  have hh := ((B.metric hg).apply (B.vectorDP hg hs v)).apply (B.projection hg hs u)
  simp only [map_zero,zero_apply] at hh
  exact hh

theorem tensor : B.Joint (F.thetaArray g) (fun _ => 0) :=
  Joint.array fun i => B.theta hg hs (axis (i.2 0)) (axis (i.2 1))

theorem v : B.Fixed (F.v w g d) 0 := by
  have hh := (B.lapse hg hs).first hs
  simp only [deriv_const'] at hh
  exact hh

theorem secondLapse : B.Fixed (F.secondLapse w g d) 0 := by
  have hh := (B.lapse hg hs).second hs
  simp only [deriv_const'] at hh
  exact hh

theorem W : B.Fixed (F.W w g d) d.e := by
  have hh := (B.normal hg hs).first hs
  rw [d.arc_jet.first.deriv] at hh
  exact hh

theorem Z : B.Fixed (F.Z w g d) (-w.val) := by
  have hh := (B.normal hg hs).second hs
  rw [d.arc_jet.second.deriv] at hh
  exact hh

theorem T₁ : B.Fixed (F.T₁ w g d) 0 := by
  have hh := (B.tensor hg hs).first hs
  simp only [deriv_const'] at hh
  exact hh

theorem T₂ : B.Fixed (F.T₂ w g d) 0 := by
  have hh := (B.tensor hg hs).second hs
  simp only [deriv_const'] at hh
  exact hh

end ArcChart
end Curvature.Initial.AngularDecay
