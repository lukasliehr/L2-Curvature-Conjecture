import Curvature.Initial.ShellAngular.Chain
import Curvature.Initial.AngularDecay.Motion

/-!
# Rotation estimates on the compact coordinate images

The derivative of the last column is tangent. The operator
and its first two derivatives are controlled in one constant
for all six charts.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ShellAngular
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Label Plane Φ point pointMap slope strip horizontal vertical)
open Parabolic.Continuation (remainder)
open Parabolic.Interior (Event)
open OverlapCylinder (ℓ)
open Extension.Classical (Matrix3)
open Local.Rotation (Index)
open RotationCharts (Q coords)
open Strip (Uniform)
open StripSelection (Frame phase)
open ForcedStrip (Phase)
open SelectedAngular (Seed pointSize hessian mixed secondSize mixedSize)
open CutoffData (R)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


abbrev Rotation := Plane → Ambient →L[ℝ] Ambient

def pole (T : Rotation) (l : Plane) := T l (axis 2)
def spin (i : Index) (l : Plane) := euclideanOperator (Q i l)

structure RotationAt (T : Rotation) (l : Plane) (w : Sphere) (C : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ T l
  value : pole T l = w.val
  unit : ∀ᶠ u in 𝓝 l, ‖pole T u‖ = 1
  one : 1 ≤ C
  first : ‖fderiv ℝ T l‖ ≤ C
  second : ‖dd T l‖ ≤ C

theorem spin_smooth (i : Index) :
    ContDiffOn ℝ ∞ (spin i) (ball 0 1) :=
  AngularDecay.ArcChart.opL.contDiff.comp_contDiffOn (RotationCharts.Q_smooth i)

theorem spin_cost :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (i : Index) (l : Plane), l ∈ coords i →
      ‖fderiv ℝ (spin i) l‖ ≤ C ∧ ‖dd (spin i) l‖ ≤ C := by
  have hh (i : Index) :
      ∃ C : ℝ, 1 ≤ C ∧ ∀ l ∈ coords i,
        ‖fderiv ℝ (spin i) l‖ ≤ C ∧ ‖dd (spin i) l‖ ≤ C := by
    have hc := (spin_smooth i).fderiv_of_isOpen isOpen_ball (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))
    have hd := hc.fderiv_of_isOpen isOpen_ball (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))
    obtain ⟨B,hB⟩ := (RotationCharts.coords_compact i).exists_bound_of_continuousOn
      (hc.continuousOn.mono (RotationCharts.coords_inside i))
    obtain ⟨D,hD⟩ := (RotationCharts.coords_compact i).exists_bound_of_continuousOn
      (hd.continuousOn.mono (RotationCharts.coords_inside i))
    exact ⟨max 1 (max B D),le_max_left ..,fun l hl =>
      ⟨(hB l hl).trans ((le_max_left ..).trans (le_max_right ..)),
        (hD l hl).trans ((le_max_right ..).trans (le_max_right ..))⟩⟩
  choose B hB hb using hh
  have hn (i : Index) (_ : i ∈ Finset.univ) : 0 ≤ B i := zero_le_one.trans (hB i)
  have he (i : Index) : B i ≤ 1 + ∑ j, B j :=
    (Finset.single_le_sum hn (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  exact ⟨1 + ∑ i, B i,le_add_of_nonneg_right (Finset.sum_nonneg hn),fun i l hl =>
    ⟨(hb i l hl).1.trans (he i),(hb i l hl).2.trans (he i)⟩⟩

def rotationCost := spin_cost.choose

theorem rotationCost_one : 1 ≤ rotationCost := spin_cost.choose_spec.1

theorem spin_at (i : Index) {l : Plane} {w : Sphere} (hl : l ∈ coords i)
    (hw : Local.Rotation.inverse i l = w.val) :
    RotationAt (spin i) l w rotationCost := by
  have hb := RotationCharts.coords_inside i hl
  have hh := spin_cost.choose_spec.2 i l hl
  refine ⟨(spin_smooth i).contDiffAt (isOpen_ball.mem_nhds hb),
    (RotationCharts.Q_spec i hb).2.2.trans hw,?_,rotationCost_one,hh.1,hh.2⟩
  filter_upwards [isOpen_ball.mem_nhds hb] with u hu
  rw [pole,spin,Local.norm_map (RotationCharts.Q_spec i hu).1,Sobolev.norm_axis]

namespace RotationAt
variable {T : Rotation} {l : Plane} {w : Sphere} {C : ℝ} (h : RotationAt T l w C)
include h

theorem pole_smooth : ContDiffAt ℝ ∞ (pole T) l := h.smooth.clm_apply contDiffAt_const

theorem pole_first (a : Plane) :
    fderiv ℝ (pole T) l a = fderiv ℝ T l a (axis 2) :=
  DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ Ambient (axis 2)).hasFDerivAt.comp l
    (h.smooth.differentiableAt (by simp)).hasFDerivAt).fderiv a

theorem pole_second (a b : Plane) :
    dd (pole T) l a b = dd T l a b (axis 2) :=
  linear_post h.smooth (ContinuousLinearMap.apply ℝ Ambient (axis 2)) a b

theorem tangent (a : Plane) : fderiv ℝ T l a (axis 2) ∈ planeAt w := by
  have hc : (fun t => ⟪pole T t,pole T t⟫) =ᶠ[𝓝 l] fun _ => 1 :=
    h.unit.mono fun t ht => by dsimp only; rw [real_inner_self_eq_norm_sq,ht,one_pow]
  have hd := h.pole_smooth.differentiableAt (by simp)
  have he := Coercivity.inner_deriv hd hd a
  rw [hc.fderiv_eq,fderiv_const_apply,_root_.zero_apply,h.value,h.pole_first,real_inner_comm] at he
  rw [Angular.planeAt_eq,Submodule.mem_orthogonal_singleton_iff_inner_right]
  linarith only [he,real_inner_comm w.val (fderiv ℝ T l a (axis 2))]

theorem d_one {a : Plane} (ha : ‖a‖ = 1) (u : Ambient) :
    ‖fderiv ℝ T l a u‖ ≤ C * ‖u‖ :=
  (fderiv ℝ T l a).le_of_opNorm_le
    (((fderiv ℝ T l).le_of_opNorm_le h.first a).trans_eq (by rw [ha,mul_one])) u

theorem d_two {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (u : Ambient) :
    ‖dd T l a b u‖ ≤ C * ‖u‖ := by
  have h₁ := (dd T l).le_of_opNorm_le h.second a
  rw [ha,mul_one] at h₁
  have h₂ := (dd T l a).le_of_opNorm_le h₁ b
  rw [hb,mul_one] at h₂
  exact (dd T l a b).le_of_opNorm_le h₂ u

end RotationAt
end Curvature.Initial.ShellAngular
