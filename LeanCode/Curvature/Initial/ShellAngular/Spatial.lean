import Curvature.Initial.ShellAngular.Implicit
import Curvature.Initial.ShellAngular.Angular

/-!
# Spatial Hessian of the inverse remainder

Lift each Cartesian direction through the graph differential.
The graph relation bounds the lift in the product norm, and its
second derivative gives the spatial Hessian directly. In
particular no bound on third derivatives of the inverse is used.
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


open Coercivity (radial radial_unit)
open SelectedRound (extension)
local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

variable {V : Seed} {m : ℝ} {w : Sphere} {x : Ambient}

def clock : Label := (1,0)

structure Spatial (V : Seed) (x : Ambient) (w : Sphere) (m : ℝ)
    (X : Label →L[ℝ] Ambient) (f : Label → ℝ) (z : Label) : Prop where
  control : Pointwise V x w m
  onto : Function.Surjective X
  lower : ∀ a, ‖a‖ ≤ ‖X a‖
  time : X clock = w.val
  smooth : ContDiffAt ℝ ∞ f z
  value : flatGraph X w f z = (x,w.val)
  speed : 1 + fderiv ℝ f z clock ∈ Icc (1/2:ℝ) 2
  relation : ∀ᶠ y in 𝓝 z, f y + extension V (flatGraph X w f y) = 0

namespace Spatial
variable {X : Label →L[ℝ] Ambient} {f : Label → ℝ} {z : Label}
    (h : Spatial V x w m X f z)
local notation "δ" => fderiv ℝ f z
local notation "s" => (1 + δ clock)
local notation "U" => velocity X w f z
local notation "A" => Optical.Dx V w x

include h

theorem extended : ContDiffAt ℝ ∞ (extension V) (flatGraph X w f z) := by
  rw [h.value]
  exact h.control.extended

theorem first (a : Label) : δ a + A (U a) = 0 := by
  have hh := implicit_first h.smooth (smooth_flat h.smooth X w) h.extended h.relation a
  rw [first_flat h.smooth,h.value,h.control.DX] at hh
  exact hh

theorem vertical : U clock = s • w.val := by
  rw [velocity,h.time,add_smul,one_smul]

theorem lapse : 1 + A w.val = s⁻¹ := by
  have hh := h.first clock
  rw [h.vertical,map_smul,smul_eq_mul] at hh
  refine eq_inv_of_mul_eq_one_left ?_
  linarith only [hh]

theorem lift (v : Ambient) : ∃ a : Label, U a = v ∧ ‖a‖ ≤ (1+m) * ‖v‖ := by
  obtain ⟨b,hb⟩ := h.onto v
  let L : Label →L[ℝ] Ambient := X + (fderiv ℝ f z).smulRight w.val
  have he (a : Label) : L a = U a := rfl
  have hs : s ≠ 0 := ne_of_gt ((by norm_num : (0:ℝ) < 1/2).trans_le h.speed.1)
  let a := b - (δ b / s) • clock
  have ha : U a = v := by
    rw [← he]
    unfold a
    rw [map_sub,map_smul,he,he,h.vertical,smul_smul,div_mul_cancel₀ _ hs,
      velocity,hb,add_sub_cancel_right]
  refine ⟨a,ha,(h.lower a).trans ?_⟩
  have hd : |δ a| ≤ m * ‖v‖ := by
    have hh := h.first a
    rw [ha] at hh
    rw [eq_neg_of_add_eq_zero_left hh,abs_neg]
    exact (A).le_of_opNorm_le h.control.dx v
  have hx : X a = v - δ a • w.val := eq_sub_of_add_eq ha
  rw [hx,add_mul,one_mul]
  refine (norm_sub_le ..).trans (add_le_add le_rfl ?_)
  rw [norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs]
  exact hd

theorem second (a b : Label) :
    dd (extension V) (x,w.val) (U a,0) (U b,0) = -(s⁻¹ * dd f z a b) := by
  have hh := implicit_second h.smooth (smooth_flat h.smooth X w) h.extended h.relation a b
  rw [h.value,first_flat h.smooth,first_flat h.smooth,second_flat h.smooth,h.control.DX,
    map_smul,smul_eq_mul]
    at hh
  rw [← h.lapse]
  linarith only [hh]

theorem bound {K : ℝ} (hk : 0 ≤ K) (hh : ∀ a b, |dd f z a b| ≤ K * ‖a‖ * ‖b‖)
    (v t : Ambient) :
    |dd (extension V) (x,w.val) (v,0) (t,0)| ≤ 2 * K * (1+m)^2 * ‖v‖ * ‖t‖ := by
  obtain ⟨a,ha,ha'⟩ := h.lift v
  obtain ⟨b,hb,hb'⟩ := h.lift t
  have hs : |s⁻¹| ≤ 2 := by
    have hd := h.speed.1
    rw [abs_of_nonneg (inv_nonneg.mpr (by linarith only [hd] : 0 ≤ s)),inv_le_iff_one_le_mul₀
      (by linarith only [hd] : 0 < s)]
    linarith only [hd]
  rw [← ha,← hb,h.second,abs_neg,abs_mul,ha,hb]
  have hm := h.control.nonneg
  exact (mul_le_mul hs ((hh a b).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left ha' hk) hb' (norm_nonneg _) (by positivity)))
    (abs_nonneg _) (by norm_num)).trans_eq (by ring)

end Spatial
end Curvature.Initial.ShellAngular
