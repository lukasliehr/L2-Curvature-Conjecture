import Curvature.Initial.ShellAngular.Spatial

/-!
# Second derivative on simultaneous spatial and angular variations

Use the two mixed slots of the symmetric second differential.
Each is bounded separately by the mixed operator norm.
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

namespace Pointwise
variable (h : Pointwise V x w m) {K L : ℝ}
    (hk : 0 ≤ K) (hX : ∀ a b : Ambient,
      |dd (extension V) (x,w.val) (a,0) (b,0)| ≤ K * ‖a‖ * ‖b‖)

private theorem pair {P Q L : ℝ} (hP : 0 ≤ P) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ L) (hb' : b ≤ L) (h : |Q| ≤ P*a*b) :
    |Q| ≤ P * L^2 := by
  rw [sq,← mul_assoc]
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left ha' hP) hb' hb (mul_nonneg hP (ha.trans ha')))

include h hk hX

theorem DD_bound (a b : Pair) (ha : a.2 ∈ planeAt w) (hb : b.2 ∈ planeAt w)
    (hu : ‖a.1‖ ≤ L) (hv : ‖a.2‖ ≤ L) (ht : ‖b.1‖ ≤ L) (hr : ‖b.2‖ ≤ L) :
    |dd (extension V) (x,w.val) a b| ≤ (K + 3*m) * L^2 := by
  obtain ⟨u,v⟩ := a
  obtain ⟨y,z⟩ := b
  let e : planeAt w := ⟨v,ha⟩
  let f : planeAt w := ⟨z,hb⟩
  have he : ‖e‖ ≤ L := hv
  have hf : ‖f‖ ≤ L := hr
  have h₀ := pair hk (norm_nonneg _) (norm_nonneg _) hu ht (hX u y)
  have h₁ := pair h.nonneg (norm_nonneg _) (norm_nonneg _) hu hf (h.mixed u f)
  have h₂ := pair h.nonneg (norm_nonneg _) (norm_nonneg _) ht he (h.mixed y e)
  have h₃ := pair h.nonneg (norm_nonneg _) (norm_nonneg _) he hf (h.second e f)
  have hs : dd (extension V) (x,w.val) (0,v) (y,0) =
      dd (extension V) (x,w.val) (y,0) (0,v) :=
    (h.extended.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).isSymmSndFDerivAt
      (by simp) _ _
  rw [show (u,v) = (u,(0:Ambient)) + ((0:Ambient),v) by simp,
    show (y,z) = (y,(0:Ambient)) + ((0:Ambient),z) by simp,
    map_add (dd (extension V) (x,w.val)),_root_.add_apply,map_add,map_add,hs]
  rw [← h.DXA u f] at h₁
  rw [← h.DXA y e] at h₂
  rw [← h.DAA e f] at h₃
  exact (abs_add_le ..).trans ((add_le_add
    ((abs_add_le ..).trans (add_le_add h₀ h₁))
    ((abs_add_le ..).trans (add_le_add h₂ h₃))).trans_eq (by ring))

end Pointwise
end Curvature.Initial.ShellAngular
