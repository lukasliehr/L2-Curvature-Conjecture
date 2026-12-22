import Curvature.Initial.ShellOuter.Rows
import Curvature.Initial.SelectedCartesian.Angular
import Curvature.Parabolic.Interior.Mixed.Array

/-!
# Comparing field lengths with the ordered exterior arrays

The largest row family here has three spatial directions, two angular
directions and nine Cartesian components. The same coefficient works
for its subfamilies.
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

open Parabolic.Interior.Mixed (norm_le)
open SelectedCartesian (core outer)

def cost (C : ℝ) := (54 + 24 * Cap.Outer.mass 3) * C

theorem cost_one (hc : 1 ≤ C) : 1 ≤ cost C :=
  one_le_mul_of_one_le_of_one_le (by linarith [Cap.Outer.mass_nonneg 3]) hc

theorem outer_subset : coreᶜ ⊆ region := by
  intro x hx
  exact (by norm_num [Cap.Outer.r₀] : Cap.Outer.r₀ ≤ 3/4).trans
    (SelectedCartesian.mem_outer.mp hx)

theorem pair_norm {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : PiLp 2 (fun _ : ι => EuclideanSpace ℝ κ)) {B : ℝ}
    (h : ∀ i j, |v i j| ≤ B) :
    ‖v‖ ≤ (Fintype.card ι : ℝ) * (Fintype.card κ * B) :=
  norm_le v fun i => norm_le (v i) fun j => h i j

private theorem triple_norm (v : Sobolev.Gradient 3 (Sobolev.Gradient 3 Ambient)) {B : ℝ}
    (h : ∀ i j l, |v i j l| ≤ B) : ‖v‖ ≤ 54 * B := by
  have hp := (abs_nonneg _).trans (h 0 0 0)
  refine (norm_le v fun i => pair_norm (v i) (h i)).trans ?_
  simp only [Fintype.card_fin,Nat.cast_ofNat]
  linarith

open SelectedCartesian (da dN dTheta da_smooth dN_smooth dTheta_smooth angular_normal)
open Cap.Outer (restriction theta reference angular angular_zero angular_one)

namespace Control
variable {r : Bounds.Regular g u} (h : Control r k C η)
local notation "Z" => actual g k u

include h

theorem derivative_le (w : Sphere) (x : Ambient) :
    ‖classicalGradient (r.N w) x‖ ≤ 54 * ‖F (frame w) Z x‖ := by
  refine (pair_norm _ (B := ‖F (frame w) Z x‖) fun a j => ?_).trans ?_
  · rw [← h.F_N,← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ _
  · simp only [Fintype.card_fin,Nat.cast_ofNat]
    linarith [norm_nonneg (F (frame w) Z x)]

theorem second_le (w : Sphere) (x : Ambient) :
    ‖classicalGradient (classicalGradient (r.N w)) x‖ ≤ 54 * ‖F (frame w) Z x‖ := by
  refine triple_norm _ fun b a j => ?_
  rw [← h.F_NN,← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ _

theorem dTheta_le (w : Sphere) (x : Ambient) :
    ‖dTheta r w x‖ ≤ 54 * ‖F (frame w) Z x‖ := by
  refine (norm_le _ (B := ‖F (frame w) Z x‖) ?_).trans ?_
  · rintro ⟨i,j,l⟩
    rw [← h.F_dTheta]
    exact PiLp.norm_apply_le _ _
  · norm_num
    linarith [norm_nonneg (F (frame w) Z x)]

theorem DdTheta_le (w : Sphere) (x : Ambient) :
    ‖classicalGradient (dTheta r w) x‖ ≤ 54 * ‖F (frame w) Z x‖ := by
  refine (pair_norm _ (B := ‖F (frame w) Z x‖) ?_).trans ?_
  · rintro a ⟨i,j,l⟩
    rw [← h.F_DdTheta,← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ _
  · norm_num
    exact le_of_eq (by ring)

theorem Dda_le (w : Sphere) (x : Ambient) :
    ‖classicalGradient (da r w) x‖ ≤ 54 * ‖F (frame w) Z x‖ := by
  refine (pair_norm _ (B := ‖F (frame w) Z x‖) fun a i => ?_).trans ?_
  · rw [← h.F_da,← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ _
  · norm_num
    linarith [norm_nonneg (F (frame w) Z x)]

theorem DdN_le (w : Sphere) (x : Ambient) :
    ‖classicalGradient (dN r w) x‖ ≤ 54 * ‖F (frame w) Z x‖ := by
  refine (pair_norm _ (B := ‖F (frame w) Z x‖) ?_).trans ?_
  · rintro a ⟨i,j⟩
    rw [← h.F_dN,← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ _
  · norm_num
    linarith [norm_nonneg (F (frame w) Z x)]

theorem da_le (w : Sphere) (x : Ambient) :
    ‖da r w x‖ ≤ 6 * ‖V (frame w) Z x‖ := by
  refine (norm_le _ (B := ‖V (frame w) Z x‖) fun i => ?_).trans ?_
  · rw [← h.V_da]
    exact PiLp.norm_apply_le _ _
  · norm_num
    linarith [norm_nonneg (V (frame w) Z x)]

theorem dN_le (w : Sphere) (x : Ambient) :
    ‖dN r w x‖ ≤ 6 * ‖V (frame w) Z x‖ := by
  refine (norm_le _ (B := ‖V (frame w) Z x‖) ?_).trans ?_
  · rintro ⟨i,j⟩
    rw [← h.V_dN]
    exact PiLp.norm_apply_le _ _
  · norm_num

end Control

end Curvature.Initial.ShellOuter
