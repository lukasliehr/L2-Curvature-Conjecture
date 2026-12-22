import Curvature.Initial.GluedLeaves.Differential

/-!
# Constants and global differential bound

The dependence on the Cartesian cutoff enters only through
the real parameter L, evaluated at the supremum of its first
derivative. The common constant allows for the factor 8/3 in
the global height estimate and the numerical pullback bound.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.GluedLeaves
open Parabolic.Graph (Field Ambient Label Plane Φ point pointMap slope vertical horizontal)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open SelectedStrip (Preparation)
open StripSelection (Frame phase)
open CutoffData (U R)
open SelectedCutoff (cost cost_nonneg)
open Extension.Classical (Setup Matrix3)
open Sobolev (axis classicalGradient)
open GlobalHeight (height Y inverse)
open RicciCoordinates (form)
open Inversion (Seed)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}
    {L C ε : ℝ} {w : Sphere} {x : Ambient} {g : Field} {u : Seed}

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

def K (P : Preparation p) (L : ℝ) := OverlapCylinder.K P * (8/7 + L)

def constant (P : Preparation p) (L : ℝ) :=
  max 4 (max (K P L) (8/3 * K P L))

def threshold (P : Preparation p) (L : ℝ) :=
  min (min 1 (OverlapCylinder.threshold P)) (4 * constant P L)⁻¹

theorem four (P : Preparation p) (L : ℝ) : 4 ≤ constant P L := le_max_left ..

theorem one (P : Preparation p) (L : ℝ) : 1 ≤ constant P L :=
  (by norm_num : (1:ℝ) ≤ 4).trans (four P L)

theorem K_one (P : Preparation p) (hL : 0 ≤ L) : 1 ≤ K P L :=
  one_le_mul_of_one_le_of_one_le (OverlapCylinder.K_one _) (by linarith)

theorem threshold_mem (P : Preparation p) (L : ℝ) : threshold P L ∈ Ioc (0:ℝ) 1 := by
  have hc := one P L
  exact ⟨lt_min (lt_min zero_lt_one (OverlapCylinder.threshold_mem P).1) (by positivity),
    (min_le_left ..).trans (min_le_left ..)⟩

theorem smallness (P : Preparation p) (h : ε ≤ threshold P L) :
    ε ≤ OverlapCylinder.threshold P ∧ ε ≤ P.threshold ∧ constant P L * ε ≤ 1/4 := by
  have hc := one P L
  obtain ⟨he,hε⟩ := le_min_iff.mp h
  have ho := (le_min_iff.mp he).2
  have hh := (le_div_iff₀' (by positivity : 0 < 4 * constant P L)).mp
    (hε.trans_eq (one_div _).symm)
  exact ⟨ho,ho.trans (OverlapCylinder.threshold_mem P).2,by linarith only [hh]⟩

variable (P : Preparation p) (d : CutoffInput p)
    (S : Strip.Uniform d.d.η.toReal P.D₀ P.CL P.CG d.g d.k)
    (B : Frame) (a : CutoffData.Spatial)
local notation "F" => phase S B
local notation "εd" => d.d.η.toReal

theorem close (hs : εd ≤ OverlapCylinder.threshold P) (w : Sphere) (x : Ambient) :
    ‖Optical.Dx (U a F) w x - innerSL ℝ w.val‖ ≤ K P (cost a) * εd := by
  let V := fun y => R F (y,w)
  have he : (fun y => U a F (y,w)) = ⇑(innerSL ℝ w.val) + (a.φ * V) := by
    funext y
    rw [SelectedCutoff.formula,Pi.add_apply,innerSL_apply_apply,real_inner_comm _ w.val]
    rfl
  have hK := K_one P (cost_nonneg a)
  have hε : 0 ≤ εd := ENNReal.toReal_nonneg
  have hp := zero_le_one.trans hK
  by_cases hx : x ∈ (F).inside w
  · have hh : OverlapCylinder.Result ((F).f w) ((F).dt w) (OverlapCylinder.K P) εd :=
      OverlapCylinder.estimate P d hs S (B.orthogonal w)
    have h := StripSelection.s2 S B
    obtain ⟨hv,hd⟩ := uncut h hh hx
    have hu : DifferentiableAt ℝ V x :=
      (SelectedCutoff.smooth_R h hx).differentiableAt (by simp)
    have ha := a.smooth.differentiable (by simp) x
    rw [Optical.Dx,he,((innerSL ℝ w.val).hasFDerivAt.add (ha.mul hu).hasFDerivAt).fderiv,
      add_sub_cancel_left,fderiv_mul ha hu]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (a.range x).1,Real.norm_eq_abs]
    refine (add_le_add (mul_le_mul (a.range x).2 hd (norm_nonneg _) zero_le_one)
      (mul_le_mul hv (SelectedCutoff.derivative_le a x) (norm_nonneg _)
        ((abs_nonneg _).trans hv))).trans_eq ?_
    unfold K
    ring
  have hb : 3/2 < ‖x‖ := lt_of_lt_of_le (by norm_num : (3:ℝ)/2 < 7/4)
    (le_of_not_gt fun h' => hx (StripSelection.ball_subset S B w (mem_ball_zero_iff.mpr h')))
  have he' : (fun y => U a F (y,w)) =ᶠ[𝓝 x] ⇑(innerSL ℝ w.val) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hb)] with y hy
    rw [CutoffData.U_exterior a F (le_of_lt hy),innerSL_apply_apply,real_inner_comm]
  rw [Optical.Dx,he'.fderiv_eq,ContinuousLinearMap.fderiv,sub_self,norm_zero]
  exact mul_nonneg hp hε

end Curvature.Initial.GluedLeaves
