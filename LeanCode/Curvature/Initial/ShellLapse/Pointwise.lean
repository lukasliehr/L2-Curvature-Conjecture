import Curvature.Initial.ShellOuter.Bounds
import Curvature.Initial.ShellPointwise.Gradient
import Curvature.Initial.SelectedLog.Hessian
import Curvature.Initial.SelectedNormal.Exterior

/-!
# Exterior Hessian of the lapse

The second spatial row bounds the ordinary second derivative. Subtract
the connection on each Cartesian pair and only then resolve the first
slot in the projected frame and the second in the ambient frame.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ShellLapse
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open CapArea (frame)
open Extension.Classical (Choices Setup)
open Annulus (CutoffInput Parameters)
open Cap.Outer (F actual)
open Sobolev (classicalGradient axis)
open Continuity (dV)
open ForcedStrip (Low)
open ShellPointwise (gradLength)
open SelectedCartesian (core outer core_open)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Choices} {A : Setup c} {p : Parameters A} {D : CutoffInput p}
    {Cm C : ℝ} {u : Inversion.Seed}
local notation "ε" => D.d.η.toReal
variable (r : Bounds.Regular D.g u) (w : Sphere)
    (ho : ShellOuter.Control r D.k C D.d.η.toReal) (hm : AuxiliaryMetric.Result D Cm)
local notation "a" => r.a w
local notation "T" => Low.symbols D.g
local notation "Z" => F (frame w) (actual D.g D.k u)

private theorem scalar_le (b : Ambient →L[ℝ] ℝ) {B : ℝ}
    (h : ∀ i, |b (axis i)| ≤ B) {v : Ambient} (hv : ‖v‖ ≤ 2) :
    |b v| ≤ 6*B := by
  conv_lhs => rw [← Sobolev.sum_coord_axis v,map_sum]
  simp only [map_smul,smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have hi (i : Fin 3) : |v i * b (axis i)| ≤ 2 * B := by
    rw [abs_mul]
    exact mul_le_mul ((PiLp.norm_apply_le v i).trans hv) (h i) (abs_nonneg _) (by norm_num)
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i).trans_eq (by simp; ring)

theorem projection (x : Ambient) (i : Fin 3) :
    ‖r.project w x (Continuity.frame (D.g x) i)‖ ≤ 2 := by
  refine (LapseCoefficients.euclidean ((Annulus.Auxiliary.elliptic D).bounds x) _).trans ?_
  have he := SelectedLog.projection_sq r w x (Continuity.frame (D.g x) i)
  have hh : Continuity.length (D.g x) (Continuity.frame (D.g x) i) = 1 := by
    rw [Continuity.length,Continuity.frame,Continuity.frame_pairing (D.positive x),
      real_inner_self_eq_norm_sq,Sobolev.norm_axis,one_pow,Real.sqrt_one]
  rw [hh] at he
  exact (mul_le_mul_of_nonneg_left (le_of_sq_le_sq he zero_le_one) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (mul_one _)

def majorant (D : CutoffInput p) (u : Inversion.Seed) (w : Sphere) (C : ℝ) (x : Ambient) :=
  ‖F (frame w) (actual D.g D.k u) x‖ + 3 * (C * D.d.η.toReal) * ‖Low.symbols D.g x‖

include ho

theorem ordinary_entry (x : Ambient) (i j : Fin 3) :
    Z x (Cap.Outer.lapse,some (.inl i,some (.inl j))) =
      fderiv ℝ (fun y => fderiv ℝ a y (axis j)) x (axis i) := by
  rw [Cap.Outer.F_entry ho.smooth ho.homogeneous _ _ x rfl [i,j] [] rfl,ho.a_eq]
  rw [show Cap.Outer.angular (frame w) (fun z => r.a z.2 z.1) [] = r.a w from
    funext fun _ => Cap.Outer.angular_zero ..]
  rfl

theorem hessian_entry {x : Ambient} (hx : x ∈ coreᶜ) (i j : Fin 3) :
    |r.cartesian.hess a x (axis i) (axis j)| ≤ majorant D u w C x := by
  have he : |fderiv ℝ (fun y => fderiv ℝ a y (axis j)) x (axis i)| ≤ ‖Z x‖ := by
    rw [← ordinary_entry r w ho]
    exact PiLp.norm_apply_le (Z x) _
  have hg (b : Fin 3) : |fderiv ℝ a x (axis b)| ≤ C * ε := by
    change |classicalGradient a x b| ≤ _
    rw [← ho.F_a]
    exact (PiLp.norm_apply_le (Z x) _).trans (ho.F_le (frame w) (ShellOuter.outer_subset hx))
  rw [r.cartesian.hessian_apply (W := fun _ => axis j) (SelectedLog.a_smooth r w).contDiffAt
    (differentiableAt_const _) (axis i),Double.Metric.nabla_apply,
    fderiv_const_apply,zero_apply,zero_add]
  refine (abs_sub ..).trans (add_le_add he ?_)
  conv_lhs => rw [← Sobolev.sum_coord_axis (r.cartesian.Γ x (axis i) (axis j)),map_sum]
  simp only [map_smul,smul_eq_mul,SelectedCartesian.gamma_axis r]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have hb (b : Fin 3) : |T x (b,i,j) * fderiv ℝ a x (axis b)| ≤ ‖T x‖ * (C * ε) := by
    rw [abs_mul]
    exact mul_le_mul (PiLp.norm_apply_le (T x) _) (hg b) (abs_nonneg _) (norm_nonneg _)
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i).trans_eq (by simp; ring)

theorem mixed_le {x : Ambient} (hx : x ∈ coreᶜ) :
    SelectedLog.mixed r w a x ≤ 324 * majorant D u w C x := by
  rw [← SelectedLog.norm_row]
  refine (Parabolic.Interior.Mixed.norm_le _ (B := 6 * (6 * majorant D u w C x)) ?_).trans ?_
  · rintro ⟨i,j⟩
    exact scalar_le ((r.cartesian.hess a x).flip (Continuity.frame (D.g x) j))
      (fun b => scalar_le (r.cartesian.hess a x (axis b)) (hessian_entry r w ho hx b)
        (SelectedNormal.frame_le D x j)) (projection r w x i)
  · exact le_of_eq (by simp; ring)

end Curvature.Initial.ShellLapse
