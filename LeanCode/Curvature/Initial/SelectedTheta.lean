import Curvature.Initial.SelectedTheta.Pointwise
import Curvature.Initial.NormalLapseEstimate.Ambient

/-!
# Global auxiliary shape bounds from the increasing normal

For `st:fd089-2:selected-graphs`, the global covariant estimates
of the normal suffice. The second derivative tensor keeps both
connection terms. The quadratic part of the shape derivative is
integrable in the required metric volume by the fourth norm of
the first normal derivative.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedTheta
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Inversion (Seed)
open SelectedCartesian (firstLength second secondLength)
open Continuity (length frame dV)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

def cost (C : ℝ) := 12 * (C + C^2)

theorem cost_one {C : ℝ} (hc : 1 ≤ C) : 1 ≤ cost C := by
  unfold cost
  linarith [sq_nonneg C]

theorem cost_nonneg {C : ℝ} (hc : 0 ≤ C) : 0 ≤ cost C := by
  unfold cost
  positivity

structure Result {g : Field} {u : Seed} (r : Bounds.Regular g u)
    (w : Sphere) (C ε : ℝ) : Prop where
  two : eLpNorm (thetaLength r w) 2 (dV g) ≤ ENNReal.ofReal (C * ε)
  four : eLpNorm (thetaLength r w) 4 (dV g) ≤ ENNReal.ofReal (C * ε)
  derivative : eLpNorm (nablaThetaLength r w) 2 (dV g) ≤ ENNReal.ofReal (C * ε)

variable {g : Field} {u : Seed} {C ε : ℝ} (r : Bounds.Regular g u) (w : Sphere)
local notation "N" => r.N w
local notation "A" => r.cartesian.nabla (r.N w)
local notation "B" => second r.cartesian (r.N w)
local notation "Y" => firstLength r.cartesian (r.N w)
local notation "Z" => secondLength r.cartesian (r.N w)

/-- The diagonal cap constants use exactly the same metric frame and
extended form, with no change in tensor conventions. -/
theorem geometry_lengths {P : PacketInput.Parameters} (d : PacketInput.Base P ε) (w : Sphere) :
    d.geometry.thetaLength w = thetaLength d.graph.toRegular w ∧
    d.geometry.nablaThetaLength w = nablaThetaLength d.graph.toRegular w := ⟨rfl,rfl⟩

theorem first_continuous : Continuous Y := by
  have hf := NormalLapseEstimate.frame_continuous (data r)
  have hg := (contDiffOn_univ.mp r.cartesian.dot_regular).continuous
  have ha := (nabla r w).continuous
  exact Continuous.sqrt (continuous_finsetSum _ fun i _ =>
    (((hg.clm_apply (ha.clm_apply (hf i))).clm_apply (ha.clm_apply (hf i))).sqrt).pow 2)

theorem second_continuous : Continuous Z := by
  have hf := NormalLapseEstimate.frame_continuous (data r)
  have hg := (contDiffOn_univ.mp r.cartesian.dot_regular).continuous
  have ha := (nabla r w).continuous
  have hd := (nabla r w).continuous_fderiv (by simp)
  have hc := (christoffel r).continuous
  have hb (i j : Fin 3) : Continuous (fun x => B x (frame (g x) i) (frame (g x) j)) :=
    (((hd.clm_apply (hf i)).clm_apply (hf j)).add
      ((hc.clm_apply (hf i)).clm_apply (ha.clm_apply (hf j)))).sub
        (ha.clm_apply ((hc.clm_apply (hf i)).clm_apply (hf j)))
  exact Continuous.sqrt (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (((hg.clm_apply (hb i j)).clm_apply (hb i j)).sqrt).pow 2)

theorem bound {q : ℝ≥0∞} (he : 0 ≤ ε) (hC : 0 ≤ C)
    (hh : eLpNorm Y q (dV g) ≤ ENNReal.ofReal (C * ε)) :
    eLpNorm (thetaLength r w) q (dV g) ≤ ENNReal.ofReal (cost C * ε) := by
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := Y) (c := 6) ?_ q).trans
    ((mul_le_mul_right hh _).trans ?_)
  · filter_upwards with x
    rw [Real.norm_of_nonneg (show 0 ≤ thetaLength r w x from Real.sqrt_nonneg _),
      Real.norm_of_nonneg (show 0 ≤ Y x from Real.sqrt_nonneg _)]
    exact theta_le r w x
  rw [← ENNReal.ofReal_mul (by norm_num),← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (by unfold cost; linarith [sq_nonneg C]) he)

theorem squared (he : 0 ≤ ε) (hu : ε ≤ 1) (hC : 0 ≤ C)
    (hfour : eLpNorm Y 4 (dV g) ≤ ENNReal.ofReal (C * ε)) :
    eLpNorm (fun x => Y x ^ 2) 2 (dV g) ≤ ENNReal.ofReal (C^2 * ε) := by
  have h : eLpNorm (fun x => Y x ^ 2) 2 (dV g) = eLpNorm Y 4 (dV g) ^ 2 := by
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs,ENNReal.rpow_two,ENNReal.ofReal_ofNat,
      show (2:ℝ≥0∞) * 2 = 4 by norm_num] using
      eLpNorm_norm_rpow (μ := dV g) (p := 2) Y (by norm_num : (0:ℝ) < 2)
  rw [h]
  refine (pow_le_pow_left₀ zero_le hfour 2).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity),mul_pow]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (by rw [sq]; exact mul_le_of_le_one_left he hu) (sq_nonneg _))

theorem estimate (he : 0 ≤ ε) (hu : ε ≤ 1) (hC : 0 ≤ C)
    (hfirst : eLpNorm Y 2 (dV g) ≤ ENNReal.ofReal (C * ε))
    (hfour : eLpNorm Y 4 (dV g) ≤ ENNReal.ofReal (C * ε))
    (hsecond : eLpNorm Z 2 (dV g) ≤ ENNReal.ofReal (C * ε)) :
    Result r w (cost C) ε := by
  refine ⟨bound r w he hC hfirst,bound r w he hC hfour,?_⟩
  let f := fun x => Y x ^ 2
  have hh : eLpNorm (Z + f) 2 (dV g) ≤ ENNReal.ofReal ((C+C^2) * ε) := by
    rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (eLpNorm_add_le (second_continuous r w).aestronglyMeasurable
      ((first_continuous r w).pow 2).aestronglyMeasurable (by norm_num)).trans
        (add_le_add hsecond (squared r w he hu hC hfour))
  rw [cost,mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 12)]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := Z + f) ?_ 2).trans
    (mul_le_mul_right hh _)
  filter_upwards with x
  rw [Real.norm_of_nonneg (show 0 ≤ nablaThetaLength r w x from Real.sqrt_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ (Z + f) x from add_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))]
  exact nablaTheta_le r w x

end Curvature.Initial.SelectedTheta
