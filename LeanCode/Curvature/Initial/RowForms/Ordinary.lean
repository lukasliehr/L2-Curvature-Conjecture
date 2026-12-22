import Curvature.Initial.RowForms.Metric
import Curvature.Initial.RowForms.Connection

/-!
# Uniform H¹ estimate for each Cartesian second-form entry

The ordinary partial is the covariant one plus two Christoffel
contractions. Their L² cost is quadratic before using ε ≤ 1.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowForms
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field Ambient)
open StructuredSymbol (Pair)
open Sobolev (classicalGradient Gradient axis)
open DiagonalCaps (H1real)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


def ordinaryCost (C : ℝ) := 432 * C + 12 * C * (72 * C)

def thetaCost (C : ℝ) := 3 * ordinaryCost C + 72 * C

theorem ordinaryCost_nonneg {C : ℝ} (hc : 0 ≤ C) : 0 ≤ ordinaryCost C := by
  unfold ordinaryCost
  positivity

theorem thetaCost_nonneg {C : ℝ} (hc : 0 ≤ C) : 0 ≤ thetaCost C := by
  have hh := ordinaryCost_nonneg hc
  unfold thetaCost
  positivity

variable (P : Pair) (w : Sphere)
local notation "ε" => P.ε
local notation "C" => P.C₁
local notation "ν" => P.pair.left.center
local notation "d₀" => P.d
local notation "h₀" => P.caps.scale
local notation "T" => P.G.theta


theorem derivative_two (i j k : Fin 3) :
    eLpNorm (ordinary (T w) i j k) 2 volume ≤ ENNReal.ofReal (ordinaryCost C * ε) := by
  have hc := P.C₁_ge
  have he := P.ε_pos
  have ht := theta_smooth P w
  have hh := correction_bound P ht (M := 72 * C) (by positivity)
    (fun a b => theta_component P w (Or.inr rfl) a b) i j k
  rw [← sub_add_cancel (ordinary (T w) i j k) (correction P (T w) i j k),
    ← connection_eq P ht]
  refine (eLpNorm_add_le (cov_continuous P ht i j k).aestronglyMeasurable
    (correction_continuous P ht i j k).aestronglyMeasurable (by norm_num)).trans
      ((add_le_add (cov_two P w i j k) hh).trans_eq ?_)
  rw [ordinaryCost,add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]

theorem gradient_two (j k : Fin 3) :
    eLpNorm (classicalGradient (entry P w j k)) 2 volume ≤ ENNReal.ofReal (3 * ordinaryCost C * ε) := by
  let a := fun i : Fin 3 => fun x => ‖ordinary (T w) i j k x‖
  have hc (i : Fin 3) : Continuous (a i) :=
    (ordinary_smooth (theta_smooth P w) i j k).continuous.norm
  have hh (i : Fin 3) : eLpNorm (a i) 2 volume ≤ ENNReal.ofReal (ordinaryCost C * ε) :=
    (eLpNorm_norm _).trans_le (derivative_two P w i j k)
  refine (eLpNorm_mono (g := ∑ i, a i) fun x => ?_).trans
    ((eLpNorm_sum_le (s := Finset.univ) (fun i _ => (hc i).aestronglyMeasurable)
      (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
      ((Finset.sum_le_sum (fun i _ => hh i)).trans_eq ?_))
  · have hpos : 0 ≤ ∑ i, a i x := Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [Finset.sum_apply,Real.norm_of_nonneg hpos]
    apply le_of_sq_le_sq _ hpos
    rw [Sobolev.gradient_norm_sq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
  simp

theorem theta (i j : Fin 3) :
    Bound (entry P w i j) (thetaCost C * ε) := by
  have hc := zero_le_one.trans P.C₁_ge
  have he := P.ε_pos.le
  have ho := ordinaryCost_nonneg hc
  refine ⟨smooth P w i j,RowRegular.theta_compact P w i j,mul_nonneg (thetaCost_nonneg hc) he,
    (theta_component P w (Or.inl rfl) i j).trans (ENNReal.ofReal_le_ofReal ?_),
    (gradient_two P w i j).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) he
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) he

end Curvature.Initial.RowForms
