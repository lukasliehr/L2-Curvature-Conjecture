import Curvature.Initial.RowFields.Result
import Curvature.Initial.RowForms
import Curvature.Initial.RowProjection

/-!
# Norms of the Cartesian row factors

Lemma `st:fd084-1:field-norms`. A single constant controls the geometric
and symbol fields with their respective sizes. The improved increment
for a symbol has no divided-difference term.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowFields
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open StructuredSymbol (Pair)
open Rows (Side Kind Low High)
open Rows.Side Rows.Kind
open Sobolev (classicalGradient axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

def cost (C₁ Ctr c : ℝ) :=
  max 1 (max (16*C₁) (max (RowForms.cost C₁ Ctr c) (RowProjection.cost C₁ Ctr c)))

theorem cost_one (C₁ Ctr c : ℝ) : 1 ≤ cost C₁ Ctr c := le_max_left ..

variable (P : Pair) {w : Sphere}
local notation "C" => cost P.C₁ P.Ctr P.caps.c

theorem scalar_cost : 16*P.C₁ ≤ C :=
  (le_max_left ..).trans (le_max_right ..)

theorem form_cost : RowForms.cost P.C₁ P.Ctr P.caps.c ≤ C :=
  (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))

theorem projected_cost : RowProjection.cost P.C₁ P.Ctr P.caps.c ≤ C :=
  (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))

theorem low_bound (s : Side) (a : Low) (hw : w ∈ (side P s).cap) :
    FirstBound P w (low P s a w) (C * weight P a.kind) := by
  have hc : 8*P.C₁ ≤ C :=
    (mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ) ≤ 16)
      (zero_le_one.trans P.C₁_ge)).trans (scalar_cost P)
  have he := (RowRegular.low P s a).slice w
  cases a with
  | form b i j =>
    exact (RowForms.low P s b i j hw).enlarge
      (mul_le_mul_of_nonneg_right (form_cost P) P.ε_pos.le)
  | alpha i =>
    exact (alpha P s w i he).enlarge (mul_le_mul_of_nonneg_right hc P.ε_pos.le)
  | tangent i =>
    exact (along P s sym w (fun x => (P.G.phase w).project x (axis i))
      (fun x => projected_axis P w x i) he).enlarge (mul_le_mul_of_nonneg_right hc P.nonneg)
  | normal k =>
    exact (along P s k w (P.G.N w)
      (fun x => (unit P w x).trans_le (by norm_num)) he).enlarge
        (mul_le_mul_of_nonneg_right hc (weight_nonneg P _))

theorem high_bound (s : Side) (a : High) (hw : w ∈ (side P s).cap) :
    eLpNorm (high P s a w) 2 volume ≤ ENNReal.ofReal (C * weight P a.kind) := by
  cases a with
  | form b i j k =>
    exact (RowForms.high P s b i j k hw).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (form_cost P) P.ε_pos.le))
  | hessian k i j =>
    exact (second P s k w i j ((RowRegular.high P s _).slice w)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (scalar_cost P) (weight_nonneg P _)))

theorem gain_nonneg : 0 ≤ gain P :=
  add_nonneg (Real.sqrt_nonneg _) (div_nonneg P.caps.scale_pos.le P.d_pos.le)

theorem increment_bound (a : Low) (ha : isNormal a = false) (hw : w ∈ P.pair.left.cap) :
    P.G.traceSup w (low P left a w - low P left a P.pair.left.center) ≤
      ENNReal.ofReal (C * weight P a.kind * gain P) := by
  have hh : √P.caps.scale ≤ gain P :=
    le_add_of_nonneg_right (div_nonneg P.caps.scale_pos.le P.d_pos.le)
  have hc (k : Kind) : RowProjection.cost P.C₁ P.Ctr P.caps.c * weight P k * √P.caps.scale ≤
      C * weight P k * gain P :=
    mul_le_mul (mul_le_mul_of_nonneg_right (projected_cost P) (weight_nonneg P _)) hh
      (Real.sqrt_nonneg _) (mul_nonneg (zero_le_one.trans (cost_one ..)) (weight_nonneg P _))
  cases a with
  | form b i j =>
    exact (RowForms.increment P b i j hw).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (form_cost P) P.ε_pos.le)
        (gain_nonneg P)))
  | alpha i => exact (RowProjection.alpha P i hw).trans (ENNReal.ofReal_le_ofReal (hc geo))
  | tangent i => exact (RowProjection.tangent P i hw).trans (ENNReal.ofReal_le_ofReal (hc sym))
  | normal k => contradiction

theorem result : Result P C :=
  ⟨cost_one ..,fun s a _ => low_bound P s a,fun s a _ => high_bound P s a,
    fun a ha _ => increment_bound P a ha,fun i _ hw =>
      (RowProjection.tangent P i hw).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (projected_cost P) P.nonneg) (Real.sqrt_nonneg _))),
    RowRegular.low P,RowRegular.high P⟩

end Curvature.Initial.RowFields
