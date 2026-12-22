import Curvature.Initial.RowForms.Caps

/-!
# Cartesian second-form row factors

For `st:fd084-1:field-norms`, the trace and fourth-norm
statements concern the same functions as the rows. The
higher row is the full covariant derivative in both lower
slots. The frozen left difference at the centre vanishes.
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


def lowCost (A B : ℝ) := (fourCost + 2 * B) * formCost A
def highCost (A : ℝ) := formCost A + 12 * A * (fourCost * formCost A)
def incrementCost (A B c : ℝ) := 2 * B * (π * A * c)
def cost (A B c : ℝ) := max 1 (max (lowCost A B) (max (highCost A) (incrementCost A B c)))

theorem cost_one (A B c : ℝ) : 1 ≤ cost A B c := le_max_left ..

open Rows (Side)
open RowFields (side form FirstBound)
variable (P : Pair) (s : Side) (b : Bool) (i j k : Fin 3) {w : Sphere}
local notation "ε" => P.ε
local notation "C" => P.C₁
local notation "c" => P.caps.c
local notation "ν" => P.pair.left.center
local notation "d₀" => P.d
local notation "h₀" => P.caps.scale
local notation "B" => P.Ctr

local notation "K" => cost P.C₁ P.Ctr P.caps.c

theorem h1 (hw : w ∈ (side P s).cap) :
    H1real (coord (form P s b w) i j) ≤ ENNReal.ofReal (2 * formCost C * ε) := by
  rw [mul_assoc]
  exact (uniform P s b i j hw).h1

theorem low (hw : w ∈ (side P s).cap) :
    FirstBound P w (RowFields.low P s (.form b i j) w) (K * ε) := by
  have he := (uniform P s b i j hw).first P w
  have ht : (fourCost + 2*B) * (formCost C * ε) ≤ K * ε := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) P.ε_pos.le
  exact ⟨he.fourth.trans (ENNReal.ofReal_le_ofReal ht),
    he.trace.trans (ENNReal.ofReal_le_ofReal ht)⟩

theorem frozen :
    eLpNorm (RowFields.low P .left (.form b i j) ν) 4 volume ≤ ENNReal.ofReal (K * ε) := by
  have he := P.caps.radius
  have ht := P.caps.scale_pos
  exact (low P .left b i j (w := ν) (mem_closedBall_self (by positivity))).fourth

theorem entry_four (hw : w ∈ (side P s).cap) :
    eLpNorm (coord (form P s b w) i j) 4 volume ≤
      ENNReal.ofReal (fourCost * formCost C * ε) := by
  rw [mul_assoc]
  exact (uniform P s b i j hw).fourth

theorem entry_derivative (hw : w ∈ (side P s).cap) :
    eLpNorm (ordinary (form P s b w) i j k) 2 volume ≤ ENNReal.ofReal (formCost C * ε) := by
  exact (eLpNorm_mono (fun x => PiLp.norm_apply_le
    (classicalGradient (coord (form P s b w) j k) x) i)).trans (uniform P s b j k hw).gradient

theorem covariant (hw : w ∈ (side P s).cap) :
    eLpNorm (cov P (form P s b w) i j k) 2 volume ≤ ENNReal.ofReal (highCost C * ε) := by
  have ht := RowRegular.form_spatial P s b w
  have hc := zero_le_one.trans P.C₁_ge
  have hf := formCost_nonneg hc
  have hh := correction_bound P ht (mul_nonneg fourCost_nonneg hf)
    (fun m n => entry_four P s b m n hw) i j k
  rw [connection_eq P ht]
  refine (eLpNorm_sub_le (ordinary_smooth ht i j k).continuous.aestronglyMeasurable
    (correction_continuous P ht i j k).aestronglyMeasurable (by norm_num)).trans
      ((add_le_add (entry_derivative P s b i j k hw) hh).trans_eq ?_)
  have he := P.ε_pos
  have h₄ := fourCost_nonneg
  rw [highCost,add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]

theorem high (hw : w ∈ (side P s).cap) :
    eLpNorm (RowFields.high P s (.form b i j k) w) 2 volume ≤ ENNReal.ofReal (K * ε) := by
  refine le_trans (le_of_eq ?_) ((covariant P s b i j k hw).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ P.ε_pos.le)))
  · exact eLpNorm_congr_norm_ae (.of_forall fun x => Complex.norm_real _)
  exact (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))

theorem increment (hw : w ∈ P.pair.left.cap) :
    P.G.traceSup w (RowFields.low P .left (.form b i j) w -
      RowFields.low P .left (.form b i j) ν) ≤
        ENNReal.ofReal (K * ε * (√h₀ + h₀ / d₀)) := by
  have he := (left_control P b i j hw).complex_trace P w
  have hfun : RowFields.low P .left (.form b i j) w - RowFields.low P .left (.form b i j) ν =
      (fun x => ((coord (form P .left b w) i j - coord (form P .left b ν) i j) x : ℂ)) := by
    funext x
    rw [Pi.sub_apply,Pi.sub_apply,Complex.ofReal_sub]
    rfl
  rw [hfun]
  refine he.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← mul_assoc,← mul_assoc]
  have hh := P.caps.scale_pos
  have hd := P.d_pos
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))) P.ε_pos.le)
      (by positivity)

end Curvature.Initial.RowForms
