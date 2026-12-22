import Curvature.Initial.ForcedStrip.SecondNormal.Half.Inputs

/-!
# The scalar multiplier g(W,W)

For Lemma 49.26 (`st:initial-angular:Z-bounds`), differentiate the
metric square by compatibility with the same strip connection.
The derivative is bounded by the tangential derivative of W; no
normal derivative contributes to the coefficient norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal.Half

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (times length)
open VectorTrace (covTwo sharp regular_prod)
open Norms (magnitude stripLp leafLp mixedLp mixedH stripSup timeSup timeLp timeMeasure
  mixedComponents componentsH components leafH)
open Low (vectorSize)
open Phase (coordinate)
open LapseMultipliers (reciprocal coefficientField)
open FirstNormal.Half (sizeV multV regular_smul measurable_sizeV)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hε : ε ≤ First.threshold CL) (d : Direction w)
    {s : ℝ} {x : Ambient}

def squareW (F : Phase) (g : Field) (w : Sphere) (d : Direction w) (x : Ambient) :=
  form (g x) (F.W w g d x) (F.W w g d x)

local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "v₁" => F.v w g d
local notation "v₂" => F.secondLapse w g d
local notation "p" => F.dP g w (F.a g w)
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w
local notation "C" => ENNReal.ofReal CL
local notation "K" => ENNReal.ofReal (First.constant CL)
local notation "R" => ENNReal.ofReal (LapseMultipliers.constant CL)
local notation "δ" => ENNReal.ofReal ε
local notation "A" => F.A₂ w g d
local notation "L" => (1 + F.Z₂ w g d)
local notation "b" => (F.A₂ w g d + ENNReal.ofReal ε * (1 + F.Z₂ w g d))

include H

theorem regular_squareW : Regular (F.S w) (squareW F g w d) := by
  have hw := H.inverse.regular_W H.ambient d
  exact (((H.ambient.joint_form F).restrict w).apply hw).apply hw

theorem squareW_derivative (hx : x ∈ F.S w) (Y : Ambient) :
    fderivWithin ℝ (squareW F g w d) (F.S w) x Y =
      2 * form (g x) (W x) (F.vectorD g w W x Y) := by
  have hg := (contDiffOn_univ.mp (Local.of_radius H.ambient.data).patch.chart.smooth
    ).differentiable (by simp) x
  have hw := ((H.inverse.regular_W H.ambient d).smooth.differentiableOn
    (by simp) _ hx).hasFDerivWithinAt
  have he := DFunLike.congr_fun (((hg.hasFDerivAt.hasFDerivWithinAt.clm_apply hw).clm_apply hw
    ).fderivWithin (F.unique w x hx)) Y
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,add_apply] at he
  rw [(Local.of_radius H.ambient.data).patch.chart.compatible (mem_univ _)] at he
  change fderivWithin ℝ (fun z => field g z (W z) (W z)) (F.S w) x Y = _
  rw [he,Phase.vectorD,map_add]
  simp only [field,RicciCoordinates.form_symm (H.ambient.data.metric_symm x)
    _ (W x)]
  ring

theorem squareW_gradient (hx : x ∈ F.S w) :
    vectorSize g (F.dP g w (squareW F g w d)) x ≤
      2 * vectorSize g W x * F.vectorPLength g w W x := by
  have hp := H.ambient.data.positive x
  have hw : 0 ≤ vectorSize g W x := Real.sqrt_nonneg _
  have hn : 0 ≤ F.vectorPLength g w W x := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by norm_num) hw) hn)
  rw [vectorSize,← LapseMultipliers.tangential_sq H hx,mul_pow,Phase.vectorPLength,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [squareW_derivative H d hx,← sq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg _))
    ((mul_le_mul_of_nonneg_left (VectorTrace.Elliptic.form_le hp _ _)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_assoc _ _ _).symm) 2

include hε

theorem squareW_coeff (hs : s ∈ times 2) :
    Leaf.coefficient g F w s (coefficientField (squareW F g w d)) ≤ 5 * K^2 := by
  have hu := (First.estimate H hε d).normal
  have hm := (W_coeff H hε d).bound
  have hb (x) (hx : x ∈ F.S w) : ‖vectorSize g W x‖ₑ ≤ K :=
    (le_iSup₂_of_le x hx le_rfl).trans hu
  rw [LapseMultipliers.scalar_coefficient H w hs (regular_squareW H d)]
  have he : leafLp F g w s ⊤ (fun x => |squareW F g w d x|) ≤ K^2 := by
    refine (FirstNormal.Half.leaf_sup hs _).trans (iSup₂_le fun y hy => ?_)
    have hx : squareW F g w d y = vectorSize g W y ^ 2 :=
      (LapseMultipliers.length_sq (H.ambient.data.positive y) _).symm
    change ‖|squareW F g w d y|‖ₑ ≤ K^2
    rw [hx,← Real.norm_eq_abs,enorm_norm,enorm_pow]
    exact pow_le_pow_left₀ zero_le (hb y hy) _
  have hd : leafLp F g w s 2 (vectorSize g (F.dP g w (squareW F g w d))) ≤ (2*K)*(2*K) := by
    have hc := LapseMultipliers.tangent_continuous H (H.inverse.regular_W H.ambient d)
    have ht : leafLp F g w s 2 (F.vectorPLength g w W) ≤ 2*K :=
      (le_iSup₂_of_le s hs le_rfl).trans (le_add_self.trans hm)
    refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2
      (VectorTrace.Bulk.pull_measurable hc hs) ?_) (mul_le_mul_right ht _)
    refine .of_forall fun y => ?_
    have hxy := F.mem w (z := (s,y)) ⟨hs,trivial⟩
    rw [Phase.pullScalar,Phase.pullScalar]
    have hh := enorm_le_iff_norm_le.mpr (show
        ‖vectorSize g (F.dP g w (squareW F g w d)) (F.X w (s,y))‖ ≤
        ‖2 * vectorSize g W (F.X w (s,y)) * F.vectorPLength g w W (F.X w (s,y))‖ from by
      rw [Real.norm_of_nonneg (show 0 ≤ vectorSize g (F.dP g w (squareW F g w d)) _
        from Real.sqrt_nonneg _),Real.norm_eq_abs]
      exact (squareW_gradient H d hxy).trans (le_abs_self _))
    rw [enorm_mul,enorm_mul,show ‖(2:ℝ)‖ₑ = 2 by
      rw [← ofReal_norm,Real.norm_of_nonneg (by norm_num),ENNReal.ofReal_ofNat]] at hh
    exact hh.trans (mul_le_mul_left (mul_le_mul_right (hb _ hxy) _) _)
  exact (add_le_add he hd).trans_eq (by ring)

end Curvature.Initial.ForcedStrip.SecondNormal.Half
