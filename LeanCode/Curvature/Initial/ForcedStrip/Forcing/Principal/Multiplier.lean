import Curvature.Initial.ForcedStrip.Forcing.Principal.Basic

/-!
# Multiplying two scalar coefficients

In `st:initial-angular:r-forcing`, the weighted divergences use
reciprocal powers alone and multiplied by v. Estimate their projected
gradients on every level, including both caps.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (times length)
open Norms (timeSup leafH leafLp stripSup stripLp mixedH mixedLp magnitude multiplier)
open Low (vectorSize)
open LapseMultipliers (reciprocal)
open FirstNormal.Bulk (Estimate)
open VectorTrace.Elliptic (form_le)
open VectorTrace (regular_dP regular_prod)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
  {x : Ambient} {f : Ambient → ℝ} {V : Ambient → Ambient}
  (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)

variable {b : Ambient → ℝ} {s : ℝ}

def scalarSize (F : Phase) (g : Field) (w : Sphere) (f : Ambient → ℝ) :=
  multiplier F g w f (vectorSize g (F.dP g w f))

theorem sup_mul (F : Phase) (w : Sphere) (f b : Ambient → ℝ) :
    stripSup F w (f*b) ≤ stripSup F w f * stripSup F w b := by
  refine iSup₂_le fun y hy => ?_
  rw [Pi.mul_apply,enorm_mul]
  exact mul_le_mul' (le_iSup₂_of_le y hy le_rfl) (le_iSup₂_of_le y hy le_rfl)

private theorem time_leaf_mul (g : Field) (f : Ambient → ℝ)
    (hb : ContinuousOn b (F.S w)) (hs : s ∈ times 2) :
    leafLp F g w s 2 (fun x => |f x| * b x) ≤ stripSup F w f *
      timeSup (fun t => leafLp F g w t 2 b) := by
  have hh : leafLp F g w s 2 b ≤ timeSup (fun t => leafLp F g w t 2 b) :=
    le_iSup₂_of_le s hs le_rfl
  refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2
    (VectorTrace.Bulk.pull_measurable (g := g) hb hs) ?_)
    (mul_le_mul_right hh (stripSup F w f))
  filter_upwards with y
  have hx : F.X w (s,y) ∈ F.S w := F.mem w ⟨hs,trivial⟩
  simp only [Phase.pullScalar,enorm_mul,show ∀ z : ℝ, ‖|z|‖ₑ = ‖z‖ₑ from
    fun _ => by simp [← ofReal_norm]]
  have hy : ‖f (F.X w (s,y))‖ₑ ≤ stripSup F w f := le_iSup₂_of_le _ hx le_rfl
  exact mul_le_mul_left hy _

include H

omit H in
theorem gradient_product (hf : Regular (F.S w) f) (hb : Regular (F.S w) b)
    (hx : x ∈ F.S w) :
    F.dP g w (f*b) x = f x • F.dP g w b x + b x • F.dP g w f x := by
  let L := (F.projectionCLM g w x).comp (form (g x)).inverse
  change L (fderivWithin ℝ (f*b) (F.S w) x) =
    f x • L (fderivWithin ℝ b (F.S w) x) + b x • L (fderivWithin ℝ f (F.S w) x)
  rw [fderivWithin_mul (F.unique w x hx) (hf.smooth.differentiableOn (by simp) _ hx)
    (hb.smooth.differentiableOn (by simp) _ hx),map_add,map_smul,map_smul]

theorem multiplier_mul (hf : Regular (F.S w) f) (hb : Regular (F.S w) b) :
    scalarSize F g w (f*b) ≤ scalarSize F g w f * scalarSize F g w b := by
  let df := vectorSize g (F.dP g w f)
  let db := vectorSize g (F.dP g w b)
  let D := fun u => timeSup (fun t => leafLp F g w t 2 u)
  have hc : ContinuousOn df (F.S w) := FirstNormal.gradient_continuous H hf
  have hd : ContinuousOn db (F.S w) := FirstNormal.gradient_continuous H hb
  have he : D (vectorSize g (F.dP g w (f*b))) ≤ stripSup F w f * D db + stripSup F w b * D df := by
    refine iSup₂_le fun s hs => ?_
    have ht := (eLpNorm_add_le (VectorTrace.Bulk.pull_measurable (g := g)
      (hf.smooth.continuousOn.abs.mul hd) hs) (VectorTrace.Bulk.pull_measurable
      (hb.smooth.continuousOn.abs.mul hc) hs) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
        (add_le_add (time_leaf_mul g f hd hs) (time_leaf_mul g b hc hs))
    refine le_trans (eLpNorm_mono fun y => ?_) ht
    let z := F.X w (s,y)
    have hz : z ∈ F.S w := F.mem w ⟨hs,trivial⟩
    have hp := H.ambient.data.positive z
    change ‖length (g z) (F.dP g w (f*b) z)‖ ≤ ‖|f z| * db z + |b z| * df z‖
    rw [Real.norm_of_nonneg (show 0 ≤ length _ _ from Real.sqrt_nonneg _),Real.norm_eq_abs,
      gradient_product hf hb hz]
    refine (FirstNormal.length_add hp _ _).trans ?_
    rw [LapseMultipliers.length_smul hp,LapseMultipliers.length_smul hp]
    exact le_abs_self _
  refine (add_le_add (sup_mul F w f b) he).trans ?_
  change _ ≤ (stripSup F w f + D df) * (stripSup F w b + D db)
  exact (le_self_add (a := _) (b := D df * D db)).trans_eq (by ring)

local notation "a" => F.a g w
local notation "p" => F.dP g w (F.a g w)
local notation "v" => F.v w g d
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "E" => F.laplaceP g w (F.a g w)
local notation "θ" => F.thetaArray g w
local notation "L₂" => reciprocal F g w 2
local notation "L₃" => reciprocal F g w 3
local notation "X" => (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)
local notation "δ" => ENNReal.ofReal ε
local notation "C" => ENNReal.ofReal CL
local notation "A₀" => ENNReal.ofReal (CL*ε)
local notation "S" => F.S w

include hsmall in
theorem v_cost : scalarSize F g w v ≤ (1 + 12*C) * X := by
  have hu : stripSup F w v ≤ F.A₁ w g d :=
    le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have hz : F.A₁ w g d ≤ X := le_add_self.trans le_self_add
  rw [add_mul,one_mul]
  exact add_le_add (hu.trans hz)
    ((FirstNormal.gradient_sup_aux H hsmall d).trans (mul_le_mul_right hz _))

include hsmall

theorem lapse_cost (w : Sphere) {j : ℕ} (hj : j ∈ Icc 1 3) :
    scalarSize F g w (reciprocal F g w j) ≤ 56 := by
  have he {y} (hy : y ∈ F.S w) := LapseMultipliers.reciprocal_bound H w hsmall hj hy
  have hu : stripSup F w (reciprocal F g w j) ≤ 8 := by
    refine iSup₂_le fun y hy => ?_
    rw [← ofReal_norm,Real.norm_eq_abs]
    exact (ENNReal.ofReal_le_ofReal (he hy).1).trans_eq (by norm_num)
  have hv : timeSup (fun s => leafLp F g w s 2
      (vectorSize g (F.dP g w (reciprocal F g w j)))) ≤ 48 := by
    refine iSup₂_le fun s hs => ?_
    have hh := (FirstNormal.p_leaf_two H w hs).trans
      (ENNReal.ofReal_le_one.mpr (by linarith : CL*ε ≤ 1))
    refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 48) (.of_forall fun y => ?_) 2)
      ((mul_le_mul_right hh _).trans_eq (by norm_num))
    simp only [Phase.pullScalar,vectorSize,Real.norm_of_nonneg
      (show 0 ≤ length _ _ from Real.sqrt_nonneg _)]
    exact (he (F.mem w ⟨hs,trivial⟩)).2
  exact (add_le_add hu hv).trans_eq (by norm_num)

theorem power_v_cost {j : ℕ} (hj : j ∈ Icc 1 3) :
    scalarSize F g w (reciprocal F g w j * v) ≤ 56 * (1+12*C) * X := by
  rw [mul_assoc]
  exact (multiplier_mul H (LapseMultipliers.regular H w j) (H.inverse.regular_v H.ambient d)).trans
    (mul_le_mul' (lapse_cost H hsmall w hj) (v_cost H hsmall d))

end Curvature.Initial.ForcedStrip.Forcing
