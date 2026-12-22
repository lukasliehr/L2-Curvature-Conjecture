import Curvature.Initial.RowProjection.Regular
import Curvature.Initial.RowForms.Bound
import Curvature.Initial.RowHolder

/-!
# Cartesian H¹ estimates for real projected components

The Hessian term uses only the tangent second argument. Every other
term is estimated by the product of two fourth norms. The final
constant uses the unit-size hypothesis on the geometric factor.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real ContDiff Topology Manifold Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowProjection
open Angular (Sphere Space planeAt)
open AngularChain (d)
open CapArea (frame)
open Sobolev (Gradient axis classicalGradient)
open StructuredSymbol (Pair)
open DiagonalCaps (Geometry H1real)
open RowFields (lower upper unit projection axis_le grad_pair)
open ForcedStrip.Low (symbolLength symbols)
open ForcedStrip.VectorTrace.Elliptic (form_le)
open SelectedCartesian (sum3 on_axes)
open Double (Metric Phase)
local notation "J" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open RowFields (Scalar)

def derivativeCost (C : ℝ) := 4 * (2*C) + (114 * (2*C)) * (2*C)
def spatialCost (C : ℝ) := 3 * derivativeCost C

theorem derivativeCost_nonneg {C : ℝ} (hc : 0 ≤ C) : 0 ≤ derivativeCost C := by
  unfold derivativeCost
  positivity

theorem spatialCost_nonneg {C : ℝ} (hc : 0 ≤ C) : 0 ≤ spatialCost C :=
  mul_nonneg (by norm_num) (derivativeCost_nonneg hc)

variable (P : Pair)
local notation "M" => P.G.metric
local notation "Γ" => symbolLength P.G.g
variable (q : Probe P) (w : Sphere) (f : Space → ℝ)
local notation "p" => P.G.phase w
local notation "N" => P.G.N w
local notation "T" => P.G.nablaNLength w
local notation "B" => P.G.gradLength f

def coefficient (x : Space) := 18 * Γ x + 96 * T x

theorem coefficient_continuous : Continuous (coefficient P w) :=
  (continuous_const.mul (connection_continuous P)).add
    (continuous_const.mul (normal_continuous P w))

theorem coefficient_four :
    eLpNorm (coefficient P w) 4 volume ≤ ENNReal.ofReal (114 * (2 * P.C₁)) := by
  have hh := eLpNorm_add_le (μ := volume)
    ((connection_continuous P).aestronglyMeasurable.const_smul (18:ℝ))
    ((normal_continuous P w).aestronglyMeasurable.const_smul (96:ℝ))
    (by norm_num : (1:ℝ≥0∞) ≤ 4)
  rw [eLpNorm_const_smul,eLpNorm_const_smul,Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 18),
    Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 96)] at hh
  have hp := zero_le_one.trans P.C₁_ge
  have hb : ENNReal.ofReal (2*P.C₁*P.ε) ≤ ENNReal.ofReal (2*P.C₁) :=
    ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) P.ε_le)
  refine hh.trans ((add_le_add (mul_le_mul_right ((RowFields.gamma P).trans hb) _)
    (mul_le_mul_right ((RowFields.nablaN P w).trans hb) _)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 18),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 96),← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

variable {W : ℝ} (hf : ContDiff ℝ (∞:ℕ∞ω) f) (hs : Scalar P w f W) (hw : 0 ≤ W)
include hf hs hw

theorem axis_two (i : Fin 3) :
    eLpNorm (fun x => classicalGradient (component P q w f) x i) 2 volume ≤
      ENNReal.ofReal (derivativeCost P.C₁ * W) := by
  have h₁ : eLpNorm (mixedEntry P q w f i) 2 volume ≤
      ENNReal.ofReal 4 * ENNReal.ofReal (2 * P.C₁ * W) :=
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall (mixed_entry_bound P q w f i)) 2).trans
      (mul_le_mul_right hs.mixed _)
  let A := fun x => ‖mixedEntry P q w f i x‖
  let D := fun x => coefficient P w x * B x
  have hc := coefficient_continuous P w
  have hd := grad_continuous P f hf
  have h₂ : eLpNorm D 2 volume ≤
      ENNReal.ofReal (114 * (2 * P.C₁)) * ENNReal.ofReal (2 * P.C₁ * W) :=
    (RowHolder.four hc.aestronglyMeasurable hd.aestronglyMeasurable
      (.of_forall fun x => (norm_mul _ _).le)).trans (mul_le_mul' (coefficient_four P w) hs.four)
  have h₃ := eLpNorm_add_le (μ := volume)
    (mixed_continuous P q w f hf i).norm.aestronglyMeasurable
    (hc.mul hd).aestronglyMeasurable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [eLpNorm_norm] at h₃
  have hp := zero_le_one.trans P.C₁_ge
  refine (eLpNorm_mono_real (g := A + D) (derivative_bound P q w f hf · i)).trans
    (h₃.trans ((add_le_add h₁ h₂).trans_eq ?_))
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 114 * (2 * P.C₁)),
    ← ENNReal.ofReal_add (by positivity) (by positivity),derivativeCost]
  congr 1
  ring

theorem partial_two :
    eLpNorm (classicalGradient (component P q w f)) 2 volume ≤
      ENNReal.ofReal (spatialCost P.C₁ * W) := by
  let G := classicalGradient (component P q w f)
  let a := fun i : Fin 3 => fun x => ‖G x i‖
  have hc : Continuous G :=
    Sobolev.classicalGradient_continuous ((component_smooth P q w f hf).of_le (by simp))
  have ha (i : Fin 3) : Continuous (a i) := ((PiLp.continuous_apply 2 _ i).comp hc).norm
  refine (eLpNorm_mono (g := ∑ i, a i) fun x => ?_).trans
    ((eLpNorm_sum_le (s := Finset.univ) (fun i _ => (ha i).aestronglyMeasurable)
      (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ((Finset.sum_le_sum
        (fun i _ => show eLpNorm (a i) 2 volume ≤ ENNReal.ofReal (derivativeCost P.C₁ * W) from ?_)).trans_eq ?_))
  · rw [Finset.sum_apply,Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [Sobolev.gradient_norm_sq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  · unfold a
    rw [eLpNorm_norm]
    exact axis_two P q w f hf hs hw i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    spatialCost,mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),ENNReal.ofReal_ofNat]

theorem spatial (hk : HasCompactSupport (component P q w f)) :
    RowForms.Bound (component P q w f) (spatialCost P.C₁ * W) := by
  have hp := zero_le_one.trans P.C₁_ge
  refine ⟨component_smooth P q w f hf,hk,mul_nonneg (spatialCost_nonneg hp) hw,?_,
    partial_two P q w f hf hs hw⟩
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := B) (.of_forall fun x =>
    (component_bound P q w f x).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))) 2).trans
    ((mul_le_mul_right hs.two _).trans ?_)
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),← mul_assoc]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hw)
  unfold spatialCost derivativeCost
  nlinarith only [hp,sq_nonneg P.C₁]

end Curvature.Initial.RowProjection
