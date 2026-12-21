import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.Outer
import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.Metric

/-!
# Covariant derivative of the angular endomorphism

Lemma 49.22 (`st:initial-angular:W-bounds`). Differentiate on fixed
Cartesian test vectors. Metric compatibility cancels the connection
on the input slot. Differentiating aα = -p avoids the derivative of
the reciprocal lapse.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat form_symm)
open Continuity (length frame)
open Sobolev (sum_coord_axis axis)
open VectorTrace VectorTrace.Elliptic
open Norms (magnitude)
open Low (vectorSize kArray)
open LapseMultipliers (length_sq)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "W" => F.W w g d
local notation "v₁" => F.v w g d
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w
local notation "α" => F.alpha g w
local notation "p" => F.dP g w (F.a g w)
local notation "L" => F.leafFrame g w
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


theorem endo_injective : Function.Injective endo := by
  intro R S h
  apply PiLp.ext
  rintro ⟨i,j⟩
  have he (f : Fin 1 → Fin 3) : f = ![f 0] := funext fun l => by fin_cases l; rfl
  rw [he i,he j,← endo_axis,h,endo_axis]

include H

theorem alpha_product (hx : x ∈ F.S w) (Y : Ambient) :
    a x • F.vectorD g w α x Y =
      -F.vectorD g w p x Y - fderivWithin ℝ a (F.S w) x Y • α x := by
  have h : EqOn (fun z => a z • α z) (-p) (F.S w) := by
    intro z hz
    change a z • α z = (-p) z
    rw [H.alpha_eq hz,smul_smul,mul_neg,
      mul_inv_cancel₀ (H.inverse.a_pos H.ambient.data.positive w hz).ne',
      neg_smul,one_smul,Pi.neg_apply]
  have ha := ((H.inverse.joint_a H.ambient).restrict w).smooth.differentiableOn (by simp) _ hx
  have hα := ((H.inverse.joint_alpha H.ambient).restrict w).smooth.differentiableOn (by simp) _ hx
  have hu := F.unique w x hx
  have hd := DFunLike.congr_fun (fderivWithin_congr (𝕜 := ℝ) h (h hx)) Y
  rw [fderivWithin_fun_smul hu ha hα,fderivWithin_neg hu,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,neg_apply] at hd
  have he := congrArg (Chart.christoffel (field g) x Y) (h hx)
  rw [map_smul,Pi.neg_apply,map_neg] at he
  rw [Phase.vectorD,Phase.vectorD,smul_add,he]
  rw [eq_sub_of_add_eq hd]
  abel

theorem vectorD_alpha_le (hx : x ∈ F.S w) (ha : 1/2 ≤ a x) (i : Fin 2) :
    length (g x) (F.vectorD g w α x (L x i)) ≤
      2 * F.vectorDLength g w p x + 4 * vectorSize g p x ^ 2 := by
  have hp := H.ambient.data.positive x
  have ht := F.frame_du w g H.inverse hx i
  have hs := scalar_tangent_le H hx _ ht a
  rw [leaf_length H hx,mul_one] at hs
  have he := congrArg (length (g x)) (alpha_product H hx (L x i))
  rw [LapseMultipliers.length_smul hp,abs_of_pos (H.inverse.a_pos H.ambient.data.positive w hx)] at he
  have h₀ := (mul_le_mul_of_nonneg_right ha (show 0 ≤
    length (g x) (F.vectorD g w α x (L x i)) from Real.sqrt_nonneg _)).trans
      (he.trans_le (length_sub hp ..))
  rw [length_neg hp,LapseMultipliers.length_smul hp] at h₀
  have h₁ := h₀.trans (add_le_add (vector_leaf_le H hx p i)
    (mul_le_mul hs (alpha_le H hx ha) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  linarith only [h₁]

theorem pairing_derivative (hx : x ∈ F.S w) (Y Z : Ambient) :
    fderivWithin ℝ (fun z => form (g z) (W z) Z) (F.S w) x Y =
      form (g x) (F.vectorD g w W x Y) Z +
        form (g x) (W x) (Chart.christoffel (field g) x Y Z) := by
  have hg := (contDiffOn_univ.mp (Local.of_radius H.ambient.data).patch.chart.smooth
    ).differentiable (by simp) x
  have hw := (H.inverse.regular_W H.ambient d).smooth.differentiableOn (by simp) _ hx
  have h := (hg.hasFDerivAt.hasFDerivWithinAt.clm_apply hw.hasFDerivWithinAt)
  have he := DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ Z).hasFDerivAt.comp_hasFDerivWithinAt
    x h).fderivWithin (F.unique w x hx)) Y
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.apply_apply,add_apply] at he
  rw [(Local.of_radius H.ambient.data).patch.chart.compatible (mem_univ _)] at he
  change fderivWithin ℝ (fun z => field g z (W z) Z) (F.S w) x Y = _
  rw [Phase.vectorD,map_add,add_apply,add_assoc]
  exact he

theorem B_derivative_apply (hx : x ∈ F.S w) (Y Z : Ambient) :
    endo (F.tensorD g w (B F g w d) x Y) Z =
      form (g x) (F.vectorD g w W x Y) Z • α x +
      form (g x) (W x) Z • F.vectorD g w α x Y := by
  let eval := (ContinuousLinearMap.apply ℝ Ambient Z).comp endoL
  let C := B F g w d
  let b := fun z => form (g z) (W z) Z
  have hc := (regular_B H d).smooth.differentiableOn (by simp) _ hx
  have he := (eval.hasFDerivAt.comp_hasFDerivWithinAt x hc.hasFDerivWithinAt).fderivWithin
    (F.unique w x hx)
  have ht : eval ∘ C = fun z => b z • α z := funext fun z => B_apply F g w d z Z
  have hw := H.inverse.regular_W H.ambient d
  have hb : Regular (F.S w) b := (((H.ambient.joint_form F).restrict w).apply hw).apply
    ((JointRegular.constant (F := F) Z).restrict w)
  have hα := ((H.inverse.joint_alpha H.ambient).restrict w).smooth.differentiableOn (by simp) _ hx
  change fderivWithin ℝ (eval ∘ C) (F.S w) x = _ at he
  rw [ht,fderivWithin_fun_smul (F.unique w x hx)
    (hb.smooth.differentiableOn (by simp) _ hx) hα] at he
  have hd := DFunLike.congr_fun he.symm Y
  rw [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply] at hd
  change endo (fderivWithin ℝ (B F g w d) (F.S w) x Y) Z = _ at hd
  unfold b at hd
  rw [pairing_derivative H d hx] at hd
  have heq : F.vectorD g w α x Y = fderivWithin ℝ α (F.S w) x Y +
      Chart.christoffel (field g) x Y (α x) := rfl
  rw [endo_tensorD,B_apply,B_apply,hd,heq,map_smul,smul_add,add_smul]
  abel

theorem B_derivative (hx : x ∈ F.S w) (Y : Ambient) :
    F.tensorD g w (B F g w d) x Y =
      outer (g x) (F.vectorD g w W x Y) (α x) +
        outer (g x) (W x) (F.vectorD g w α x Y) := by
  apply endo_injective
  ext1 Z
  rw [B_derivative_apply H d hx,← endoL_apply,map_add,add_apply,endoL_apply,endoL_apply,
    outer_apply,outer_apply]

end Curvature.Initial.ForcedStrip.FirstNormal
