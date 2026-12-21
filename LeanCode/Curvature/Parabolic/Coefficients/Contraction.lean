import Curvature.Parabolic.Coefficients.OnBall

/-!
# Sharp contraction estimates for the graph forcing

Proposition `sc:parabolic:geometric-reduction`. Apply the principal
estimate to the differentiated difference and the coefficient
difference separately. In both terms the lower order factor agrees
almost everywhere with the continuous path.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Parabolic.Coefficients
open Energy (μ Times Square realZero)
open Composition (X Z arrayConstant arrayConstant_one)
open Sobolev (Hs)
open Sobolev.Product (H4)
local notation "rep" => Hs.realRepresentative
attribute [local instance 2000] HeatInverse.normedZero
set_option synthInstance.maxSize 1536
set_option synthInstance.maxHeartbeats 40000
set_option maxHeartbeats 170000

variable {T : ℝ} {hT : 0 < T}

theorem principal_time (hT : 0 < T) (A : C(Times T,H4 Mat)) (f : Square T (H 6))
    {B L D : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hu : ∀ t x, ‖rep (A t) x‖ ≤ B) (ha : ∀ t, ‖A t‖ ≤ L)
    (hf : ∀ᵐ t ∂μ T, ‖trace5 (f t)‖ ≤ D) :
    ‖applyTime hT principal A f‖ ≤ CA * B * ‖f‖ + √T * (CA * L * D) := by
  refine square_affine_bound hT (mul_nonneg CA_pos.le hB)
    (mul_nonneg (mul_nonneg CA_pos.le hL) hD) ?_
  filter_upwards [ae_time T,applyTime_ae hT principal A f,hf] with t ht he hd
  rw [he ht]
  refine (principal_bound (hu ⟨t,ht⟩) (f t)).trans ?_
  rw [mul_assoc CA B,mul_assoc CA L,← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul (ha _) hd (norm_nonneg _) hL)) CA_pos.le

theorem principal_constant (A : H4 Mat) (v : H 6) :
    ‖principal A v‖ ≤ 2 * CP * ‖A‖ * ‖v‖ := by
  rw [principal_apply]
  refine (matrixDot_le _ _).trans (mul_le_mul ?_ (D2Of_bound _ _) (norm_nonneg _) ?_)
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left CP_pos.le (by norm_num)) (norm_nonneg _)
  · have := CP_pos
    positivity

private theorem bilinear_difference {E F G V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : E →L[ℝ] F →L[ℝ] G) (L : W →L[ℝ] F) (R : V →L[ℝ] G)
    (u : G) (v : F) (a a' : E) (b b' : V) (w w' : W) :
    (u + B a (v + L w) + R b) - (u + B a' (v + L w') + R b') =
      B a (L (w-w')) + B (a-a') (v + L w') + R (b-b') := by
  simp only [map_sub,sub_apply,map_add]
  abel

namespace Data
variable {a : Domain → Mat} {b : Domain → ℝ} {y₀ : X} {r : ℝ}

theorem forcing_sub (h : Data a b y₀ r) (v : H 6) (w w' : realZero hT 4 2) :
    h.forcing v w - h.forcing v w' =
      applyTime hT principal (h.aPath v w) (lift6 (hT := hT) (w-w')) +
      applyTime hT principal (h.aPath v w - h.aPath v w') (Lp.const 2 (μ T) v + lift6 (hT := hT) w') +
      embedTime hT (h.bPath v w - h.bPath v w') :=
  @bilinear_difference (C(Times T,H4 Mat)) (Square T (H 6)) (Square T (H 4))
    (C(Times T,H 4)) (realZero hT 4 2) _ _ _ _ _ _ _ _ _ (normedCorrection hT)
    (applyTime hT principal) (lift6 (hT := hT)) (embedTime hT)
    (Lp.const 2 (μ T) (lap v)) (Lp.const 2 (μ T) v) (h.aPath v w) (h.aPath v w')
    (h.bPath v w) (h.bPath v w') w w'

end Data

private theorem add_const_ae {E : Type*} [NormedAddCommGroup E]
    (v : E) (w : Square T E) : ∀ᵐ t ∂μ T, (Lp.const 2 (μ T) v + w) t = v + w t := by
  filter_upwards [Lp.coeFn_add (Lp.const 2 (μ T) v) w,Lp.coeFn_const 2 (μ T) v] with t ha hv
  rw [ha,Pi.add_apply,hv]
  rfl

private theorem energy_nonneg (w : realZero hT 4 2) : 0 ≤ ‖w‖ :=
  (norm_nonneg _).trans (lift6_bound w)

private theorem norm_zero_generic {E : Type*} [NormedAddCommGroup E] :
    ‖(0 : E)‖ = 0 := norm_zero

private theorem energy_zero (hT : 0 < T) : ‖(0 : realZero hT 4 2)‖ = 0 :=
  norm_zero_generic

private theorem lift_zero (hT : 0 < T) :
    ∀ᵐ t ∂μ T, lift6 (0 : realZero hT 4 2) t = 0 := by
  have he : lift6 (0 : realZero hT 4 2) = 0 :=
    norm_le_zero_iff.mp ((lift6_bound _).trans_eq (energy_zero hT))
  filter_upwards [Lp.coeFn_zero (H 6) 2 (μ T)] with t ht
  exact (congrArg (fun z : Square T (H 6) => z t) he).trans ht

private theorem image_bound {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) (w : E) (hw : ‖w‖ ≤ 1) (hz : CH * ‖f 0‖ ≤ 1/4)
    (hd : CH * ‖f w - f 0‖ ≤ ‖w-0‖ / 4) : CH * ‖f w‖ ≤ 1/2 := by
  rw [sub_zero] at hd
  have he := norm_add_le (f w - f 0) (f 0)
  rw [sub_add_cancel] at he
  have hnorm := mul_le_mul_of_nonneg_left he CH_pos.le
  rw [mul_add] at hnorm
  linarith only [hnorm,hd,hw,hz]

namespace Bounds

variable {a : Domain → Mat} {b : Domain → ℝ} {y₀ : X} {r K η G : ℝ}
    {v : H 6} {w w' : realZero hT 4 2} (h : Bounds a b y₀ r v K η G)
    (ht : T ≤ Tstar (arrayConstant Five) K r η G)

local notation "L" => Λ (arrayConstant Five) K r G

include h ht

theorem top_difference (hw : ‖w‖ ≤ 1) (w' : realZero hT 4 2) :
    ‖applyTime hT principal (h.toData.aPath v w) (lift6 (hT := hT) (w-w'))‖ ≤
      CA * (δ₀ + L * √T) * ‖w-w'‖ := by
  have hf : ∀ᵐ t ∂μ T, ‖trace5 (lift6 (hT := hT) (w-w') t)‖ ≤ ‖w-w'‖ := by
    filter_upwards [ae_time T,lift6_path5 (w-w')] with t ht' he
    exact (congrArg norm (he ht')).trans_le (path5_bound _ _)
  refine (principal_time hT _ _ δ₀_pos.le h.L_nonneg (energy_nonneg (w-w'))
    (h.matrix_sup ht hw) (h.matrix_bound ht hw) hf).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (lift6_bound _)
      (mul_nonneg CA_pos.le δ₀_pos.le)) le_rfl).trans_eq ?_)
  ring

theorem coefficient_difference (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) :
    ‖applyTime hT principal (h.toData.aPath v w - h.toData.aPath v w')
      (Lp.const 2 (μ T) v + lift6 (hT := hT) w')‖ ≤
      CA * R K * (CS * G + L) * √T * ‖w-w'‖ := by
  have hf : ∀ᵐ t ∂μ T, ‖trace5 ((Lp.const 2 (μ T) v + lift6 (hT := hT) w') t)‖ ≤ R K := by
    filter_upwards [ae_time T,lift6_path5 w',add_const_ae v (lift6 (hT := hT) w')] with t ht' he ha
    have hc := (congrArg trace5 ha).trans ((map_add trace5 _ _).trans
      (congrArg (trace5 v + ·) (he ht')))
    exact (congrArg norm hc).trans_le (h.path_bound hw' _)
  have hB := mul_nonneg h.hG (mul_nonneg (mul_nonneg CS_pos.le
    (Real.sqrt_nonneg T)) (energy_nonneg (w-w')))
  refine (principal_time hT _ _ hB (mul_nonneg h.L_nonneg (energy_nonneg (w-w'))) (R_pos h.K_nonneg).le
    (h.matrix_sup_difference ht hw hw') (h.matrix_difference ht hw hw') hf).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (h.lift_bound ht hw') (mul_nonneg CA_pos.le hB))
      le_rfl).trans_eq ?_)
  ring

theorem lower_difference (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) :
    ‖embedTime hT (h.toData.bPath v w - h.toData.bPath v w')‖ ≤ L * √T * ‖w-w'‖ := by
  have hh : ‖h.toData.bPath v w - h.toData.bPath v w'‖ ≤ L * ‖w-w'‖ :=
    (ContinuousMap.norm_le _ (mul_nonneg h.L_nonneg (energy_nonneg (w-w')))).mpr
      (h.scalar_difference ht hw hw')
  exact (embedTime_bound hT _).trans ((mul_le_mul_of_nonneg_left hh
    (Real.sqrt_nonneg _)).trans_eq (by ring))

theorem forcing_base (hT : 0 < T) :
    ‖h.toData.forcing v (0 : realZero hT 4 2)‖ ≤ √T * (K + 2 * CP * L * K + L) := by
  have hL := h.L_nonneg
  have hK := h.K_nonneg
  have hP := CP_pos
  refine square_bound hT (by positivity) ?_
  have hz : ‖(0 : realZero hT 4 2)‖ ≤ 1 := (energy_zero hT).trans_le zero_le_one
  filter_upwards [ae_time T,h.toData.forcing_ae_paths v (0 : realZero hT 4 2),
    lift_zero hT] with t ht' he h0
  let A := h.toData.aPath v (0 : realZero hT 4 2) ⟨t,ht'⟩
  let B := h.toData.bPath v (0 : realZero hT 4 2) ⟨t,ht'⟩
  have hc := (he ht').trans (congrArg (fun z => lap v + principal A z + B)
    ((congrArg (v + ·) h0).trans (add_zero _)))
  refine (congrArg norm hc).trans_le ?_
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((lap_bound _).trans h.hK) ?_)) (h.scalar_bound ht hz ⟨t,ht'⟩))
  exact (principal_constant _ _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (h.matrix_bound ht hz ⟨t,ht'⟩) (by positivity))
      h.hK (norm_nonneg _) (by positivity))

theorem forcing_zero (hT : 0 < T) :
    CH * ‖h.toData.forcing v (0 : realZero hT 4 2)‖ ≤ 1/4 := by
  refine (mul_le_mul_of_nonneg_left (h.forcing_base ht hT) CH_pos.le).trans ?_
  refine le_trans ?_ (zero_small (arrayConstant_one Five) h.pos h.hG hT.le ht)
  exact le_of_eq (by ring)

theorem forcing_difference (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) :
    CH * ‖h.toData.forcing v w - h.toData.forcing v w'‖ ≤ ‖w-w'‖ / 4 := by
  refine (congrArg (fun z => CH * ‖z‖) (h.toData.forcing_sub v w w')).trans_le ?_
  refine le_trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (h.top_difference ht hw w')
      (h.coefficient_difference ht hw hw'))) (h.lower_difference ht hw hw'))) CH_pos.le) ?_
  have h₂ := C₂_bound (arrayConstant_one Five) h.K_nonneg h.pos h.hG
  calc
    _ = CH * (CA * δ₀ + (CA * L + CA * R K * (CS * G + L) + L) * √T) * ‖w-w'‖ := by ring
    _ ≤ CH * (CA * δ₀ + C₂ (arrayConstant Five) K r G * √T) * ‖w-w'‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _))) CH_pos.le) (energy_nonneg (w-w'))
    _ ≤ 1/4 * ‖w-w'‖ := mul_le_mul_of_nonneg_right (contraction_small hT.le ht) (energy_nonneg (w-w'))
    _ = _ := by ring

theorem forcing_norm (hw : ‖w‖ ≤ 1) : CH * ‖h.toData.forcing v w‖ ≤ 1/2 := by
  have hz : ‖(0 : realZero hT 4 2)‖ ≤ 1 := (energy_zero hT).trans_le zero_le_one
  exact image_bound (h.toData.forcing v) w hw (h.forcing_zero ht hT)
    (h.forcing_difference ht hw hz)

end Bounds
end Curvature.Parabolic.Coefficients
