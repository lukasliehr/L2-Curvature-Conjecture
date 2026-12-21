import Curvature.Parabolic.Coefficients.Fields

/-!
# The two realizations used for graph substitution

For `sc:parabolic:geometric-reduction`, the continuous path supplies
the first jet. The square integrable lift supplies the two top spatial
derivatives. Their common order-five values agree almost everywhere.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Parabolic.Coefficients
open Energy (μ Times Square realZero path lift velocity)
open Composition (X Z)
open Sobolev (Hs)
open Sobolev.Product (H4)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 30000
set_option maxHeartbeats 120000

variable {T : ℝ} {hT : 0 < T}


local notation "I₄" => realLower (by norm_num : (4:ℝ) ≤ 4+1) 2 ℝ
local notation "I₅" => realLower (by norm_num : (4:ℝ)+1 ≤ 4+2) 2 ℝ
local notation "P₅" => realLower (by norm_num : (5:ℝ) ≤ 4+1) 2 ℝ
local notation "P₆" => realLower (by norm_num : (6:ℝ) ≤ 4+2) 2 ℝ

theorem path5_apply (w : realZero hT 4 2) (t : Times T) :
    path5 (hT := hT) w t = P₅ (path w.val t) :=
  pathMap_apply (L := P₅) (hT := hT) (i := I₄) (j := I₅) w t

theorem lift6_ae (w : realZero hT 4 2) :
    ∀ᵐ t ∂μ T, lift6 (hT := hT) w t = P₆ (lift w.val t) :=
  liftMap_ae (M := P₆) (hT := hT) (i := I₄) (j := I₅) w

private theorem comm (u : H (4+2)) : trace5 (P₆ u) = P₅ (I₅ u) := by
  rw [trace5,realLower_trans,realLower_trans]

theorem lift6_path5 (w : realZero hT 4 2) :
    ∀ᵐ t ∂μ T, ∀ ht : t ∈ Icc 0 T, trace5 (lift6 (hT := hT) w t) = path5 (hT := hT) w ⟨t,ht⟩ :=
  maps_compatible (hT := hT) (i := I₄) (j := I₅) (L := P₅) (M := P₆) (R := trace5) comm w

theorem path5_bound (w : realZero hT 4 2) (t : Times T) : ‖path5 (hT := hT) w t‖ ≤ ‖w‖ :=
  pathMap_bound (hT := hT) (i := I₄) (j := I₅) (L := P₅) (realLower_norm _) w t

theorem lift6_bound (w : realZero hT 4 2) : ‖lift6 (hT := hT) w‖ ≤ ‖w‖ :=
  liftMap_bound (hT := hT) (i := I₄) (j := I₅) (M := P₆) (realLower_norm _) w

theorem path5_small (w : realZero hT 4 2) (t : Times T) :
    ‖realLower (by norm_num : (4:ℝ) ≤ 5) 2 ℝ (path5 (hT := hT) w t)‖ ≤ √T * ‖w‖ :=
  pathMap_small (hT := hT) (i := I₄) (j := I₅) (L := P₅)
    (R := realLower (by norm_num : (4:ℝ) ≤ 5) 2 ℝ) (realLower_trans _ _) w t

theorem Q_bound_low (v : H 5) (x : X) :
    ‖rep (Q v) x‖ ≤ CS * ‖realLower (by norm_num : (4:ℝ) ≤ 5) 2 ℝ v‖ := by
  refine (jetOf_sup (by norm_num : (2:ℝ) ≤ 4) (by norm_num : (4:ℝ)+1 ≤ 5) v x).trans
    (mul_le_mul_of_nonneg_left ?_ CS_pos.le)
  have he := realLower_norm (by norm_num : (3:ℝ) ≤ 4)
    (realLower (by norm_num : (4:ℝ) ≤ 5) 2 ℝ v)
  rw [realLower_trans] at he
  exact he

theorem Q_small (w : realZero hT 4 2) (t : Times T) (x : X) :
    ‖rep (Q (path5 (hT := hT) w t)) x‖ ≤ CS * √T * ‖w‖ :=
  (Q_bound_low _ x).trans ((mul_le_mul_of_nonneg_left (path5_small w t) CS_pos.le).trans_eq
    (mul_assoc _ _ _).symm)

end Curvature.Parabolic.Coefficients
