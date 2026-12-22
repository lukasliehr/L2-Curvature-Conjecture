import Curvature.Optical.Bootstrap.WeakRay.Columns.Cap

/-!
# Energy and ray bounds for the coordinate test fields

In step 1 of `st:fd112-2:weak-ray` the extra covector slot is
the metric dual of a fixed coordinate vector. On each differentiated
term use either the ray norm of the field or the pointwise bound on
the column. The result holds for every finite tensor rank.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.WeakRay

open Sharp (X Cutoff slab Q)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy)
open Sobolev (Gradient)
open Heat (Profiles)
open Planar (strip)
open SectionCurl.Commutator (D D_smooth D_apply)
open Columns (width width_pos capCost capCost_pos coframe coframe_smooth)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {r : ℕ} {F : PlaneEvent → ListSpace r} (a : Fin 2)

local notation "J" => Time.Domain.closedInterval A.duration

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

namespace Columns

theorem pointwise (F : PlaneEvent → ListSpace r) {z : PlaneEvent} (hz : z ∈ strip s) :
    ‖columnField A F a z‖ ≤ width K₀ * ‖F z‖ := by
  rw [columnField,tensor_norm]
  exact mul_le_mul_of_nonneg_right (coframe_le A hz a) (norm_nonneg _)

theorem bulk (F : PlaneEvent → ListSpace r) :
    eLpNorm (columnField A F a) 2 (slab s) ≤ ENNReal.ofReal (width K₀) * eLpNorm F 2 (slab s) :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((RaySup.mem_strip s).mono fun _ hz => pointwise A a F hz) _

theorem ray (F : PlaneEvent → ListSpace r) :
    Q s (columnField A F a) ≤ ENNReal.ofReal (width K₀) * Q s F :=
  mixed_le ⊤ 2 (fun _ hz => pointwise A a F hz)

theorem derivative (hF : ContDiffOn ℝ ∞ F (strip s)) (v : PlaneEvent)
    {z : PlaneEvent} (hz : z ∈ strip s) :
    D J v (columnField A F a) z =
      tensor r (D J v (coframe A a) z) (F z) + columnField A (D J v F) a z := by
  have hm := coframe_smooth A a
  have hc := (tensor r).contDiff.comp_contDiffOn hm
  have hd : D J v (tensor r ∘ coframe A a) z = tensor r (D J v (coframe A a) z) :=
    DFunLike.congr_fun (((tensor r).hasFDerivAt.comp_hasFDerivWithinAt z
      (hm.differentiableOn (by simp) _ hz).hasFDerivWithinAt).fderivWithin
        (ClosedData.unique A.duration _ hz)) v
  have hh := D_apply («J» := J) v hz hc hF
  rw [hd] at hh
  exact hh

theorem derivative_bulk (hF : ContDiffOn ℝ ∞ F (strip s)) (he : energy s F < ⊤)
    (v : PlaneEvent) (hv : Direction v) :
    eLpNorm (D J v (columnField A F a)) 2 (slab s) ≤
      ENNReal.ofReal (width K₀) * (energy s F + Q s F) := by
  let m := D J v (coframe A a)
  let Y := fun z => tensor r (m z) (F z)
  have hm : ContDiffOn ℝ ∞ m (strip s) := D_smooth («J» := J) v (coframe_smooth A a)
  have hY : ContinuousOn Y (strip s) :=
    (((tensor r).contDiff.comp_contDiffOn hm).clm_apply hF).continuousOn
  have hZ := (columnField_smooth A (D_smooth («J» := J) v hF) a).continuousOn
  have hd : D J v (columnField A F a) =ᵐ[slab s] Y + columnField A (D J v F) a :=
    (RaySup.mem_strip s).mono fun _ hz => derivative A a hF v hz
  have h₁ : eLpNorm Y 2 (slab s) ≤ ENNReal.ofReal (width K₀) * Q s F :=
    (product A.duration hm.continuousOn hF.continuousOn hY
      (fun z _ => (tensor_norm r (m z) (F z)).le)).trans
      (mul_le_mul_left (derivative_mixed A a hv) _)
  have h₂ : eLpNorm (columnField A (D J v F) a) 2 (slab s) ≤
      ENNReal.ofReal (width K₀) * energy s F :=
    (bulk A a (D J v F)).trans (mul_le_mul_right (derivative_le A.duration hF he hv) _)
  rw [eLpNorm_congr_ae hd]
  refine (eLpNorm_add_le (measurable hY) (measurable hZ) (by norm_num)).trans
    ((add_le_add h₁ h₂).trans_eq ?_)
  rw [← mul_add,add_comm]

end Columns

def columnCost (K₀ : ℝ) (r : ℕ) := 5 * width K₀ + capCost K₀ r

theorem columnCost_pos (K₀ : ℝ) (r : ℕ) : 0 < columnCost K₀ r :=
  add_pos (mul_pos (by norm_num) (width_pos _)) (capCost_pos _ _)

theorem column_estimate (hF : ContDiffOn ℝ ∞ F (strip s)) (he : energy s F < ⊤)
    (hq : Q s F < ⊤) (a : Fin 2) :
    energy s (columnField A F a) + Q s (columnField A F a) ≤
      ENNReal.ofReal (columnCost K₀ r) * (energy s F + Q s F) := by
  let B := energy s F + Q s F
  have hb : ENNReal.ofReal (width K₀) * B < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨he,hq⟩)
  have hh := Columns.energy_le A.duration (columnField_smooth A hF a) hb
    ((Columns.bulk A a F).trans (mul_le_mul_right ((Columns.value_le he).trans le_self_add) _))
    (Columns.derivative_bulk A a hF he) (Columns.column_cap A a hF he)
  rw [ENNReal.ofReal_mul (capCost_pos _ _).le,ENNReal.ofReal_toReal he.ne] at hh
  have hc : ENNReal.ofReal (capCost K₀ r) * energy s F ≤
      ENNReal.ofReal (capCost K₀ r) * B := mul_le_mul_right le_self_add _
  have hr : Q s (columnField A F a) ≤ ENNReal.ofReal (width K₀) * B :=
    (Columns.ray A a F).trans (mul_le_mul_right le_add_self _)
  refine (add_le_add (hh.trans (add_le_add_right hc _)) hr).trans_eq ?_
  have hp := width_pos K₀
  rw [columnCost,ENNReal.ofReal_add (by positivity) (capCost_pos _ _).le,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5),ENNReal.ofReal_ofNat]
  unfold B
  ring

end Curvature.Optical.Bootstrap.WeakRay
