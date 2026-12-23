import Curvature.Optical.Massive.Slice.Transfer
import Curvature.Optical.MassiveShear.Endpoint.Average
import Curvature.Sharp.MixedL4.Reconstruction

/-!
# The shifted inverse on one frequency band

For `st:fd116-2:endpoint`. On an input at the frequency `λ` the shifted inverse is bounded in
`L⁴_y` by `λ^{-1/2}`, from the inverse at the input order `-1/2`, and its weak gradient by
`λ^{1/2}`, from the estimate at the input order `1/2`. The averaged Morrey estimate at the length
`λ⁻¹` gives a bound of the supremum which does not depend on `λ`. The bands sum in `L²`.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.MassiveShear.Endpoint

open Massive (Small Area)
open Massive.Graph (Models read graphCost graphCost_one)
open Massive.Slice (Transfer.Conclusion)
open Sharp (X hSize Cutoff Localized scale project)
open Sobolev (L2Class Hs Gradient HasWeakGradient)

attribute [local instance] InnerProductSpace.complexToReal

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [CompleteSpace W]
    {C₀ h η C B : ℝ} {D : Massive.Block W} {P : Small C₀ h η} (M : Models D P C)

/-- The shifted inverse maps `H^{-1/2}_y` into `L⁴_y`. -/
theorem inverse_four (z : Area P.toPlane W) :
    eLpNorm (read P (M.pivotInverse M.plus z)) 4 volume ≤
      ENNReal.ofReal (Sharp.PlaneSobolev.C (1/2) * 2) *
        hSize (-(1/2)) (𝓕 (read P z) : L2Class 2 W) := by
  have lo : (-(1/2) : ℝ) ≤ 0 := by norm_num
  have hi : (1/2 : ℝ) ≤ 1 := by norm_num
  have hc : 0 ≤ Sharp.PlaneSobolev.C (1/2) :=
    (Sharp.PlaneSobolev.C_pos Sharp.PlaneSobolev.half_range).le
  let f : Hs 0 2 W := (Hs.zeroEquiv 2 W).symm (read P z)
  have h₁ : Hs.physical zero_le_one (M.plus.e.symm f) = read P (M.pivotInverse M.plus z) :=
    Massive.Slice.Transfer.value_read M M.plus z
  have h₂ := Massive.Graph.Perturbation.four le_rfl (Hs.lower hi (M.plus.e.symm f))
  have h₃ : Hs.physical (Sharp.PlaneSobolev.half_range.1.le.trans le_rfl)
      (Hs.lower hi (M.plus.e.symm f)) = Hs.physical zero_le_one (M.plus.e.symm f) := by
    unfold Hs.physical
    simp only [ContinuousLinearMap.comp_apply,Hs.lower_trans]
  rw [h₃,h₁,← M.inverse_agreement] at h₂
  refine h₂.trans ?_
  rw [ENNReal.ofReal_mul hc,mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [← Massive.Graph.lower_size lo,← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal
    (M.halfPlus.e.symm.toContinuousLinearMap.le_of_opNorm_le M.halfPlus.inverse _)

variable {hd : D.Clifford} {M}

/-- The weak gradient of the shifted inverse is bounded from `H^{1/2}_y` into `L⁴_y`. -/
theorem inverse_gradient (hM : Transfer.Conclusion M hd B) (z : Area P.toPlane W)
    (hz : hSize (1/2) (𝓕 (read P z) : L2Class 2 W) < ⊤) :
    ∃ g : L2Class 2 (Gradient 2 W),
      HasWeakGradient ⊤ (read P (M.pivotInverse M.plus z)) g ∧
      MemLp (read P (M.pivotInverse M.plus z)) 4 volume ∧ MemLp g 4 volume ∧
      eLpNorm g 4 volume ≤ ENNReal.ofReal B * (ENNReal.ofReal (graphCost C) *
        hSize (1/2) (𝓕 (read P z) : L2Class 2 W)) := by
  have hf := (hM.graph.half z).1.mpr (Massive.Slice.Transfer.physical_mem _ hz)
  obtain ⟨g,hw,-,hu,hg,-,hb⟩ := hM.estimate M.plus (Or.inl rfl) z hf
  refine ⟨g,hw,hu,hg,?_⟩
  refine le_trans ?_ (hb.trans (mul_le_mul_right (hM.graph.half z).2.2 _))
  exact le_add_right (le_add_left le_rfl)

/-- The constant of the supremum on one band. -/
def bandCost (C B : ℝ) : ℝ :=
  averageCost * (Sharp.PlaneSobolev.C (1/2) * 2 * 2^(5/2 : ℝ) + |B| * graphCost C * 2^(5/2 : ℝ))

theorem bandCost_pos (C B : ℝ) : 0 < bandCost C B := by
  have h₁ := averageCost_pos
  have h₂ := Sharp.PlaneSobolev.C_pos Sharp.PlaneSobolev.half_range
  have h₃ : 0 ≤ graphCost C := zero_le_one.trans graphCost_one
  unfold bandCost
  positivity

/-- On one band the supremum of the shifted inverse is bounded by the `L²_y` norm of the input,
uniformly in the frequency. -/
theorem inverse_band (hM : Transfer.Conclusion M hd B) {j : ℕ} (z : Area P.toPlane W)
    (hz : Localized 1 j (read P z)) :
    eLpNorm (read P (M.pivotInverse M.plus z)) ⊤ volume ≤
      ENNReal.ofReal (bandCost C B) * ‖read P z‖ₑ := by
  have hl : 0 < scale j := pow_pos two_pos _
  have h₁ := Sharp.localized_estimate (-(1/2)) hz
  have h₂ := Sharp.localized_estimate (1/2) hz
  have he : (((1:ℕ):ℝ)+4) * |(1/2 : ℝ)| = 5/2 := by
    rw [abs_of_pos (by norm_num)]
    norm_num
  rw [abs_neg,he] at h₁
  rw [he] at h₂
  obtain ⟨g,hw,hu,hg,hb⟩ := inverse_gradient hM z (Sharp.localized_finite (1/2) hz)
  have hc : 0 ≤ Sharp.PlaneSobolev.C (1/2) :=
    (Sharp.PlaneSobolev.C_pos Sharp.PlaneSobolev.half_range).le
  have hG : 0 ≤ graphCost C := zero_le_one.trans graphCost_one
  have h₃ : ENNReal.ofReal (scale j ^ (1/2 : ℝ)) *
      eLpNorm (read P (M.pivotInverse M.plus z)) 4 volume ≤
      ENNReal.ofReal (Sharp.PlaneSobolev.C (1/2) * 2 * 2^(5/2 : ℝ)) * ‖read P z‖ₑ := by
    refine (mul_le_mul_right ((inverse_four M z).trans (mul_le_mul_right h₁ _)) _).trans_eq ?_
    rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    calc
      _ = Sharp.PlaneSobolev.C (1/2) * 2 * 2^(5/2 : ℝ) *
          (scale j ^ (1/2 : ℝ) * scale j ^ (-(1/2) : ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hl]
        norm_num
  have h₄ : ENNReal.ofReal (scale j ^ (-(1/2) : ℝ)) * eLpNorm g 4 volume ≤
      ENNReal.ofReal (|B| * graphCost C * 2^(5/2 : ℝ)) * ‖read P z‖ₑ := by
    refine (mul_le_mul_right (hb.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self B))
      (mul_le_mul_right h₂ _))) _).trans_eq ?_
    rw [← mul_assoc,← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 2
    calc
      _ = |B| * graphCost C * 2^(5/2 : ℝ) *
          (scale j ^ (-(1/2) : ℝ) * scale j ^ (1/2 : ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hl]
        norm_num
  refine (average hu hg hw hl).trans ?_
  rw [bandCost,ENNReal.ofReal_mul averageCost_pos.le,mul_assoc]
  refine mul_le_mul_right ((add_le_add h₃ h₄).trans_eq ?_) _
  rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- An input whose band norms are summable has a bounded shifted inverse. -/
theorem inverse_top (χ : Cutoff) (hM : Transfer.Conclusion M hd B) (z : Area P.toPlane W) :
    eLpNorm (M.pivotInverse M.plus z) ⊤ P.area ≤
      ENNReal.ofReal (bandCost C B) * ∑' j, ‖project χ j (read P z)‖ₑ := by
  have h₁ := Sharp.project_hasSum χ (read P z)
  let A : L2Class 2 W →L[ℂ] L2Class 2 W := (read P).toContinuousLinearMap.comp
    ((M.pivotInverse M.plus).comp (read P).symm.toContinuousLinearMap)
  have h₂ : HasSum (fun j => A (project χ j (read P z))) (A (read P z)) := h₁.mapL A
  have h₃ : A (read P z) = read P (M.pivotInverse M.plus z) := by
    simp only [A,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [h₃] at h₂
  have h₄ : eLpNorm (M.pivotInverse M.plus z) ⊤ P.area =
      eLpNorm (read P (M.pivotInverse M.plus z)) ⊤ volume :=
    (Sharp.Frame.leaf_top P.plane _).trans (eLpNorm_congr_ae (Massive.Graph.read_ae P _).symm)
  rw [h₄,← ENNReal.tsum_mul_left]
  refine (Sharp.MixedL4.sup_sum h₂).trans (ENNReal.tsum_le_tsum fun j => ?_)
  have h₅ : read P ((read P).symm (project χ j (read P z))) = project χ j (read P z) :=
    (read P).apply_symm_apply _
  have h₆ := inverse_band hM ((read P).symm (project χ j (read P z)))
    (h₅.symm ▸ Sharp.project_localized χ j (read P z))
  rwa [h₅] at h₆

end Curvature.Optical.MassiveShear.Endpoint
