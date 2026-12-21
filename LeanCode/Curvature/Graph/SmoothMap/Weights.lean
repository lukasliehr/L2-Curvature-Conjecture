import Curvature.Graph.SmoothMap.Domination

/-!
# Products in the mixed chart norm

Multiply a bounded leading coefficient by a Hessian, or a time
coefficient by a bounded direction. In the slope row, first use
Hölder with exponents six and three and then the uniform slope
bound in the fourth-power term.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap
open Spaces (Patch)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000

variable {P : Patch} {β C : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {V : Set Jet} {R : ℝ}

theorem scaled_size {f : X → G} {D : ℝ} (hf : P.Mem β 2 f) (hD : 0 ≤ D) :
    P.Mem β 2 (fun x => D * ‖f x‖) ∧
    P.size β 2 (fun x => D * ‖f x‖) ≤ ENNReal.ofReal D * P.size β 2 f := by
  refine dominated (hf.2.1.norm.const_smul D) hf (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg hD (norm_nonneg _))]

namespace Input
variable (j : Input P β E C) {M : ℝ} (hM : 0 ≤ M) (h : E)

theorem slope_bound (x : X) (hx : x ∈ P.D) : ‖j.slope.val h x‖ ≤ C * ‖h‖ :=
  (norm_snd_le _).trans (j.e_bound h _ hx)

theorem height_bound (x : X) (hx : x ∈ P.D) : ‖j.height.val h x‖ ≤ C * ‖h‖ :=
  (norm_fst_le _).trans (j.e_bound h _ hx)

include hM in
theorem hessian_majorant :
    ∃ m : X → ℝ, P.Mem β 2 m ∧
      P.size β 2 m ≤ ENNReal.ofReal (M * C) * ‖h‖ₑ ∧
      ∀ x ∈ P.D, M * ‖j.curvature.val h x‖ ≤ m x := by
  obtain ⟨hm,hb⟩ := scaled_size (j.Q_mem h) hM
  refine ⟨_,hm,hb.trans ?_,fun _ _ => le_rfl⟩
  rw [ENNReal.ofReal_mul hM,mul_assoc]
  exact mul_le_mul_right (j.Q_bound h) _

include hM in
theorem height_majorant {a : X → ℝ} (ha : P.Mem β 2 a)
    (hb : P.size β 2 a ≤ ENNReal.ofReal M) :
    ∃ m : X → ℝ, P.Mem β 2 m ∧
      P.size β 2 m ≤ ENNReal.ofReal (M * C) * ‖h‖ₑ ∧
      ∀ x ∈ P.D, a x * ‖j.height.val h x‖ ≤ m x := by
  obtain ⟨hm,hc⟩ := scaled_size ha (mul_nonneg j.nonneg (norm_nonneg h))
  refine ⟨_,hm,hc.trans ((mul_le_mul_right hb _).trans_eq ?_),fun x hx => ?_⟩
  · rw [ENNReal.ofReal_mul j.nonneg,ENNReal.ofReal_mul hM,ofReal_norm]
    ring
  · rw [mul_comm (C * ‖h‖)]
    exact mul_le_mul (le_abs_self _) (j.height_bound _ x hx) (norm_nonneg _) (norm_nonneg _)

include hM in
theorem slope_majorant {a : X → ℝ} (ha : P.Mem β 6 a)
    (hb : P.size β 6 a ≤ ENNReal.ofReal M) :
    ∃ m : X → ℝ, P.Mem β 2 m ∧
      P.size β 2 m ≤ ENNReal.ofReal (M * C) * ‖h‖ₑ ∧
      ∀ x ∈ P.D, a x * ‖j.slope.val h x‖ ≤ m x := by
  let v := j.slope.val h
  let m := fun x => a x * ‖v x‖
  have hv : AEStronglyMeasurable v P.μ := j.slope.measurable h
  have hm : AEStronglyMeasurable m P.μ := ha.2.1.mul hv.norm
  letI : ENNReal.HolderTriple 6 3 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have h₂ : eLpNorm (P.weighted β m) 2 P.μ ≤
      eLpNorm (P.weighted β a) 6 P.μ * (ENNReal.ofReal C * ‖h‖ₑ) := by
    have he : P.weighted β m = P.weighted β a • (fun x => ‖v x‖) := by
      funext x
      exact (mul_assoc (P.w x ^ β) (a x) ‖v x‖).symm
    rw [he]
    refine (eLpNorm_smul_le_mul_eLpNorm (q := 3) hv.norm ha.1.1).trans (mul_le_mul_right ?_ _)
    rw [eLpNorm_norm]
    exact j.slope_three h
  have h₄ : eLpNorm m 4 P.μ ≤ eLpNorm a 4 P.μ * (ENNReal.ofReal C * ‖h‖ₑ) := by
    rw [mul_comm (eLpNorm a _ _),← ofReal_norm,← ENNReal.ofReal_mul j.nonneg]
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 4
    filter_upwards [ae_restrict_mem P.D.isOpen.measurableSet] with x hx
    dsimp only [m]
    rw [norm_mul,norm_norm,mul_comm (‖a x‖)]
    exact mul_le_mul_of_nonneg_right (j.slope_bound _ x hx) (norm_nonneg _)
  have he : P.size β 2 m ≤ ENNReal.ofReal (M*C) * ‖h‖ₑ := by
    rw [ENNReal.ofReal_mul hM,mul_assoc]
    refine (add_le_add h₂ h₄).trans ?_
    rw [← add_mul]
    exact mul_le_mul_left hb _
  have ht := he.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top)
  exact ⟨m,⟨⟨(weight_measurable P β).smul hm,le_self_add.trans_lt ht⟩,
    ⟨hm,le_add_self.trans_lt ht⟩⟩,he,fun _ _ => le_rfl⟩

end Input
end Curvature.Graph.SmoothMap
