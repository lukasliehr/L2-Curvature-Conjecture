import Curvature.Extension.Classical.Final.Source.Local

/-!
# Enhanced global source estimate

On the compact patch the source is the linear constraint of the
correction, so its ordered norm controls the required two integrals.
On the open complement the enhanced quadratic estimate applies. The
constant is chosen before the data and the source representative.
-/

open Filter MeasureTheory Metric Set
open Curvature.Hilbert.ImplicitBall (pair)
open scoped ENNReal Topology

noncomputable section

namespace Curvature.Extension.Classical.Final

open Weighted Residual

attribute [local instance] inputSpace correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

abbrev patch : Set X := closedBall 0 (5/4)

theorem patch_compl : patchᶜ = (exterior (5/4) : Set X) := by
  ext x
  change ¬x ∈ closedBall (0:X) (5/4) ↔ 5/4 < ‖x‖
  rw [mem_closedBall, dist_zero_right, not_le]

def boost (f : X → SourceValue) (x : X) := p x ^ (3/2:ℝ) • f x

variable {f g : X → SourceValue} {z : Correction} {u : Y} {c : Choices} {d : Data}

theorem measurable_boost (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (boost f) volume :=
  (p_continuous.rpow_const (p := 3/2) (fun x => Or.inl (p_pos x).ne')).aestronglyMeasurable.smul hf

private theorem split_norm (hf : AEStronglyMeasurable f volume) {q : ℝ≥0∞}
    (hq : 1 ≤ q) (he : f =ᵐ[vol (exterior (5/4))] g) :
    eLpNorm f q volume ≤ eLpNorm f q (volume.restrict patch) + eLpNorm g q volume := by
  have hm : MeasurableSet patch := measurableSet_closedBall
  have hs : f = patch.indicator f + patchᶜ.indicator f := by
    funext x
    by_cases hx : x ∈ patch <;> simp [hx]
  calc
    _ = eLpNorm (patch.indicator f + patchᶜ.indicator f) q volume := congrArg (eLpNorm · q volume) hs
    _ ≤ _ := by
      apply (eLpNorm_add_le (hf.indicator hm) (hf.indicator hm.compl) hq).trans
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hm, eLpNorm_indicator_eq_eLpNorm_restrict hm.compl,
        patch_compl, eLpNorm_congr_ae he]
      exact add_le_add le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self)

def patchConstant : ℝ := ((volume patch) ^ (1/2:ℝ)).toReal + (9/4:ℝ) ^ (3/2:ℝ)

theorem patchConstant_nonneg : 0 ≤ patchConstant := by unfold patchConstant; positivity

theorem patch_estimate (hr : RepresentsY u f) :
    eLpNorm f 1 (volume.restrict patch) + eLpNorm (boost f) 2 (volume.restrict patch) ≤
      ENNReal.ofReal (patchConstant * ‖u‖) := by
  have he := Interior.field_ae hr
  have hf := (Interior.field_measurable u).congr he
  have h₂ : eLpNorm f 2 (volume.restrict patch) ≤ ENNReal.ofReal ‖u‖ :=
    (eLpNorm_congr_ae (ae_restrict_of_ae he)).symm.trans_le (Interior.field_bound patch u)
  have hc : (volume patch) ^ (1/2:ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (isCompact_closedBall _ _).measure_lt_top.ne
  have h₁ := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    (by norm_num) (hf.restrict (s := patch))
  rw [Measure.restrict_apply_univ, show 1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal =
    1 / 2 by norm_num] at h₁
  rw [ENNReal.ofReal_mul patchConstant_nonneg, patchConstant, ENNReal.ofReal_add
    ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hc, add_mul]
  apply add_le_add
  · exact h₁.trans ((mul_le_mul_left h₂ _).trans_eq (mul_comm _ _))
  · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ _).trans (mul_le_mul_right h₂ _)
    filter_upwards [ae_restrict_mem (show MeasurableSet patch from measurableSet_closedBall)] with x hx
    rw [boost, norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos (p_pos x) _).le]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.rpow_le_rpow (p_pos _).le _ (by norm_num)
    unfold p
    linarith [mem_closedBall_zero_iff.mp hx]

theorem patch_bound (hr : RepresentsY u f) (he : f =ᵐ[vol (exterior (5/4))] g) :
    zPlusNorm f ≤ ENNReal.ofReal (patchConstant * ‖u‖) + zPlusNorm g := by
  have hf := (Interior.field_measurable u).congr (Interior.field_ae hr)
  have he' : boost f =ᵐ[vol (exterior (5/4))] boost g :=
    he.mono fun _ h => congrArg (_ • ·) h
  have h := add_le_add (split_norm hf le_rfl he) (split_norm (measurable_boost hf)
    (by norm_num : (1:ℝ≥0∞) ≤ 2) he')
  rw [add_add_add_comm] at h
  exact h.trans (add_le_add (patch_estimate hr) le_rfl)

private theorem operator_size {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖L x‖ ≤ C * ‖x‖ := L.bound

theorem source_enhanced (C : ℝ) (hC : 0 ≤ C) :
    ∃ Bstar : ℝ, 0 ≤ Bstar ∧ ∀ {d : Data} {c : Choices} {z : Correction} {f : X → SourceValue},
      d.δ.toReal ≤ 1 → ‖z‖ ≤ C * d.δ.toReal →
      pair z (d.seedClass c) ∈ ball (0 : Input) τ → Phi (pair z (d.seedClass c)) = 0 →
      RepresentsY (F (pair z (d.seedClass c))) f →
      AEStronglyMeasurable f volume ∧ zPlusNorm f ≤ ENNReal.ofReal (Bstar * d.δ.toReal) := by
  obtain ⟨A, hA, ha⟩ := @operator_size Correction Y _ correctionReal _ sourceReal L0
  obtain ⟨D, hD, hb⟩ := N_quadratic
  have hP := patchConstant_nonneg
  refine ⟨patchConstant * A * C + D * C ^ 2, by positivity, fun {d c z f} hd hz hy he hr => ?_⟩
  have hr' : RepresentsY (L0 z) f := by
    change RepresentsY (L0 z - Phi (pair z (d.seedClass c))) f at hr
    rwa [he, sub_zero] at hr
  refine ⟨(Interior.field_measurable _).congr (Interior.field_ae hr'), ?_⟩
  apply (patch_bound hr' (source_exterior hy hr)).trans
  apply (add_le_add le_rfl (hb z (correction_small hy)).2).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h₁ := (ha z).trans (mul_le_mul_of_nonneg_left hz hA.le)
  have h₂ : ‖z‖ ^ 2 ≤ C ^ 2 * d.δ.toReal := by
    rw [← mul_one (C ^ 2)]
    apply (pow_le_pow_left₀ (norm_nonneg z) hz 2).trans
    rw [mul_pow, mul_one]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one ENNReal.toReal_nonneg hd (by decide)) (sq_nonneg _)
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ hP)
    (mul_le_mul_of_nonneg_left h₂ hD)).trans_eq (by ring)

end Curvature.Extension.Classical.Final
