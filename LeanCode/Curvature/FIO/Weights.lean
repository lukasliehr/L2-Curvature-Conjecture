import Curvature.FIO.Weights.Transfer

/-!
# One comparison on the base space and the first-order domain

Lemma 26.6 (`fio:weights`). The first-order operator is a restriction
of the base operator, and the same is true of their inverses. The
radius estimate holds on the entire first-order domain. Both norm
comparisons retain the constants obtained by the triangle inequality.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology
noncomputable section

namespace Curvature.FIO.Weights.Extension

variable {J : H →L[ℂ] H} {S : Core →ₗ[ℂ] X₁} (e : Extension J S)

private theorem compare_norm (x y : H) (h : ‖y - J x‖ ≤ 1/4 * ‖x‖)
    (hl : ‖x‖ ≤ ‖J x‖) (hu : ‖J x‖ ≤ 2 * ‖x‖) :
    3/4 * ‖x‖ ≤ ‖y‖ ∧ ‖y‖ ≤ 9/4 * ‖x‖ := by
  have ha := norm_sub_norm_le (J x) y
  rw [norm_sub_rev] at ha
  have hb := norm_sub_norm_le y (J x)
  constructor <;> linarith

theorem base_bounds (x : H) :
    3/4 * ‖x‖ ≤ ‖e.baseEquiv x‖ ∧ ‖e.baseEquiv x‖ ≤ 9/4 * ‖x‖ :=
  compare_norm x _ (e.base_error x) (e.lower x) (e.upper x)

theorem radius_bounds (x : X₁) :
    3/4 * ‖radius x‖ ≤ ‖radius (e.firstEquiv x)‖ ∧
    ‖radius (e.firstEquiv x)‖ ≤ 9/4 * ‖radius x‖ :=
  compare_norm _ _ (e.radius_error x) (e.lower _) (e.upper _)

theorem inverse_bounds (y : X₁) :
    ‖e.baseEquiv.symm (value y)‖ ≤ 4/3 * ‖value y‖ ∧
    ‖radius (e.firstEquiv.symm y)‖ ≤ 4/3 * ‖radius y‖ := by
  have hb := (e.base_bounds (e.baseEquiv.symm (value y))).1
  have hr := (e.radius_bounds (e.firstEquiv.symm y)).1
  rw [e.baseEquiv.apply_symm_apply] at hb
  rw [e.firstEquiv.apply_symm_apply] at hr
  constructor <;> linarith

theorem weighted_inverse_le : ‖e.weightedEquiv.symm.toContinuousLinearMap‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
  let x := e.weightedEquiv.symm y
  have ha := norm_sub_norm_le (J x) (e.weightedEquiv x)
  rw [norm_sub_rev] at ha
  have h : ‖x‖ ≤ 2 * ‖e.weightedEquiv x‖ := by
    linarith only [ha,e.lower x,e.weighted_error x]
  change ‖x‖ ≤ _
  exact h.trans_eq (by rw [show e.weightedEquiv x = y from e.weightedEquiv.apply_symm_apply y])

theorem radius_full {h r : H} (hr : Radius h r) :
    ∃ k : H, Radius (e.baseEquiv h) k ∧ ‖k - J r‖ ≤ 1/4 * ‖r‖ := by
  let x : X₁ := ⟨WithLp.toLp 2 (h,r),hr⟩
  refine ⟨radius (e.firstEquiv x),?_,e.radius_error x⟩
  change Radius (e.baseEquiv (value x)) _
  rw [← e.carry]
  exact radius_ae _

theorem unique_bounded_extension (J : H →L[ℂ] H) (S : Core →ₗ[ℂ] X₁)
    (hJ : Function.Bijective J) (hl : ∀ h, ‖h‖ ≤ ‖J h‖) (hu : ∀ h, ‖J h‖ ≤ 2 * ‖h‖)
    (h₀ : ∀ h, ‖value (S h) - J (base h)‖ ≤ 1/4 * ‖base h‖)
    (h₁ : ∀ h, ‖radius (S h) - J (base (scale h))‖ ≤ 1/4 * ‖base (scale h)‖) :
    ∃! T : H →L[ℂ] H, (∀ h, T (base h) = value (S h)) ∧ Function.Bijective T ∧
      Set.BijOn T (Set.range value) (Set.range value) ∧
      (∀ h, ‖T h - J h‖ ≤ 1/4 * ‖h‖) ∧
      (∀ h r, Radius h r → ∃ k, Radius (T h) k ∧ ‖k - J r‖ ≤ 1/4 * ‖r‖) := by
  obtain ⟨e⟩ := transfer J S hJ hl hu h₀ h₁
  exact ⟨e.baseEquiv.toContinuousLinearMap,
    ⟨e.agree,e.baseEquiv.bijective,e.bijOn,e.base_error,fun _ _ h => e.radius_full h⟩,
    fun T h => e.base_unique T h.1⟩

end Curvature.FIO.Weights.Extension
