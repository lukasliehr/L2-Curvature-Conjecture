import Curvature.Wave.GeometricSetting.Regularity

/-!
# Coercive extension of system coefficients

Lemma `st:wave:extension`. A function χ with values in `[0,1]` replaces the blocks by
`χA⁰ + (1-χ)I`, `χAʲ`, `χB`. The quadratic form of the first block is a convex combination of the
original one and the squared norm. The speed inequality is multiplied by χ and a nonnegative term
is added on the larger side.
-/

open Set
open scoped RealInnerProductSpace
noncomputable section

namespace Curvature.Wave

variable {d q : ℕ} {S : System d q} {χ : Point d → ℝ} {D : Set (Point d)} {lam Λ v : ℝ}
  {p : Point d}

/-- The blocks `χA⁰ + (1-χ)I`, `χAʲ` and `χB`. -/
def System.extend (S : System d q) (χ : Point d → ℝ) : System d q where
  A₀ p := χ p • S.A₀ p + (1 - χ p) • 1
  A j p := χ p • S.A j p
  B p := χ p • S.B p

namespace System

theorem extend_form (ξ : Eucl q) : ⟪ξ,(S.extend χ).A₀ p ξ⟫ =
    χ p * ⟪ξ,S.A₀ p ξ⟫ + (1 - χ p) * ‖ξ‖ ^ 2 := by
  change ⟪ξ,χ p • S.A₀ p ξ + (1 - χ p) • ξ⟫ = _
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]

theorem CoerciveAt.extend (hχ : χ p ∈ Icc (0:ℝ) 1) (h : S.CoerciveAt lam Λ p) :
    (S.extend χ).CoerciveAt (min lam 1) (max Λ 1) p := by
  intro ξ
  have hs := sq_nonneg ‖ξ‖
  have h₁ : 0 ≤ 1 - χ p := sub_nonneg.mpr hχ.2
  rw [extend_form]
  constructor
  · calc min lam 1 * ‖ξ‖ ^ 2 = χ p * (min lam 1 * ‖ξ‖ ^ 2) + (1 - χ p) * (min lam 1 * ‖ξ‖ ^ 2) := by
          ring
      _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_right (min_le_left _ _) hs).trans (h ξ).1) hχ.1)
          (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hs (min_le_right _ _)) h₁)
  · calc _ ≤ χ p * (max Λ 1 * ‖ξ‖ ^ 2) + (1 - χ p) * (max Λ 1 * ‖ξ‖ ^ 2) := add_le_add
          (mul_le_mul_of_nonneg_left
            ((h ξ).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)) hχ.1)
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hs (le_max_right _ _)) h₁)
      _ = _ := by ring

theorem SpeedAt.extend (hχ : χ p ∈ Icc (0:ℝ) 1) (h : S.SpeedAt v p) :
    (S.extend χ).SpeedAt v p := by
  refine ⟨h.1,fun ω hω ξ => ?_⟩
  have he : ∑ j, ω j * ⟪ξ,(S.extend χ).A j p ξ⟫ = χ p * ∑ j, ω j * ⟪ξ,S.A j p ξ⟫ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ω j * ⟪ξ,χ p • S.A j p ξ⟫ = _
    rw [real_inner_smul_right]
    ring
  rw [he,abs_mul,abs_of_nonneg hχ.1,extend_form]
  calc _ ≤ χ p * (v * ⟪ξ,S.A₀ p ξ⟫) := mul_le_mul_of_nonneg_left (h.2 ω hω ξ) hχ.1
    _ ≤ χ p * (v * ⟪ξ,S.A₀ p ξ⟫) + v * ((1 - χ p) * ‖ξ‖ ^ 2) :=
        le_add_of_nonneg_right (mul_nonneg h.1 (mul_nonneg (sub_nonneg.mpr hχ.2) (sq_nonneg _)))
    _ = _ := by ring

/-- The pointwise clauses of `st:wave:extension` on an arbitrary set. -/
theorem extension (hχ : ∀ p ∈ D, χ p ∈ Icc (0:ℝ) 1) (h₀ : ∀ p ∈ D, IsSelfAdjoint (S.A₀ p))
    (hA : ∀ j, ∀ p ∈ D, IsSelfAdjoint (S.A j p)) (hc : ∀ p ∈ D, S.CoerciveAt lam Λ p)
    (hv : ∀ p ∈ D, S.SpeedAt v p) :
    (∀ p ∈ D, IsSelfAdjoint ((S.extend χ).A₀ p) ∧ (∀ j, IsSelfAdjoint ((S.extend χ).A j p)) ∧
      (S.extend χ).CoerciveAt (min lam 1) (max Λ 1) p ∧ (S.extend χ).SpeedAt v p) ∧
    (∀ p, χ p = 1 → (S.extend χ).A₀ p = S.A₀ p ∧ (∀ j, (S.extend χ).A j p = S.A j p) ∧
      (S.extend χ).B p = S.B p) ∧
    ∀ p, χ p = 0 → (S.extend χ).A₀ p = 1 ∧ (∀ j, (S.extend χ).A j p = 0) ∧
      (S.extend χ).B p = 0 := by
  refine ⟨fun p hp => ⟨?_,fun j => (IsSelfAdjoint.all _).smul (hA j p hp),
    (hc p hp).extend (hχ p hp),(hv p hp).extend (hχ p hp)⟩,fun p hp => ?_,fun p hp => ?_⟩
  · have h₁ : IsSelfAdjoint (1 : Operator q) := .one _
    have h₂ : IsSelfAdjoint ((1 - χ p) • (1 : Operator q)) := (IsSelfAdjoint.all _).smul h₁
    have h₃ : IsSelfAdjoint (χ p • S.A₀ p) := (IsSelfAdjoint.all _).smul (h₀ p hp)
    exact IsSelfAdjoint.add (R := Operator q) h₃ h₂
  · refine ⟨?_,fun j => ?_,?_⟩
    · change χ p • S.A₀ p + (1 - χ p) • 1 = _
      rw [hp,one_smul,sub_self,zero_smul ℝ (1 : Operator q),add_zero]
    · exact (congrArg (· • S.A j p) hp).trans (one_smul _ _)
    · exact (congrArg (· • S.B p) hp).trans (one_smul _ _)
  · refine ⟨?_,fun j => ?_,?_⟩
    · change χ p • S.A₀ p + (1 - χ p) • 1 = _
      rw [hp,zero_smul ℝ (S.A₀ p),sub_zero,one_smul,zero_add]
    · exact (congrArg (· • S.A j p) hp).trans (zero_smul ℝ (S.A j p))
    · exact (congrArg (· • S.B p) hp).trans (zero_smul ℝ (S.B p))

/-- Smoothness of the extended blocks, on an open set or relatively open in a slab. -/
theorem extension_smooth (O : CoordinateDomain d) (hχ : O.Smooth χ) (h₀ : O.Smooth S.A₀)
    (hA : ∀ j, O.Smooth (S.A j)) (hB : O.Smooth S.B) :
    O.Smooth (S.extend χ).A₀ ∧ (∀ j, O.Smooth ((S.extend χ).A j)) ∧ O.Smooth (S.extend χ).B := by
  simp only [CoordinateDomain.smooth_iff_joint] at *
  exact ⟨(hχ.smul h₀).add ((contDiffOn_const.sub hχ).smul contDiffOn_const),
    fun j => hχ.smul (hA j),hχ.smul hB⟩

end System
end Curvature.Wave
