import Curvature.AngularCutoff.RadialProfile
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Fixed smooth radial profiles

Lemma `st:fd109-6:profiles`. With `Ψ(a) = smoothTransition(1-a)` the profiles
`χ₀(x) = Ψ(|x|/R-1)` and `ϑ(x) = Ψ(|x|/R-3)` are the radial profiles `ψ_{R,2R}` and `ψ_{3R,4R}`.
Hence smoothness, plateaux, the supports of all derivatives and the bounds for the first two
derivatives follow from the radial lemma.
-/

open Set
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.AngularCutoff.RadialProfile

/-- The transition `Ψ(a) = smoothTransition(1-a)`. -/
def transition (a : ℝ) : ℝ := Real.smoothTransition (1 - a)

variable {V : Type*} [NormedAddCommGroup V] {R : ℝ}

/-- The profile `χ₀(x) = Ψ(|x|/R-1)`. -/
def fixedInner (R : ℝ) (x : V) : ℝ := transition (‖x‖ / R - 1)

/-- The profile `ϑ(x) = Ψ(|x|/R-3)`. -/
def fixedOuter (R : ℝ) (x : V) : ℝ := transition (‖x‖ / R - 3)

theorem fixedInner_eq (hR : 0 < R) : (fixedInner R : V → ℝ) = profile R (2 * R) := by
  funext x
  rw [fixedInner,transition,profile]
  congr 1
  field_simp
  ring

theorem fixedOuter_eq (hR : 0 < R) : (fixedOuter R : V → ℝ) = profile (3 * R) (4 * R) := by
  funext x
  rw [fixedOuter,transition,profile]
  congr 1
  field_simp
  ring

theorem derivative_tsupport [InnerProductSpace ℝ V] {a c : ℝ} (hac : a < c) {n : ℕ} (hn : n ≠ 0) :
    tsupport (iteratedFDeriv ℝ n (profile a c : V → ℝ)) ⊆ {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ c} :=
  closure_minimal (derivative_support hac hn)
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))

/-- The sum of the suprema of all first and second Cartesian derivatives. -/
def cartesianSum (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ≥0∞ :=
  (∑ i, ⨆ x, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ₑ) +
    ∑ i, ∑ j, ⨆ x, ‖fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1)‖ₑ

theorem cartesianSum_lt {a c : ℝ} (ha : 0 < a) (hac : a < c) : cartesianSum (profile a c) < ⊤ := by
  obtain ⟨C,hC,hb⟩ := derivative_bounds (V := EuclideanSpace ℝ (Fin 3)) ha hac
  have hd : ContDiff ℝ ∞ (fderiv ℝ (profile a c : EuclideanSpace ℝ (Fin 3) → ℝ)) :=
    (profile_smooth ha hac).fderiv_right (by simp)
  have he (i : Fin 3) : ‖EuclideanSpace.single i (1:ℝ)‖ = 1 := by simp
  have hs {f : EuclideanSpace ℝ (Fin 3) → ℝ} (h : ∀ x, ‖f x‖ ≤ C) : ⨆ x, ‖f x‖ₑ < ⊤ :=
    (iSup_le fun x => enorm_le_iff_norm_le.mpr ((h x).trans (Real.le_norm_self C))).trans_lt
      (enorm_lt_top (x := C))
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun i _ => hs fun x => ?_,
    ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun j _ => hs fun x => ?_⟩
  · simpa only [he,mul_one] using (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hb x).1 (norm_nonneg (EuclideanSpace.single i (1:ℝ))))
  · have h := ((hd.differentiable (by simp) x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (EuclideanSpace.single j (1:ℝ)) x)).fderiv
    rw [h]
    simp only [ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    simpa only [he,mul_one] using (hb x).2

/-- Smoothness, range, plateaux, supports and derivative bounds of the two fixed profiles. The
constant depends only on `R`. -/
theorem fixed_profiles : ∃ C : ℝ → ℝ≥0∞, ∀ R > 0, C R < ⊤ ∧
    ContDiff ℝ ∞ (fixedInner R : EuclideanSpace ℝ (Fin 3) → ℝ) ∧
    ContDiff ℝ ∞ (fixedOuter R : EuclideanSpace ℝ (Fin 3) → ℝ) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3),
      fixedInner R x ∈ Icc (0:ℝ) 1 ∧ fixedOuter R x ∈ Icc (0:ℝ) 1 ∧
      (‖x‖ ≤ R → fixedInner R x = 1) ∧ (‖x‖ ≤ 3 * R → fixedOuter R x = 1) ∧
      (2 * R ≤ ‖x‖ → fixedInner R x = 0) ∧ (4 * R ≤ ‖x‖ → fixedOuter R x = 0)) ∧
    (∀ n : ℕ, n ≠ 0 →
      tsupport (iteratedFDeriv ℝ n (fixedInner R : EuclideanSpace ℝ (Fin 3) → ℝ)) ⊆
        {x | R ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R} ∧
      tsupport (iteratedFDeriv ℝ n (fixedOuter R : EuclideanSpace ℝ (Fin 3) → ℝ)) ⊆
        {x | 3 * R ≤ ‖x‖ ∧ ‖x‖ ≤ 4 * R}) ∧
    cartesianSum (fixedInner R) + cartesianSum (fixedOuter R) ≤ C R := by
  refine ⟨fun R => cartesianSum (fixedInner R) + cartesianSum (fixedOuter R),fun R hR => ?_⟩
  have h₁ : R < 2 * R := by linarith
  have h₂ : 3 * R < 4 * R := by linarith
  have h₃ : 0 < 3 * R := by linarith
  simp only [fixedInner_eq hR,fixedOuter_eq hR]
  exact ⟨ENNReal.add_lt_top.mpr ⟨cartesianSum_lt hR h₁,cartesianSum_lt h₃ h₂⟩,
    profile_smooth hR h₁,profile_smooth h₃ h₂,
    fun x => ⟨profile_mem _ _ x,profile_mem _ _ x,profile_one h₁,profile_one h₂,
      profile_zero h₁,profile_zero h₂⟩,
    fun n hn => ⟨derivative_tsupport h₁ hn,derivative_tsupport h₂ hn⟩,le_rfl⟩

end Curvature.AngularCutoff.RadialProfile
