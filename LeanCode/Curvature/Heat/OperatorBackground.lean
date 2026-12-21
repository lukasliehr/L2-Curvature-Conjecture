import Curvature.Heat.PositiveSpectrum

/-!
# Real spectral calculus in a complex operator algebra

Part 5, `st:heat-a:background`, items 1–5. We use the real scalar
restriction of the unital complex C⋆-algebra throughout. A positive
quadratic form is expressed in the complex partial order, so its
imaginary part must vanish.
-/

open Set
open scoped ComplexOrder InnerProductSpace NNReal

noncomputable section

namespace Curvature.Heat

/-- The common compact spectral interval, including both endpoints. -/
abbrev Y : Set ℝ := Icc 0 1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Item 1. The inherited C⋆-algebra structure uses the operator norm. -/
theorem operator_algebra (T : H →L[ℂ] H) :
    letI : CStarAlgebra (H →L[ℂ] H) := inferInstance
    star T = ContinuousLinearMap.adjoint T ∧ ‖star T * T‖ = ‖T‖ ^ 2 :=
  ⟨T.star_eq_adjoint, CStarRing.norm_star_mul_self.trans (sq ‖T‖).symm⟩

section Algebra

variable {A : Type*} [CStarAlgebra A] {a : A}

/-- Item 2. The real unital star homomorphism on the compact spectrum.
Taking the supremum of nonnegative norms includes an empty spectrum. -/
theorem real_calculus (ha : IsSelfAdjoint a) :
    IsCompact (spectrum ℝ a) ∧ Isometry (cfcHom (R := ℝ) ha) ∧
    cfcHom ha ((ContinuousMap.id ℝ).restrict (spectrum ℝ a)) = a ∧
    ∀ f : C(spectrum ℝ a, ℝ), IsSelfAdjoint (cfcHom ha f) ∧
      ‖cfcHom ha f‖ = ‖f‖ ∧ ‖f‖₊ = ⨆ r, ‖f r‖₊ :=
  ⟨ContinuousFunctionalCalculus.isCompact_spectrum a, isometry_cfcHom a ha,
    cfcHom_id ha, fun f => ⟨cfcHom_predicate ha f, norm_cfcHom a f ha,
      f.nnnorm_eq_iSup_nnnorm⟩⟩

/-- Item 3. Completeness supplies convergence in the operator norm. -/
theorem summable_powers (ha : ‖a‖ < 1) : Summable (fun n : ℕ => a ^ n) :=
  summable_geometric_of_norm_lt_one ha

/-- Item 3, with no nontriviality or self-adjointness assumption. -/
theorem spectrum_abs_le {r : ℝ} (hr : r ∈ spectrum ℝ a) : |r| ≤ ‖a‖ := by
  rcases subsingleton_or_nontrivial A with h | h
  · rw [spectrum.of_subsingleton] at hr
    exact False.elim hr
  · simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem hr

end Algebra

/-- Item 4 in the first-linear convention of the text. -/
theorem nonnegative_spectrum {T : H →L[ℂ] H} (hs : IsSelfAdjoint T)
    (hp : ∀ x, 0 ≤ ⟪x, T x⟫_ℂ) : spectrum ℝ T ⊆ Ici 0 :=
  positive_spectrum hs fun x =>
    ⟨_, (Complex.nonneg_iff.mp (hp x)).1, Complex.eq_re_of_ofReal_le (r := 0)
      (by simpa only [Complex.ofReal_zero] using hp x)⟩

/-- Item 5. This is the norm topology used for integration of symbols. -/
theorem symbols_complete : CompleteSpace C(Y, ℝ) := inferInstance

/-- The three hypotheses in `st:heat-a:calculus`, with no injectivity
condition on the contraction. -/
structure IsPositiveContraction (R : H →L[ℂ] H) : Prop where
  selfAdjoint : IsSelfAdjoint R
  nonneg : ∀ x, 0 ≤ ⟪x, R x⟫_ℂ
  norm_le : ‖R‖ ≤ 1

end Curvature.Heat
