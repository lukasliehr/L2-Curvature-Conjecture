import Curvature.Geometry.HarmonicBackground.Topology
import Curvature.Geometry.HarmonicBackground.Calculus
import Curvature.Geometry.HarmonicBackground.Integration

/-!
# Background results for the harmonic radius

Part 3, `st:harmonic-a:background`. The topology, analysis and integral
arguments are in the three modules above. This file supplies the
half-line version of the radial formula, the orthonormal eigenbasis and
the Hilbert space decomposition. The imported results
`smoothLocalInverse_of_linearEquiv`, `lebesgue_number`,
`GeometryBackground.chain`, `GeometryBackground.mixed_second`,
`Einstein.matrix_inverse_differential`, `Sobolev.local_integration_by_parts`,
`holder_finset_prod`, `Fourier.mixed_integral`, `matrix_estimates` and
`smooth_primitive` supply the corresponding referenced clauses.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real RealInnerProductSpace

noncomputable section

namespace Curvature.HarmonicBackground

/-- A nonnegative measurable integrand on the half-line itself. The right
side uses the Lebesgue measure induced on that subtype. -/
theorem radial_halfline {F : Ici (0:ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x : Three, F ⟨‖x‖,norm_nonneg _⟩) =
      ∫⁻ t : Ici (0:ℝ), ENNReal.ofReal (4*π*t.val^2) * F t ∂volume.comap Subtype.val := by
  let f := fun t : ℝ => F ⟨|t|,abs_nonneg t⟩
  have hm : Measurable f := hF.comp (continuous_abs.measurable.subtype_mk)
  have he (x : Three) : F ⟨‖x‖,norm_nonneg _⟩ = f ‖x‖ :=
    congrArg F (Subtype.ext (abs_of_nonneg (norm_nonneg x)).symm)
  simp_rw [he]
  rw [radial_integral hm, ← lintegral_subtype_comap measurableSet_Ici]
  refine lintegral_congr fun t => ?_
  have h : f t = F t := congrArg F (Subtype.ext (abs_of_nonneg t.property))
  rw [h]

theorem eigenbasis {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    ∃ (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (l : Fin d → ℝ),
      ∀ i, A.mulVec (e i).ofLp = l i • (e i).ofLp := by
  have ha := Matrix.isHermitian_iff_isSymm.mpr hA
  exact ⟨ha.eigenvectorBasis,ha.eigenvalues,ha.mulVec_eigenvectorBasis⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem orthogonal_split (K : Submodule ℝ E) [CompleteSpace K] :
    K ⊓ Kᗮ = ⊥ ∧ K ⊔ Kᗮ = ⊤ ∧ ∀ x : E, ∃ y ∈ K, ∃ z ∈ Kᗮ, y + z = x := by
  have h := K.isCompl_orthogonal
  exact ⟨h.inf_eq_bot,h.sup_eq_top,fun _ => Submodule.mem_sup.mp (by rw [h.sup_eq_top]; trivial)⟩

theorem finite_split (K : Submodule ℝ E) [FiniteDimensional ℝ K] :
    K ⊓ Kᗮ = ⊥ ∧ K ⊔ Kᗮ = ⊤ ∧ ∀ x : E, ∃ y ∈ K, ∃ z ∈ Kᗮ, y + z = x := by
  letI := FiniteDimensional.complete ℝ K
  exact orthogonal_split K

end Curvature.HarmonicBackground
