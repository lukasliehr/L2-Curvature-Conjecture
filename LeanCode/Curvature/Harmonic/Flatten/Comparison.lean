import Curvature.Harmonic.Flatten.Basic
import Curvature.Harmonic.Flatten.Curvature
import Curvature.Harmonic.Volume

/-!
# Comparing a chart metric with flat coordinates

For `st:fd019-2:chart-lengths`, compose an actual sample chart with a
flattening of the limiting metric. A Frobenius error of at most η then
gives the two-sided quadratic comparison with factor `1 + Q * η` in
the new coordinates.
-/

open Filter Metric Set Manifold IsManifold
open scoped ContDiff Topology Manifold Matrix Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Harmonic.Flatten

open RicciCoordinates (Mat)

local notation "I" => 𝓘(ℝ, X)

variable {G : X → Mat 3} {U : Set X} {z : X} {r Q η : ℝ} {φ : OpenPartialHomeomorph X X}
    {M : Type*} [TopologicalSpace M] {χ : OpenPartialHomeomorph M X}

theorem IsFlatChart.trans_target (hφ : IsFlatChart G U z r φ) (hu : U ⊆ χ.target) :
    (χ.trans φ).target = ball 0 r := by
  rw [OpenPartialHomeomorph.trans_target, ← hφ.target]
  exact inter_eq_left.mpr fun _ hy => hu (hφ.source (φ.map_target hy))

variable [ChartedSpace X M] [IsManifold I ∞ M] {g : BilinearField I M}

theorem IsFlatChart.trans_atlas (hφ : IsFlatChart G U z r φ) (hχ : χ ∈ maximalAtlas I ∞ M) :
    χ.trans φ ∈ maximalAtlas I ∞ M := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  constructor
  · exact (contMDiffOn_iff_contDiffOn.mpr hφ.smooth).comp
      ((contMDiffOn_of_mem_maximalAtlas hχ).mono fun _ hx => hx.1) (fun _ hx => hx.2)
  · exact (contMDiffOn_symm_of_mem_maximalAtlas hχ).comp
      ((contMDiffOn_iff_contDiffOn.mpr hφ.inverse).mono fun _ hx => hx.1) (fun _ hx => hx.2)

theorem quadratic_error {A B : Mat 3} (hd : ‖A - B‖ ≤ η) (v : X) :
    |v.ofLp ⬝ᵥ A *ᵥ v.ofLp - v.ofLp ⬝ᵥ B *ᵥ v.ofLp| ≤ η * ‖v‖^2 := by
  rw [← dotProduct_sub, ← Matrix.sub_mulVec, matrix_form_inner]
  have h := (euclideanOperator (A - B)).le_of_opNorm_le ((opNorm_le_frobenius _).trans hd) v
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left h (norm_nonneg v)).trans_eq (by ring))

private theorem compare_forms {a b d : ℝ} (hQ : 0 < Q) (hη : 0 ≤ η)
    (ha : Q⁻¹ * d ≤ a) (hb : Q⁻¹ * d ≤ b) (he : |a - b| ≤ η * d) :
    (1+Q*η)⁻¹ * b ≤ a ∧ a ≤ (1+Q*η) * b := by
  rw [inv_mul_le_iff₀ hQ] at ha hb
  rw [inv_mul_le_iff₀ (by positivity : 0 < 1+Q*η)]
  constructor
  · linarith [(abs_le.mp he).1, mul_le_mul_of_nonneg_left ha hη]
  · linarith [(abs_le.mp he).2, mul_le_mul_of_nonneg_left hb hη]

/-- The lower bounds are used in opposite directions of the comparison.
No rate of convergence or derivative bound on the error is needed. -/
theorem IsFlatChart.comparison (hφ : IsFlatChart G U z r φ)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hu : U ⊆ χ.target) (hQ : 0 < Q) (hη : 0 ≤ η)
    (hG : ∀ y ∈ U, ∀ v : X, Q⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ G y *ᵥ v.ofLp)
    (hg : ∀ y ∈ U, ∀ v : X, Q⁻¹ * ‖v‖^2 ≤ Atlas.coefficients χ g y v v)
    (hd : ∀ y ∈ U, ‖metricMatrix χ g y - G y‖ ≤ η) :
    Comparison g (χ.trans φ) (1+Q*η) := by
  intro x hx v
  obtain ⟨y, hy, rfl⟩ := φ.surjOn hx.1
  obtain ⟨p, hp, rfl⟩ := χ.surjOn (hu (hφ.source hy))
  let ψ := χ.trans φ
  have hψ := hφ.trans_atlas hχ
  have hp' : p ∈ ψ.source := ⟨hp, hy⟩
  have ht : ψ ∘ χ.symm =ᶠ[𝓝 (χ p)] φ := by
    filter_upwards [χ.open_target.mem_nhds (χ.map_source hp)] with y hy'
    exact congrArg φ (χ.right_inv hy')
  have hsurj : Function.Surjective (fderiv ℝ φ (χ p)) := by
    intro u
    refine ⟨Atlas.differential hχ hp ((Atlas.differential hψ hp').symm u), ?_⟩
    rw [← ht.fderiv_eq, Atlas.transition_apply hχ hp hψ hp',
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨w, rfl⟩ := hsurj v
  have hc := Atlas.coefficients_transition hχ hp hψ hp' g w w
  rw [ht.fderiv_eq] at hc
  have hl := hφ.pullback _ hy w w
  rw [real_inner_self_eq_norm_sq, field_quadratic] at hl
  have he := quadratic_error (hd _ (hφ.source hy)) w
  rw [metric_quadratic] at he
  have h := compare_forms hQ hη (hg _ (hφ.source hy) w) (hG _ (hφ.source hy) w) he
  rw [hc, ← hl] at h
  exact h

end Curvature.Harmonic.Flatten
