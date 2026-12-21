import Curvature.Introduction.Development.EndCurvature.Coordinates
import Curvature.Introduction.Development.EndCurvature.Polynomial

/-!
# Curvature in a comparable exterior chart

For `st:fd208-1:end-curvature`, the ambient estimate uses only the
pointwise vacuum identity. All slots of the ambient tensor are retained.
The constants are independent of the chart, metric and second form.
-/

open Filter Module Set IsManifold Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Development.EndCurvature

open Harmonic (X metricMatrix metricMatrix_ricci)
open Harmonic.ExteriorChart.Orders (covariant covariant_expansion secondBase second_expansion)
open Calculus.ProductDerivative (Index)
open Calculus.IntrinsicPolynomials (ricciEntry ricci_expansion)
open Extension.Ball.Density (D₁)
open Initial (basis)
open DivCurl (TimeOrientation MaximalVacuum)

local instance innerGeometric : InnerProductSpace ℝ (RicciCoordinates.Mat 3) :=
  Harmonic.InteriorHessian.frobeniusInner 3

universe u

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {J : ModelWithCorners ℝ E H} [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} {χ : OpenPartialHomeomorph M X}

local notation "γ" => inducedField I J j g

theorem ricci_entry (h : MaximalVacuum (E := X) g j T o)
    (hχ : χ ∈ maximalAtlas I ∞ M) {x : X} (hx : x ∈ χ.target) (a : Fin 2 → Index) :
    Tensor.inChart basis χ h.ricciTensor Fin.elim0 a x =
      RicciCoordinates.ricci (metricMatrix χ γ) x (a 0) (a 1) := by
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hx
  letI := tangent_finite I p
  rw [Tensor.inChart_apply basis hχ hp, Tensor.components_eq_evaluate, DivCurl.MaximalVacuum.ricciTensor,
    Tensor.ofFormField, Tensor.ofBilinear_apply, metricMatrix_ricci h.spatial hχ (χ.map_source hp)]
  change h.spatial.ricciValue p
    (Atlas.coordinateBasis hχ hp basis (a 0)) (Atlas.coordinateBasis hχ hp basis (a 1)) = _
  rw [Harmonic.ricci_inChart h.spatial hχ hp]
  simp only [Atlas.coordinateBasis_apply, ContinuousLinearEquiv.apply_symm_apply]
  simp [basis, Sobolev.axis]

theorem second_bound (h : MaximalVacuum (E := X) g j T o)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hc : Harmonic.Comparison γ χ 2)
    {x : X} (hx : x ∈ χ.target) :
    h.kLength (χ.symm x) ≤ lengthFactor 2 * ‖metricMatrix χ h.k x‖ := by
  refine length_bound h.spatial hχ hc hx h.kTensor (norm_nonneg _) fun a => ?_
  rw [DivCurl.MaximalVacuum.kTensor, second_entry hχ h.k hx]
  exact RicciCoordinates.entry_le _ _ _

/-- A fixed bound for both intrinsic polynomials, followed by the
pointwise ambient curvature estimate with constant 19. -/
theorem geometric_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : Type u} [TopologicalSpace L] [ChartedSpace X L]
      [IsManifold I ∞ L] {i : L → N} {n : ∀ p : L, TangentSpace J (i p)}
      (h : MaximalVacuum (E := X) g i n o)
      (χ : OpenPartialHomeomorph L X), χ ∈ maximalAtlas I ∞ L →
      Harmonic.Comparison (inducedField I J i g) χ 2 → ∀ x ∈ χ.target,
      h.WLength 0 (χ.symm x) ≤ C * cost (D₁ (metricMatrix χ (inducedField I J i g)))
        (metricMatrix χ h.k) x := by
  obtain ⟨b, hb, hr⟩ := polynomial_bound (u := fun a : Fin 2 → Index => ricciEntry (a 0) (a 1))
    (fun a => ricci_expansion (a 0) (a 1))
  obtain ⟨c, hc, hk⟩ := polynomial_bound (u := covariant secondBase 1)
    (covariant_expansion second_expansion 1)
  have hl := lengthFactor_nonneg 2
  have hm := lengthFactor_nonneg 3
  refine ⟨19 * (lengthFactor 2 * b + lengthFactor 3 * c), by positivity, ?_⟩
  intro L _ _ _ i n h χ hχ hcomp x hx
  let v := cost (D₁ (metricMatrix χ (inducedField I J i g))) (metricMatrix χ h.k) x
  have hv : 0 ≤ v := cost_nonneg _ _ _
  have hd := chart_data h.spatial hχ (h.k_smooth basis)
  have hi := inverse_box h.spatial hχ hcomp hx
  have h₁ : h.ricciLength (χ.symm x) ≤ lengthFactor 2 * (b * v) := by
    refine length_bound h.spatial hχ hcomp hx h.ricciTensor (by positivity) fun a => ?_
    rw [ricci_entry h hχ hx]
    exact hr hd hx hi a
  have h₂ : h.dkLength (χ.symm x) ≤ lengthFactor 3 * (c * v) := by
    refine length_bound h.spatial hχ hcomp hx h.dkTensor (by positivity) fun a => ?_
    rw [DivCurl.MaximalVacuum.dkTensor, DivCurl.MaximalVacuum.kTensor,
      Tensor.covariantDerivative_changeBasis h.spatial.toSmoothMetric (h.k_smooth basis),
      derivative_entry h.spatial hχ (h.k_smooth basis) hx]
    exact hk hd hx hi a
  obtain ⟨h₃, h₄⟩ := h.curvature_by_data (χ.symm x)
  rw [h.WLength_zero, mul_assoc (19:ℝ), add_mul, mul_assoc (lengthFactor 2), mul_assoc (lengthFactor 3)]
  exact h₃.trans (h₄.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)))

end Curvature.Development.EndCurvature
