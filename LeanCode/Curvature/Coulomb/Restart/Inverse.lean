import Curvature.Coulomb.Window.CoordinateValues
import Curvature.Elliptic.GradientEstimates
import Curvature.Elliptic.WindowEnergy

/-!
# The inverse of the divergence problem on a leaf

Proposition `st:coulomb-restart:inverse-prop`. For a one-form `F` of class `H¹_ext` with values
in a finite dimensional Euclidean space there is exactly one class `v` in `L⁶` with square
integrable differential and `Δv = div F` in distributions. The scalar equation is solved by the
coordinate energy, and the regularity of its gradient gives `v ∈ X`. The estimates use the
equation tested with `v` and the Hessian bound.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction RealInnerProductSpace
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Elliptic (H1 Form L2Field WeakGradient Test)
open Connection.Buffer (Cb zero)
open Mixed (derivs)
open Sobolev (axis classicalGradient MultiIndex)
open Sobolev.Homogeneous (gradientClosure testGradient testGradient_ae)
open Window (EquivalentNorm graphEquiv graphEquiv_value partials_of_graph)

local notation "I" => 𝓘(ℝ, X)
local notation "ξ" => OpenPartialHomeomorph.refl X

namespace RegularLeaf

variable {C_S K : ℝ} (S : RegularLeaf C_S K)

section Scalar

theorem flux_lower : 0 < S.ratio ^ (-(5:ℝ)/2) :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le S.one_le) _

theorem flux_order : S.ratio ^ (-(5:ℝ)/2) ≤ S.ratio ^ (5/2:ℝ) :=
  Real.rpow_le_rpow_of_exponent_le S.one_le (by norm_num)

theorem flux_form (x : X) (v : X) :
    S.ratio ^ (-(5:ℝ)/2) * ‖v‖ ^ 2 ≤ ⟪euclideanOperator (flux S.g x) v, v⟫ ∧
      ⟪euclideanOperator (flux S.g x) v, v⟫ ≤ S.ratio ^ (5/2:ℝ) * ‖v‖ ^ 2 := by
  have h := (coefficient_bounds S.riem S.one_le S.comparable x).2.2.2.1 v
  have he : ⟪euclideanOperator (flux S.g x) v, v⟫ = v.ofLp ⬝ᵥ flux S.g x *ᵥ v.ofLp := by
    rw [euclideanOperator_apply, PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ => rfl
  rwa [he]

theorem flux_contDiff : ContDiff ℝ ∞ (flux S.g) :=
  contDiffOn_univ.mp (matrix_smoothOn fun i j => (flux_smooth S.riem i j).contDiffOn)

theorem scalar_bounds : Elliptic.WindowEnergy.Bounds (flux S.g) (S.ratio ^ (-(5:ℝ)/2))
    (S.ratio ^ (5/2:ℝ)) where
  measurable := S.flux_contDiff.continuous.aestronglyMeasurable
  positive := S.flux_lower
  order := S.flux_order
  symmetric := .of_forall S.flux_symm
  lower := .of_forall fun x v => (S.flux_form x v).1
  upper := .of_forall fun x => ContinuousLinearMap.opNorm_le_bound _
    (S.flux_lower.le.trans S.flux_order) fun v => Elliptic.DifferenceQuotient.matrix_bound
      (S.flux_symm x) S.flux_lower S.flux_order (S.flux_form x) v

theorem scalar_coefficients : Elliptic.GradientEstimates.Coefficients (flux S.g)
    (S.ratio ^ (-(5:ℝ)/2)) (S.ratio ^ (5/2:ℝ)) 0 where
  smooth := S.flux_contDiff
  symm := S.flux_symm
  lower := S.flux_lower
  order := S.flux_order
  bounds := S.flux_form
  derivatives β _ hd := by
    have h := Cb.represents S.coefficient ⟨β, Weighted.mem_indices.mpr hd⟩
    rw [S.coefficient_eq] at h
    rw [← h]
    exact BoundedContinuousFunction.memLp_top _

theorem fluxAct_real (A : Mat₃) (v : Form ℝ) : fluxAct ℝ A v = euclideanOperator A v := rfl

/-- The flux operator tested with the gradient of a real test function. -/
theorem fluxL_test (G : L2Field (Form ℝ)) (φ : Test ⊤) : ⟪S.fluxL ℝ G, testGradient ℝ φ⟫ =
    ∫ x, ⟪Elliptic.QuotientEnergy.act (flux S.g) G x, classicalGradient φ x⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [S.fluxL_ae G, testGradient_ae ℝ φ] with x h₁ h₂
  rw [h₁, h₂]
  rfl

/-- The scalar equation has a solution of class `X`. -/
theorem scalar_solution (F : H1 ℝ (Form ℝ)) : ∃ v : Elliptic.X ℝ ℝ,
    S.fluxL ℝ (v.gradient - F.value) ∈ (gradientClosure ℝ ℝ)ᗮ := by
  let P : H1 ℝ (Form ℝ) := -(S.fluxH ℝ F)
  have hP : P.value = -(S.fluxL ℝ F.value) := by
    rw [← S.fluxH_value]
    rfl
  obtain ⟨u, hu⟩ := S.scalar_bounds.solve_vector (Lp.memLp P.value)
  have he : Elliptic.QuotientEnergy.Equation (flux S.g) u.gradient (0 : L2Field ℝ) P.value := by
    intro φ
    rw [hu φ]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure X)] with x hx
    rw [hx]
  have h₀ : Sobolev.HasL2Partials 0 (0 : L2Field ℝ) := fun α hα =>
    partials_of_graph (0 : H1 ℝ ℝ) α (Weighted.mem_indices.mpr
      ((Weighted.mem_indices.mp hα).trans zero_le_one))
  have hr := (Elliptic.GradientEstimates.gradient_estimates S.scalar_coefficients he h₀
    (partials_of_graph P)).1
  obtain ⟨h, hh⟩ := (Connection.Buffer.H.exists_iff 1 u.gradient).mpr hr
  let G : H1 ℝ (Form ℝ) := graphEquiv (Form ℝ) h
  have hG : G.value = u.gradient := (graphEquiv_value h).trans hh
  have hl {A : Type} [NormedAddCommGroup A] (T : L2Field A) :
      LocallyIntegrableOn T (⊤ : Elliptic.Region) volume :=
    ((Lp.memLp T).locallyIntegrable (by norm_num)).locallyIntegrableOn _
  have hw := G.weak
  rw [hG] at hw
  obtain ⟨v, hv, hv₁, -⟩ := Elliptic.X.exists_of_weak ℝ (Lp.memLp u.value) (Lp.memLp u.gradient)
    (Lp.memLp G.gradient) u.weak ((Elliptic.weak_hessian_eq u.weak (hl _) (hl _)).mpr hw)
  refine ⟨v, (mem_orthogonal_iff _).mpr fun φ => ?_⟩
  rw [show v.gradient = u.gradient from Lp.ext hv₁, map_sub, inner_sub_left, S.fluxL_test, hu φ,
    hP, L2.inner_def]
  have h₁ : ∫ x, (0 : X → ℝ) x * φ x = 0 := by simp
  rw [h₁, zero_sub, ← integral_neg, sub_eq_zero]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg (S.fluxL ℝ F.value), testGradient_ae ℝ φ] with x h₁ h₂
  rw [h₁, h₂, Pi.neg_apply, inner_neg_left, neg_neg]

end Scalar

end RegularLeaf
end Curvature.Coulomb
