import Curvature.Elliptic.ScalarChart.Coefficients.Norms
import Curvature.Geometry.Bochner.Tensor
import Curvature.Geometry.RicciCoordinates

/-!
# The leaf Hessian in chart coordinates

Part 7, used in `st:fd038-2:lapse-initial`. The Cartesian entries of the Levi-Civita
Hessian of a smooth function are `D_a D_b u - γ^c_ab D_c u`. The Christoffel array costs
one derivative of the metric, so the difference from the Euclidean Hessian is at most an
absolute multiple of `|Dg| |Du|` at each point.
-/

open Filter MeasureTheory Set Matrix Manifold IsManifold
open scoped ENNReal ContDiff Matrix.Norms.Frobenius RealInnerProductSpace Manifold
noncomputable section

namespace Curvature.Elliptic.ScalarChart

open Initial.Local (ambient SmoothData)
open RicciCoordinates (Γ part)
open Sobolev (classicalGradient axis)

local notation "I" => 𝓘(ℝ,Point)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

variable {g : Field Mat} (hg : Metric g) {u : Field ℝ}

/-- The Cartesian entries of the covariant Hessian of the leaf. -/
def leafHessian (u : Field ℝ) (x : Point) : Mat :=
  DivCurl.tensorBlock Initial.basis
    (Tensor.hessian Initial.basis hg.riemannian.toSmoothMetric u x)

private theorem coordinates (hχ : OpenPartialHomeomorph.refl Point ∈ maximalAtlas I ∞ Point)
    (x : Point) (hx : x ∈ (OpenPartialHomeomorph.refl Point).source) :
    Atlas.coordinateBasis hχ hx Initial.basis = Initial.basis := by
  refine Module.Basis.eq_of_apply_eq fun j => ?_
  rw [Atlas.coordinateBasis_apply, Atlas.differential_symm_apply]
  change mfderiv I I (id : Point → Point) x (Initial.basis j) = _
  rw [mfderiv_id]
  rfl

theorem fderiv_expand (u : Field ℝ) (x v : Point) :
    fderiv ℝ u x v = ∑ c, v c * classicalGradient u x c := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, smul_eq_mul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  rfl

/-- The coordinate formula `∇²_ab u = D_a D_b u - γ^c_ab D_c u`. -/
theorem leafHessian_apply (hu : ContDiff ℝ ∞ u) (x : Point) (a b : Index) :
    leafHessian hg u x a b = classicalGradient (classicalGradient u) x a b -
      ∑ c, Γ g c a b x * classicalGradient u x c := by
  have hs : SmoothData g g := ⟨hg.smooth, hg.smooth, hg.positive, hg.symmetric⟩
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) x
  have hw : ContMDiff I ℝ₀ ∞ u := contMDiff_iff_contDiff.mpr hu
  have h := Bochner.hessian_inChart hg.riemannian.toSmoothMetric hχ hw Initial.basis ![a,b]
    (x := x) (mem_univ x)
  have hi := Tensor.inChart_apply Initial.basis hχ (mem_univ x)
    (Tensor.hessian Initial.basis hg.riemannian.toSmoothMetric u) Fin.elim0 ![a,b]
  change Tensor.inChart Initial.basis (OpenPartialHomeomorph.refl Point) _ _ _ x = _ at hi
  rw [coordinates hχ x (mem_univ x)] at hi
  rw [leafHessian, DivCurl.tensorBlock, Matrix.of_apply]
  refine Eq.trans hi.symm (h.trans ?_)
  have hb (j : Index) : Initial.basis j = axis j := RicciCoordinates.basis_apply j
  rw [show (chartAt Point x) = OpenPartialHomeomorph.refl Point from rfl, ambient,
    Temporal.Interior.coefficients_refl, Chart.scalarHessian, Chart.oneFormD_apply]
  change fderiv ℝ (fderiv ℝ u) x (Initial.basis a) (Initial.basis b) - _ = _
  rw [hb, hb]
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  congr 1
  · rw [classical_hessian_entry hu]
    change _ = fderiv ℝ (fun y => fderiv ℝ u y (axis b)) x (axis a)
    rw [(Chart.hasFDerivAt_eval hd.hasFDerivAt (axis b)).fderiv]
    rfl
  · change fderiv ℝ u x (Chart.christoffel (RicciCoordinates.field g) x (Initial.basis a)
      (Initial.basis b)) = _
    rw [hb, hb, fderiv_expand]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [RicciCoordinates.Γ_chart hs.patch.metric₂ hs.metric.contDiffOn (mem_univ x)]
    rfl

include hg in
/-- The entries of the Christoffel array cost one derivative of the metric. -/
theorem Metric.christoffel_le (x : Point) (c a b : Index) :
    |Γ g c a b x| ≤ 9 * ‖classicalGradient g x‖ := by
  have hn := norm_nonneg (classicalGradient g x)
  have he (i j l : Index) : |RicciCoordinates.grad g x i j l| ≤ ‖classicalGradient g x‖ :=
    (RicciCoordinates.entry_le _ j l).trans (PiLp.norm_apply_le (classicalGradient g x) i)
  have hi (i j : Index) : |(g x)⁻¹ i j| ≤ 2 := by
    have h := (hg.operator_bounds x).2
    have h₁ : |(g x)⁻¹ i j| ≤ ‖euclideanOperator (g x)⁻¹ (axis j)‖ := by
      refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le (euclideanOperator (g x)⁻¹ (axis j)) i)
      rw [Real.norm_eq_abs]
      congr 1
      change _ = ((g x)⁻¹ *ᵥ (axis j).ofLp) i
      simp [axis, Matrix.mulVec_single]
    refine h₁.trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    rw [show ‖(axis j : Point)‖ = 1 by simp [axis], mul_one]
    exact h
  have hl (l : Index) : |RicciCoordinates.L (RicciCoordinates.grad g x) a b l| ≤
      3 * ‖classicalGradient g x‖ := by
    have h₁ := abs_le.mp (he a b l)
    have h₂ := abs_le.mp (he b a l)
    have h₃ := abs_le.mp (he l a b)
    unfold RicciCoordinates.L
    exact abs_le.mpr ⟨by linarith [h₁.1, h₂.1, h₃.2], by linarith [h₁.2, h₂.2, h₃.1]⟩
  rw [Γ, RicciCoordinates.G, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have hs : |∑ l, (g x)⁻¹ c l * RicciCoordinates.L (RicciCoordinates.grad g x) a b l| ≤
      ∑ _l : Index, 2 * (3 * ‖classicalGradient g x‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (hi c l) (hl l) (abs_nonneg _) (by norm_num)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  push_cast at hs
  linarith

/-- The Euclidean Hessian as a matrix has the same Frobenius length. -/
theorem hessian_matrix_norm (H : Hessian ℝ) : ‖(Matrix.of fun a b => H a b : Mat)‖ = ‖H‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobenius_norm_sq, hessian_sq]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (sq_abs (H i j)).symm

/-- Pointwise comparison of the two Hessians. -/
theorem Metric.leafHessian_le (hu : ContDiff ℝ ∞ u) (x : Point) :
    ‖leafHessian hg u x‖ ≤ ‖classicalGradient (classicalGradient u) x‖ +
      81 * (‖classicalGradient g x‖ * ‖classicalGradient u x‖) := by
  let E : Mat := Matrix.of fun a b => ∑ c, Γ g c a b x * classicalGradient u x c
  have h : leafHessian hg u x =
      (Matrix.of fun a b => classicalGradient (classicalGradient u) x a b : Mat) - E := by
    ext a b
    exact leafHessian_apply hg hu x a b
  have hp : 0 ≤ ‖classicalGradient g x‖ * ‖classicalGradient u x‖ := by positivity
  have he (a b : Index) : ‖E a b‖ ≤ 27 * (‖classicalGradient g x‖ * ‖classicalGradient u x‖) := by
    have hs : ‖E a b‖ ≤ ∑ _c : Index, 9 * ‖classicalGradient g x‖ * ‖classicalGradient u x‖ := by
      refine (norm_sum_le (Finset.univ : Finset Index)
        fun c => Γ g c a b x * classicalGradient u x c).trans (Finset.sum_le_sum fun c _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (hg.christoffel_le x c a b) (PiLp.norm_apply_le (classicalGradient u x) c)
        (norm_nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    push_cast at hs
    linarith
  have hE : ‖E‖ ≤ 81 * (‖classicalGradient g x‖ * ‖classicalGradient u x‖) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [frobenius_norm_sq]
    calc
      _ ≤ ∑ _a : Index, ∑ _b : Index,
          (27 * (‖classicalGradient g x‖ * ‖classicalGradient u x‖))^2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (he a b) _
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  rw [h]
  refine (norm_sub_le _ _).trans (add_le_add (hessian_matrix_norm _).le hE)

end Curvature.Elliptic.ScalarChart
