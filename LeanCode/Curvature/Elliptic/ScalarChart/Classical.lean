import Curvature.Elliptic.ScalarChart

/-!
# Sharp chart coefficients and classical representatives

In `st:fd038-1:coordinate-expression` specialize the positive
matrix bounds to the two fixed endpoints. Keep both derivative
indices in the scalar Hessian. On smooth inputs the drift is
the negative raised gauge, so the expression agrees pointwise
with the existing coordinate Laplacian.
-/

open Filter MeasureTheory Set Matrix
open scoped ContDiff Distributions Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Elliptic.ScalarChart

open Sobolev (classicalGradient classicalGradient_continuous axis hasWeakDeriv_of_contDiffOn)
open RicciCoordinates (part flux raisedGauge)

variable {g : Field Mat} {u : Field ℝ}

def lower : ℝ := (2:ℝ)^(-5/2:ℝ)
def upper : ℝ := (2:ℝ)^(5/2:ℝ)
def densityBound : ℝ := (2:ℝ)^(3/2:ℝ)

theorem lower_pos : 0 < lower := by unfold lower; positivity

theorem upper_pos : 0 < upper := by unfold upper; positivity

theorem densityBound_pos : 0 < densityBound := by unfold densityBound; positivity

theorem Metric.bounds_q (hg : Metric g) (x : Point) :
    (densityBound)⁻¹ ≤ ρ g x ∧ ρ g x ≤ densityBound ∧
    (∀ v : Point, lower * ‖v‖^2 ≤ v.ofLp ⬝ᵥ q g x *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ q g x *ᵥ v.ofLp ≤ upper * ‖v‖^2) ∧
    ‖euclideanOperator (q g x)‖ ≤ upper := by
  have he : (1/2:ℝ)^(3/2:ℝ) = (densityBound)⁻¹ := by
    rw [one_div,Real.inv_rpow (by norm_num)]
    rfl
  have hu : densityBound / (1/2:ℝ) = upper := by
    rw [upper,show (5/2:ℝ) = 3/2+1 by norm_num,Real.rpow_add (by norm_num),Real.rpow_one,
      densityBound]
    ring
  have hl : (densityBound)⁻¹ / 2 = lower := by
    rw [lower,show (-5/2:ℝ) = -(5/2) by ring,Real.rpow_neg (by norm_num),← show
      densityBound / (1/2:ℝ) = (2:ℝ)^(5/2:ℝ) from hu,inv_div,div_eq_mul_inv,div_eq_mul_inv]
    ring
  have hb := LocalBackground.metric_matrix (hg.symmetric x) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1/2:ℝ) ≤ 2) (hg.bounds x)
  dsimp only at hb
  rw [he,hl,show (2:ℝ)^(3/2:ℝ) / (1/2:ℝ) = upper from hu] at hb
  exact hb

theorem smooth_gradient (hu : ContDiff ℝ ∞ u) :
    WeakGradient ⊤ u (classicalGradient u) := by
  have h : ContDiffOn ℝ 1 u (⊤ : Region) := (hu.of_le (by simp)).contDiffOn
  exact ⟨(hasWeakDeriv_of_contDiffOn h (axis 0)).source,
    fun i => hasWeakDeriv_of_contDiffOn h (axis i)⟩

theorem classical_hessian_entry (hu : ContDiff ℝ ∞ u) (x : Point) (i j : Index) :
    classicalGradient (classicalGradient u) x i j = part i (part j u) x :=
  (DifferenceQuotient.coord_entry
    ((DifferenceQuotient.gradient_smooth hu).differentiable (by simp) x) j i).symm

theorem smooth_hessian (hu : ContDiff ℝ ∞ u) :
    WeakHessian ⊤ u (classicalGradient (classicalGradient u)) := by
  apply (weak_hessian_iff (smooth_gradient hu)).mpr
  intro i j
  have h : ContDiffOn ℝ 1 (part j u) (⊤ : Region) :=
    ((DifferenceQuotient.coord_smooth hu j).of_le (by simp)).contDiffOn
  refine (hasWeakDeriv_of_contDiffOn h (axis i)).congr .rfl ?_
  exact .of_forall fun x => (classical_hessian_entry hu x i j).symm

theorem smooth_local (hu : ContDiff ℝ ∞ u) :
    LocallyIntegrable u volume ∧ LocallyIntegrable (classicalGradient u) volume ∧
      LocallyIntegrable (classicalGradient (classicalGradient u)) volume := by
  have h : ContDiff ℝ ∞ (classicalGradient u) := DifferenceQuotient.gradient_smooth hu
  exact ⟨hu.continuous.locallyIntegrable,h.continuous.locallyIntegrable,
    (classicalGradient_continuous (h.of_le (by simp))).locallyIntegrable⟩

theorem Metric.drift (hg : Metric g) (x : Point) (j : Index) :
    b g x j = -raisedGauge g j x := by
  change (ρ g x)⁻¹ * ∑ i, part i (flux g i j) x = _
  rw [hg.geometric.one.divergence_flux (mem_univ x),mul_neg,inv_mul_cancel_left₀
    (hg.density_pos x).ne']

theorem Metric.classical_eq (hg : Metric g) (hu : ContDiff ℝ ∞ u) (x : Point) :
    classical g u x = RicciCoordinates.laplace g u x := by
  have h₂ : ContDiffOn ℝ 2 u univ :=
    (hu.of_le (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn
  rw [hg.geometric.one.laplace_formula (mem_univ x) h₂]
  simp only [classical,expression,classical_hessian_entry hu,hg.drift,neg_mul,
    Finset.sum_neg_distrib,sub_eq_add_neg]
  rfl

end Curvature.Elliptic.ScalarChart
