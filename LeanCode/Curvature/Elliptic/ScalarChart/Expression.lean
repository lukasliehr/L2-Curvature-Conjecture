import Curvature.Elliptic.ScalarChart.Classical
import Curvature.Measure.Mollifier.Product

/-!
# The scalar chart equation in divergence and nondivergence form

Lemma `st:fd038-1:coordinate-expression`. Differentiate each flux row
using the ordered weak Hessian. Integration by parts needs only the
local integrability supplied by the weak derivative hypotheses. The
positive density can then be removed from the equality of distributions.
-/

open Filter MeasureTheory Set Matrix
open scoped ContDiff Distributions Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Elliptic.ScalarChart

open Sobolev (classicalGradient axis HasWeakDeriv integrable_test_smul testD testD_cons testD_nil)
open RicciCoordinates (part flux)

variable {g : Field Mat} {u f : Field ℝ} {D : Field Point} {H : Field (Hessian ℝ)}

private def rowD (g : Field Mat) (D : Field Point) (H : Field (Hessian ℝ)) (i : Index)
    (x : Point) :=
  ∑ j, (flux g i j x * H x i j + part i (flux g i j) x * D x j)

namespace Metric
variable (hg : Metric g)
include hg

private theorem row_weak (hu : WeakGradient ⊤ u D) (hh : WeakHessian ⊤ u H) (i : Index) :
    Partial ⊤ i (fun x => euclideanOperator (q g x) (D x) i) (rowD g D H i) := by
  refine HasWeakDeriv.finset_sum (u := fun j x => flux g i j x * D x j)
    (w := fun j x => flux g i j x * H x i j + part i (flux g i j) x * D x j)
    Finset.univ fun j _ => ?_
  exact ((weak_hessian_iff hu).mp hh i j).mul_cutoff (hg.flux_smooth i j).contDiffOn

private theorem sum_rows (D : Field Point) (H : Field (Hessian ℝ)) (x : Point) :
    ∑ i, rowD g D H i x = ρ g x * expression g D H x := by
  simp only [rowD,Finset.sum_add_distrib,expression,mul_add]
  apply congrArg₂ (· + ·)
  · simp only [flux,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul,← mul_assoc,b_entry,← mul_assoc,mul_inv_cancel₀ (hg.density_pos x).ne',
    one_mul]
  rfl

theorem test_expression (hu : WeakGradient ⊤ u D) (hh : WeakHessian ⊤ u H) (φ : Test ⊤) :
    (∫ x, ⟪euclideanOperator (q g x) (D x),classicalGradient φ x⟫) =
      -(∫ x, ρ g x * expression g D H x * φ x) := by
  have hw := hg.row_weak hu hh
  let F (i : Index) (x : Point) := testD [axis i] φ x * euclideanOperator (q g x) (D x) i
  let R (i : Index) (x : Point) := φ x * rowD g D H i x
  have hi (i : Index) (_ : i ∈ Finset.univ) : Integrable (F i) volume :=
    integrable_test_smul (hw i).source (testD [axis i] φ)
  have hj (i : Index) (_ : i ∈ Finset.univ) : Integrable (R i) volume :=
    integrable_test_smul (hw i).target φ
  calc
    _ = ∫ x, ∑ i, F i x := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [real_inner_comm,PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [F]
      rw [Real.inner_apply,testD_cons,testD_nil]
      rfl
    _ = -(∫ x, ∑ i, R i x) := by
      rw [integral_finsetSum _ hi,integral_finsetSum _ hj,← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have he := partial_equation (hw i) φ
      rw [vol_top] at he
      exact neg_eq_iff_eq_neg.mp he.symm
    _ = _ := by
      refine congrArg Neg.neg (integral_congr_ae (.of_forall fun x => ?_))
      dsimp only
      rw [show (∑ i, R i x) = φ x * ∑ i, rowD g D H i x from (Finset.mul_sum _ _ _).symm,
        hg.sum_rows,mul_comm]

private theorem weighted_local (hf : LocallyIntegrable f volume) :
    LocallyIntegrableOn (ρ g * f) (⊤ : Region) volume :=
  Sobolev.locallyIntegrableOn_smul (hf.locallyIntegrableOn _) hg.density_smooth.continuous.continuousOn

theorem weak_iff (hu : WeakGradient ⊤ u D) (hh : WeakHessian ⊤ u H)
    (hf : LocallyIntegrable f volume) :
    Weak g u f ↔ expression g D H =ᵐ[volume] f := by
  rw [weak_tests_iff hu hf]
  constructor
  · intro ht
    have h₁ := hg.weighted_local (hg.expression_local hu hh)
    have h₂ := hg.weighted_local hf
    have hz : ρ g * expression g D H - ρ g * f =ᵐ[vol ⊤] 0 := by
      refine Sobolev.test_separation (h₁.sub h₂) fun φ => ?_
      rw [Sobolev.test_integral_eq]
      simp only [Pi.sub_apply,smul_sub]
      rw [integral_sub (integrable_test_smul h₁ φ) (integrable_test_smul h₂ φ),sub_eq_zero]
      have he := neg_injective ((hg.test_expression hu hh φ).symm.trans (ht φ))
      simpa only [smul_eq_mul,Pi.mul_apply,mul_comm (φ _)] using he
    rw [vol_top] at hz
    filter_upwards [hz] with x hx
    exact mul_left_cancel₀ (hg.density_pos x).ne' (sub_eq_zero.mp hx)
  intro he φ
  refine (hg.test_expression hu hh φ).trans (congrArg Neg.neg (integral_congr_ae ?_))
  filter_upwards [he] with x hx
  rw [hx]

theorem classical_weak (hu : ContDiff ℝ ∞ u) : Weak g u (classical g u) :=
  (hg.weak_iff (smooth_gradient hu) (smooth_hessian hu)
    (hg.expression_local (smooth_gradient hu) (smooth_hessian hu))).mpr .rfl

end Metric
end Curvature.Elliptic.ScalarChart
