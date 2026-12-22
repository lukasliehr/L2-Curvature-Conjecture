import Curvature.Harmonic.MetricChange.Geometry
import Curvature.Exterior.SymbolJets.Calculus

/-!
# Jets of a two-covariant pullback

For `st:fd094-1:pullback`, expand the metric defect before taking
derivatives. Every product then has at least one differentiated
or undifferentiated defect. The matrix and transpose use the full
Frobenius length.
-/

open Filter Metric Set
open scoped Matrix Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Pullback

open Harmonic (X)
open Einstein (Mat)
open Harmonic.MetricChange (jac matrixOf transpose)
open Optical.JetProducts (jet jet_le term nonneg bilinear add derivative)
open Graph.JetBound (finite)

abbrev Array := X → Mat 3

def productCost (m : ℕ) := 2^m * ‖ContinuousLinearMap.mul ℝ (Mat 3)‖

def pairCost (m : ℕ) (D : ℝ) := (productCost m * D)^2

def pull (J A : Array) := (transpose ∘ J) * A * J

variable {J A : Array} {x : X} {Z : X → X} {K D E : ℝ} {m : ℕ}

theorem productCost_nonneg (m : ℕ) : 0 ≤ productCost m := by unfold productCost; positivity

theorem product (hJ : ContDiffAt ℝ ∞ J x) (hA : ContDiffAt ℝ ∞ A x) (m : ℕ) :
    jet m (J * A) x ≤ productCost m * jet m J x * jet m A x :=
  bilinear (ContinuousLinearMap.mul ℝ (Mat 3)) hJ hA m

theorem transpose_bound (hJ : ContDiffAt ℝ ∞ J x) (m : ℕ) :
    jet m (transpose ∘ J) x ≤ jet m J x :=
  SymbolJets.post transpose (fun T => (frobenius_transpose T).le) hJ m

theorem pull_smooth (hJ : ContDiffAt ℝ ∞ J x) (hA : ContDiffAt ℝ ∞ A x) :
    ContDiffAt ℝ ∞ (pull J A) x :=
  ((transpose.contDiff.contDiffAt.comp x hJ).mul hA).mul hJ

theorem pull_bound (hJ : ContDiffAt ℝ ∞ J x) (hA : ContDiffAt ℝ ∞ A x)
    (hj : jet m J x ≤ D) (ha : jet m A x ≤ K) :
    jet m (pull J A) x ≤ pairCost m D * K := by
  have hp := productCost_nonneg m
  have ht := transpose.contDiff.contDiffAt.comp x hJ
  have hd := nonneg.trans hj
  have h₁ := (product ht hA m).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left ((transpose_bound hJ m).trans hj) hp)
      ha nonneg (mul_nonneg hp hd))
  refine (product (ht.mul hA) hJ m).trans ((mul_le_mul (mul_le_mul_of_nonneg_left h₁ hp)
    hj nonneg (mul_nonneg hp (nonneg.trans h₁))).trans_eq ?_)
  unfold pairCost
  ring

theorem pull_identity (J A : Array) :
    pull J A - 1 = pull J (A-1) + ((transpose ∘ (J-1)) * J + (J-1)) := by
  funext y
  change (J y)ᵀ * A y * J y - 1 =
    (J y)ᵀ * (A y - 1) * J y + ((J y - 1)ᵀ * J y + (J y - 1))
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.transpose_sub,
    Matrix.transpose_one,Matrix.sub_mul,Matrix.one_mul]
  abel

theorem pull_defect (hJ : ContDiffAt ℝ ∞ J x) (hA : ContDiffAt ℝ ∞ A x)
    (hj : jet m J x ≤ D) (he : jet m (J-1) x ≤ E) (ha : jet m (A-1) x ≤ K) :
    jet m (pull J A - 1) x ≤ pairCost m D * K + (productCost m * E * D + E) := by
  have hp := productCost_nonneg m
  have hJ' : ContDiffAt ℝ ∞ (J-1) x := hJ.sub contDiffAt_const
  have ht := transpose.contDiff.contDiffAt.comp x hJ'
  have hb := (product ht hJ m).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left ((transpose_bound hJ' m).trans he) hp)
      hj nonneg (mul_nonneg hp (nonneg.trans he)))
  have hA' : ContDiffAt ℝ ∞ (A-1) x := hA.sub contDiffAt_const
  rw [pull_identity]
  exact (add (pull_smooth hJ hA') ((ht.mul hJ).add hJ') m).trans
    (add_le_add (pull_bound hJ hA' hj ha) ((add (ht.mul hJ) hJ' m).trans (add_le_add hb he)))

private theorem post_three {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : X → F} (L : F →L[ℝ] Mat 3) (hL : ∀ z, ‖L z‖ ≤ 3 * ‖z‖)
    (hu : ContDiffAt ℝ ∞ u x) (hb : jet m u x ≤ D) :
    jet m (L ∘ u) x ≤ 3 * D := by
  have hop := L.opNorm_le_bound (by norm_num : (0:ℝ) ≤ 3) hL
  refine jet_le fun k hk => (L.norm_iteratedFDeriv_comp_left hu (finite k)).trans ?_
  exact mul_le_mul hop ((term hk).trans hb) (norm_nonneg _) (by norm_num)

theorem jacobian (hZ : ContDiffAt ℝ ∞ Z x) (hj : jet (m+1) Z x ≤ D) :
    jet m (jac Z) x ≤ 3 * D :=
  post_three matrixOf (fun _ => Harmonic.MetricChange.matrixOf_bound le_rfl)
    (hZ.fderiv_right (m := ∞) (by simp)) (derivative.trans hj)

theorem jac_difference (hZ : ContDiffAt ℝ ∞ Z x) (hj : jet (m+1) (Z-id) x ≤ D) :
    jet m (jac Z - 1) x ≤ 3 * D := by
  have he : jac Z - 1 =ᶠ[𝓝 x] jac (Z-id) := by
    filter_upwards [(hZ.of_le (finite 1)).eventually (by simp)] with y hy
    have hi : matrixOf (ContinuousLinearMap.id ℝ X) = 1 := by
      ext i k
      change Sobolev.axis k i = (1:Mat 3) i k
      simp [Sobolev.axis,Matrix.one_apply]
    rw [Pi.sub_apply,Pi.one_apply,jac,jac,fderiv_sub (hy.differentiableAt (by simp))
      differentiableAt_id,fderiv_id,map_sub,hi]
  rw [Optical.JetProducts.congr he]
  exact jacobian (hZ.sub contDiffAt_id) hj

end Curvature.Exterior.Pullback
