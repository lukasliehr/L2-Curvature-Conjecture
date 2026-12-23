import Curvature.Atoms.NormalizedWeights
import Curvature.Strategy.NormalGraph.CollarArrays
import Curvature.Strategy.NormalGraph.SelectedFields

/-!
# The normalized reference datum

Step 1 of `st:a28-normal-graph:prefix`. The joined fields `(g_CE,k_CE)` of the extension theorem
give the signed normalized datum `g₀(x) = g_CE(4x)`, `k₀(x) = 4σk_CE(4x)`. It is maximal vacuum
initial data, its weighted sums at the lowest orders at most double, and all the first derivatives
of the metric are square integrable.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.Strategy.NormalGraph
open Atoms (weightedSum)
open Atoms.NormalizedWeights (scaleH scaleK size)
open Coulomb (Mat₃)
open Extension.Classical (Choices Setup ReferenceData Sym eSym entries matrixField)
open Extension.Classical.Final (metricField metricField_apply)
open Harmonic (X)
open Sobolev (axis classicalGradient)
open Weighted (MemWeighted)

section Arrays

/-- The matrix of a symmetric array. The Frobenius norm is the Euclidean norm of the array. -/
def symMatrix : Sym →L[ℝ] Mat₃ :=
  LinearMap.toContinuousLinearMap (entries.toLinearMap ∘ₗ Sym.subtype)

theorem symMatrix_norm (A : Sym) : ‖symMatrix A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq,Coulomb.frobenius_inner]
  refine Eq.trans ?_ (Extension.Classical.matrix_length_sq A.val).symm
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (sq _).symm

theorem cartesian_metricField (G : X → Sym) (x : X) :
    cartesian (metricField G x) = symMatrix (G x) := by
  ext i j
  refine (metricField_apply G x (axis i) (axis j)).trans ?_
  simp [axis,matrixField,symMatrix]

/-- The derivatives of a field of symmetric arrays and of the entries of its form. -/
theorem symmetric_gradient {G : X → Sym} (hG : ContDiff ℝ ∞ G) (x : X) :
    ‖classicalGradient (fun y => cartesian (metricField G y)) x‖ = ‖classicalGradient G x‖ := by
  simp only [cartesian_metricField]
  exact gradient_isometry symMatrix symMatrix_norm (hG.differentiable (by simp) x)

end Arrays

variable {c : Choices} {S : Setup c} (Z : ReferenceData S)

/-- The size `d = ‖g_CE - I‖_{H²_{-1/2},1} + ‖k_CE‖_{H¹_{-3/2},1}` of the joined fields. -/
def referenceSize : ℝ≥0∞ :=
  weightedSum 2 (-1/2) (fun x => Z.g x - eSym) + weightedSum 1 (-3/2) Z.k

/-- The size is also the sum of the norms with weak derivatives. -/
theorem referenceSize_eq : referenceSize Z =
    Extension.Classical.sumNorm ⊤ 2 (-1/2) (fun x => Z.g x - eSym) +
      Extension.Classical.sumNorm ⊤ 1 (-3/2) Z.k :=
  congrArg₂ (· + ·) (Atoms.weightedSum_eq (Z.fields.g_smooth.sub contDiff_const) _ _)
    (Atoms.weightedSum_eq Z.fields.k_smooth _ _)

variable {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
include hσ

/-- The normalized datum is maximal vacuum initial data between `I/2` and `3I/2`. -/
theorem normalized_data : SpaceData (metricField (scaleH Z.g)) (metricField (scaleK σ Z.k)) ∧
    ∀ x v : X, 1/2 * ‖v‖^2 ≤ metricField (scaleH Z.g) x v v ∧
      metricField (scaleH Z.g) x v v ≤ 3/2 * ‖v‖^2 := by
  obtain ⟨-,-,-,h,hb,-⟩ := selected_fields Z
  have hn := normalized_initial h hb hσ
  rwa [dilatedMetric_eq,dilatedSecond_eq] at hn

/-- The weighted memberships and the lowest norms of the normalized datum. -/
theorem normalized_sizes :
    (∀ j, MemWeighted ⊤ j (-1/2) (fun x => scaleH Z.g x - eSym) ∧
      MemWeighted ⊤ j (-3/2) (scaleK σ Z.k)) ∧
    weightedSum 2 (-1/2) (fun x => scaleH Z.g x - eSym) + weightedSum 1 (-3/2) (scaleK σ Z.k) ≤
      2 * referenceSize Z ∧
    eLpNorm (classicalGradient (scaleH Z.g)) 2 volume =
      ENNReal.ofReal ((4:ℝ)^(-1/2 : ℝ)) * eLpNorm (classicalGradient Z.g) 2 volume ∧
    eLpNorm (classicalGradient (scaleH Z.g)) 2 volume ≤ 2 * referenceSize Z := by
  have hs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨-,-,-,-,-,hm⟩ := selected_fields Z
  obtain ⟨h₁,-,h₂,-,h₃,-,h₄,-⟩ := Atoms.NormalizedWeights.normalized_weights eSym
    Z.fields.g_smooth Z.fields.k_smooth hs (fun j => (hm j).1) fun j => (hm j).2
  refine ⟨h₁,h₂,h₃,h₄.trans (mul_le_mul_left ?_ _)⟩
  rw [← ENNReal.ofReal_ofNat]
  refine ENNReal.ofReal_le_ofReal ?_
  exact (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)).trans (by norm_num)

end Curvature.Strategy.NormalGraph
