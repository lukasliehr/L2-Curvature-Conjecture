import Curvature.Optical.Massive.Rows.Column
import Curvature.Optical.Massive.Blocks.Plane
import Curvature.Optical.Hodge.Operators.Distribution

/-!
# The block expression on chart distributions

For `st:fd110-1:rows`, postcomposition by each constant row matrix
acts on vector distributions. Applied to the two covariant derivatives
this extends the smooth expression, with no global assumption on its
coefficients.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sobolev Sobolev.VectorDistribution

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

def post (T : W →L[ℂ] W) : Space 2 ℂ W →ₗ[ℂ] Space 2 ℂ W where
  toFun u := by
    have hu : IsDistribution u.val := u.property
    refine ⟨fun φ => T (u.val φ), fun φ ψ => ?_,fun c φ => ?_,fun K hk => ?_⟩
    · rw [hu.add,map_add]
    · rw [hu.smul,map_smul]
    · obtain ⟨A,hA,k,hk'⟩ := hu.bound K hk
      refine ⟨‖T‖*A,mul_nonneg (norm_nonneg _) hA,k,fun φ hs => ?_⟩
      rw [mul_assoc]
      exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hk' φ hs) (norm_nonneg _))
  map_add' u v := Subtype.ext (funext fun φ => map_add T (u.val φ) (v.val φ))
  map_smul' c u := Subtype.ext (funext fun φ => map_smul T c (u.val φ))

theorem post_apply (T : W →L[ℂ] W) (u : Space 2 ℂ W) (φ : Test 2 ℂ) :
    (post T u).val φ = T (u.val φ) := rfl

variable [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]

theorem post_continuous [CompleteSpace W] (T : W →L[ℂ] W) {u : X → W} (hu : Continuous u) :
    post T (L1Loc.injection (L1Loc.ofFunction ℂ hu.locallyIntegrable)) =
    L1Loc.injection (L1Loc.ofFunction ℂ (T.continuous.comp hu).locallyIntegrable) := by
  refine Subtype.ext (funext fun φ => ?_)
  rw [post_apply,L1Loc.injection_ofFunction,L1Loc.injection_ofFunction]
  have hi := hu.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    (μ := volume) φ.continuous φ.hasCompactSupport
  rw [← T.integral_comp_comm hi]
  simp only [map_smul,Function.comp_apply]

namespace Block

variable [FiniteDimensional ℂ W] (D : Block W) (P : Plane)

def weakExpr : L1Loc 2 ℂ W →ₗ[ℂ] Space 2 ℂ W :=
  ∑ a, (post (D.row a)).comp (D.weakGrad P a)

theorem weakExpr_eq (u : L1Loc 2 ℂ W) :
    D.weakExpr P u = ∑ a, post (D.row a) (D.weakGrad P a u) := by
  simp only [weakExpr,LinearMap.sum_apply,LinearMap.comp_apply]

theorem weakExpr_smooth [CompleteSpace W] {u : X → W} (hu : ContDiff ℝ ∞ u) :
    D.weakExpr P (L1Loc.ofFunction ℂ hu.continuous.locallyIntegrable) =
    L1Loc.injection (L1Loc.ofFunction ℂ (D.expr_smooth P hu).continuous.locallyIntegrable) := by
  have hh (i : Fin 2) := ((contDiff_piLp 2).mp (D.grad_smooth P hu) i).continuous
  rw [D.weakExpr_eq,Fin.sum_univ_two,D.weakGrad_smooth P _ hu,D.weakGrad_smooth P _ hu,
    post_continuous _ (hh 0),post_continuous _ (hh 1),← map_add]
  apply congrArg L1Loc.injection
  apply L1Loc.ext
  refine (L1Loc.repr_add _ _).trans (EventuallyEq.trans ?_ (L1Loc.repr_ofFunction ℂ _).symm)
  refine ((L1Loc.repr_ofFunction ℂ _).add (L1Loc.repr_ofFunction ℂ _)).trans ?_
  exact Eventually.of_forall fun x => by
    simp only [Pi.add_apply,Function.comp_apply,expr,D.expand,Fin.sum_univ_two]

end Block
end Curvature.Optical.Massive
