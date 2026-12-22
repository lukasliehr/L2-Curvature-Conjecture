import Curvature.Optical.Negative.Bianchi.Bounds.Spatial

/-!
# Four undifferentiated terms of the null Bianchi equation

For `st:mainresultpres:retained-null:bianchi` keep the curvature
factors separate through the estimates. The coefficient of β is
twice the norm of the incoming shear.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Bianchi.Frame

open NormalFoliation
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    {f : Negative a O} {o : f.Oriented} {p : I × M} (F : Frame f o p)

theorem column_zetaBar :
    F.column f.zetaBar = -(F.column f.kappa - F.column f.v) := by
  apply PiLp.ext
  intro i
  simp only [column,comp,Negative.zetaBar,Negative.kappaBar,Pi.neg_apply,Pi.sub_apply,
    map_neg,map_sub,LinearMap.neg_apply,LinearMap.sub_apply]
  rfl

theorem column_error :
    F.column (f.bianchiError o) =
      (f.d p - f.tau p) • F.column f.betaBar +
      (2 : ℝ) • F.column (f.screen.dot f.chiBarHat f.beta) -
      (3 * f.rho p) • F.column f.zetaBar +
      (3 * f.sigmaField o p) • F.column (f.star o f.zetaBar) := by
  apply PiLp.ext
  intro i
  simp only [column,comp,Negative.bianchiError,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    Pi.smul_apply',map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply]
  rfl

include F

theorem k_bounds : |f.delta p| ≤ f.kNorm p ∧
    f.screenNorm f.kappa p ≤ f.kNorm p ∧ f.screenNorm f.kP p ≤ f.kNorm p := by
  refine ⟨le_of_sq_le_sq ?_ (f.kNorm_nonneg p),le_of_sq_le_sq ?_ (f.kNorm_nonneg p),
    le_of_sq_le_sq ?_ (f.kNorm_nonneg p)⟩
  all_goals
    simp only [sq_abs,F.kNorm_sq]
    nlinarith only [sq_nonneg (f.delta p),sq_nonneg (f.screenNorm f.kappa p),
      sq_nonneg (f.screenNorm f.kP p)]

theorem a_bounds : |f.q p| ≤ f.aNorm p ∧ f.screenNorm f.v p ≤ f.aNorm p := by
  refine ⟨le_of_sq_le_sq ?_ (f.aNorm_nonneg p),le_of_sq_le_sq ?_ (f.aNorm_nonneg p)⟩
  · rw [sq_abs,F.aNorm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [F.aNorm_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem norm_d : |f.d p| ≤ f.kNorm p + f.aNorm p := by
  rw [f.d_eq]
  exact (abs_sub _ _).trans (add_le_add F.k_bounds.1 F.a_bounds.1)

theorem norm_zetaBar : f.screenNorm f.zetaBar p ≤ f.kNorm p + f.aNorm p := by
  rw [← F.norm_column,F.column_zetaBar,norm_neg]
  refine (norm_sub_le _ _).trans ?_
  rw [F.norm_column,F.norm_column]
  exact add_le_add F.k_bounds.2.1 F.a_bounds.2

theorem norm_shear : f.screenNorm f.chiBarHat p ≤ f.screenNorm f.chi p + 2 * f.kNorm p :=
  (F.norm_traceFree f.chiBar).trans (F.norm_chiBar.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left F.k_bounds.2.2 (by norm_num))))

theorem norm_error :
    f.screenNorm (f.bianchiError o) p ≤
      |f.d p - f.tau p| * f.screenNorm f.betaBar p +
      2 * (f.screenNorm f.chiBarHat p * f.screenNorm f.beta p) +
      (3 * |f.rho p|) * f.screenNorm f.zetaBar p +
      (3 * |f.sigmaField o p|) * f.screenNorm f.zetaBar p := by
  rw [← F.norm_column,F.column_error]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
  simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by norm_num : (0:ℝ) < 3),F.norm_column,F.norm_star]
  exact add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (F.norm_dot _ _) (by norm_num))) le_rfl) le_rfl

end Curvature.Optical.Bianchi.Frame
