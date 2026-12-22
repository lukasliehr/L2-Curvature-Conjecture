import Curvature.Optical.Massive.Graph.Perturbation.Rows

/-!
# The two massive perturbation estimates

Part of `st:fd110-1:graph`. The bound is fixed before the choice of
slice and works for both orders. The zeroth-order contribution acts
into L² even at the half-order endpoint. Both estimates identify the
actual distributional operators on all inputs.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Graph.Perturbation

open Sharp (Cutoff)
open Sobolev Sobolev.VectorDistribution

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {C₀ : ℝ}

omit [FiniteDimensional ℂ W] in
theorem matrix_post (A : W →L[ℂ] W) {a : ℝ} (u : Hs a 2 W) :
    complexInjection a (Flat.matrix a A u) = post A (complexInjection a u) :=
  Subtype.ext (funext fun φ => Flat.matrix_test A u φ)

private theorem canonical (C : Cutoff) (D : Block W) (hc : 1 ≤ C₀) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {h η : ℝ} (P : Small C₀ h η) {a : ℝ} (ha : a = 0 ∨ a = -(1/2)),
      Inputs D P K ha := by
  let B := rowCost C₀ D
  let R := ‖D.row 0‖ + ‖D.row 1‖
  have hB : 0 < B := rowCost_pos D hc
  have hR : 0 ≤ R := add_nonneg (norm_nonneg _) (norm_nonneg _)
  let K := 1 + (2 + R) * B
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K, hK, ?_⟩
  intro h η P a ha
  choose T hT he using row P D C ha
  have hv := nonneg P
  constructor
  · let Q (i : Fin 2) := Flat.matrix a (D.row i) ∘L T i
    have hQ (i : Fin 2) : ‖Q i‖ ≤ ‖D.row i‖ * (B * (h+η)) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      refine (Flat.matrix_bound _ _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((T i).le_of_opNorm_le (hT i) u) (norm_nonneg _)
    refine ⟨∑ i, Q i, ?_, fun u => ?_⟩
    · rw [Fin.sum_univ_two]
      refine (norm_add_le _ _).trans ((add_le_add (hQ 0) (hQ 1)).trans ?_)
      rw [← add_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (show R * B ≤ K by unfold K; nlinarith) hv
    simp only [Q, sum_apply, ContinuousLinearMap.comp_apply, map_sum,
      matrix_post, he, map_sub, Finset.sum_sub_distrib, Block.weakExpr_eq]
  · intro i
    have hh : h + η ≤ 2 := by linarith only [P.bounds.ray.2, P.bounds.size.2]
    have hd : ‖Flat.derivative (W := W) a i‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u =>
        (Flat.derivative_bound a i u).trans_eq (one_mul _).symm
    refine ⟨T i + Flat.derivative a i, ?_, fun u => ?_⟩
    · refine (norm_add_le _ _).trans ((add_le_add (hT i) hd).trans ?_)
      change B * (h+η) + 1 ≤ 1 + (2+R)*B
      nlinarith
    rw [add_apply, map_add, he, derivative_dist ha, sub_add_cancel]

theorem estimate [r : NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
    (C : Cutoff) (D : Block W) (hc : 1 ≤ C₀) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {h η : ℝ} (P : Small C₀ h η) {a : ℝ} (ha : a = 0 ∨ a = -(1/2)),
      Inputs D P K ha := by
  have hr : NormedSpace.restrictScalars ℝ ℂ W = r := NormedSpace.restrictScalars_eq ℝ ℂ
  subst r
  exact canonical C D hc

end Curvature.Optical.Massive.Graph.Perturbation
