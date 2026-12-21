import Curvature.Terminal.InitialProducts.Sizes

/-!
# The cost of the factors left after choosing the L² input

For `st:initial-all:products`, the two sixth norms of a positive-weight
factor are controlled by one plus the intrinsic size at its weight.
All coefficients below are fixed by the given cover and low bound.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Terminal.InitialProducts

open Harmonic (X)
open Tensor.WeightedContractions (Factor)
open Sequence (ControlledCover)
open Sequence.InitialHierarchy (ricci_regular form_regular)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

universe u v
variable (D : MaximalData.{u}) {r S N B : ℝ} {κ : Type v} {p : κ → D.M}
    (h : ControlledCover.{u,0,0,v} D.metric r S N p)
    (hB : 0 ≤ B) (h₀ : D.P 0 ≤ ENNReal.ofReal B)

include h hB

theorem pointwise_aux {d w : ℕ} {Z : Tensor.Field X D.M 0 d}
    (hs : Tensor.RegularOn Initial.basis ∞ Z univ)
    (h₁ : D.metric.tensorLp b₀ 6 univ Z ≤
      ENNReal.ofReal (sixth r S N) * D.P w + ENNReal.ofReal (secondSixth r S N B))
    (h₂ : D.metric.tensorLp b₀ 6 univ
      (Tensor.covariantDerivative Initial.basis D.metric.toSmoothMetric Z) ≤
      ENNReal.ofReal (sixth r S N) * D.P w) (x : D.M) :
    ENNReal.ofReal (D.metric.tensorNorm (Z x)) ≤
      ENNReal.ofReal (pointConstant r S N B) * (1 + D.P w) := by
  let C := ENNReal.ofReal (sixth r S N + secondSixth r S N B)
  have he : ENNReal.ofReal (sixth r S N) * D.P w + ENNReal.ofReal (secondSixth r S N B) ≤
      C * (1 + D.P w) := by
    rw [add_comm,mul_add,mul_one]
    dsimp only [C]
    exact add_le_add (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sixth_nonneg D h)))
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
        (secondSixth_nonneg D h hB))) _)
  have ht := (h.tensor_pointwise hs x).trans
    (mul_le_mul_right (add_le_add (mul_le_mul_right (h₁.trans he) _)
      (mul_le_mul_right (h₂.trans (le_self_add.trans he)) _)) _)
  refine ht.trans ?_
  have hS := zero_le_one.trans h.sobolev
  have hr := h.scale.1
  rw [← add_mul,← mul_assoc,← mul_assoc]
  apply mul_le_mul_left
  dsimp only [C]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul hS,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)

include h₀ in
theorem pointwise (a : Factor) (x : D.M) :
    ENNReal.ofReal (magnitude D a x) ≤ ENNReal.ofReal (pointConstant r S N B) * (1 + D.P a.weight) := by
  cases a with
  | g =>
    rw [magnitude,if_pos rfl,ENNReal.ofReal_one]
    exact one_le_mul_of_one_le_of_one_le (ENNReal.one_le_ofReal.mpr (point_ge D h hB))
      le_self_add
  | k =>
    rw [magnitude,if_neg (by decide : Factor.k ≠ Factor.g)]
    refine pointwise_aux D h hB D.k_regular ((k_six D h hB h₀).trans le_add_self) ?_ x
    have hh := J_six D h (le_refl (0+1))
    rw [D.metric.covJets_succ D.k_regular.coarea 0,D.metric.covJets_zero] at hh
    exact hh
  | R j =>
    rw [magnitude,if_neg (by simp : Factor.R j ≠ Factor.g)]
    refine pointwise_aux D h hB (ricci_regular D.metric j)
      ((R_six D h (Nat.le_succ (j+1))).trans le_self_add) ?_ x
    rw [← D.metric.ricciJetTensor_succ Initial.basis]
    exact R_six D h (le_refl (j+2))
  | J j =>
    rw [magnitude,if_neg (by simp : Factor.J j ≠ Factor.g)]
    refine pointwise_aux D h hB (form_regular D.metric D.k_regular (j+1))
      ((J_six D h (Nat.le_succ (j+1))).trans le_self_add) ?_ x
    rw [← D.metric.covJets_succ D.k_regular.coarea]
    exact J_six D h (le_refl (j+2))

end Curvature.Terminal.InitialProducts
