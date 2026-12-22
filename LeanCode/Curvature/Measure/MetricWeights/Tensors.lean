import Curvature.Measure.MetricWeights.Cartesian
import Curvature.Weighted.Elliptic.Comparison.Basis

/-!
# Cartesian and metric lengths of finite tensor families

For `st:fd039-1:metric-weights` the family index is separate from all
tensor slots. Neither this index nor the slot lists need be nonempty.
Both lengths use the ordinary Borel structure on the Cartesian labels.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal Manifold Real
noncomputable section

namespace Curvature.MetricWeights

local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "I" => 𝓘(ℝ,X)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {ι : Type*} {r s : ℕ} {g : BilinearField I X} {Q : ℝ}

/-- Borel measurability on the finite-dimensional tensor space, tested
on the full list of Cartesian components. -/
def Borel (U : X → ι → Tensor X r s) : Prop :=
  ∀ i k, Measurable fun x => Tensor.components (b₃).toBasis r s (U x i) k

variable [Fintype ι] (hg : IsRiemannian I g)

def cartesian (U : ι → Tensor X r s) : ℝ :=
  √(∑ i, ‖WithLp.toLp 2 (Tensor.components (b₃).toBasis r s (U i))‖^2)

def length (x : X) (U : ι → Tensor X r s) : ℝ :=
  √(∑ i, hg.tensorNorm (p := x) (U i)^2)

theorem measurable_cartesian {U : X → ι → Tensor X r s} (hu : Borel U) :
    Measurable (fun x => cartesian (U x)) := by
  simp only [cartesian, EuclideanSpace.real_norm_sq_eq]
  exact Measurable.sqrt (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun k _ => (hu i k).pow_const _)

private def lower (x : X) : X ≃ₗ[ℝ] Dual ℝ X := hg.flat x

private theorem tensor_sq (x : X) (T : Tensor X r s) :
    hg.tensorNorm (p := x) T ^ 2 = Tensor.metricPair (lower hg x) r s T T :=
  Bochner.tensorNorm_sq hg (p := x) T

theorem measurable_length {U : X → ι → Tensor X r s} (hu : Borel U) :
    Measurable (fun x => length hg x (U x)) := by
  have he (x : X) (i : ι) :=
    Tensor.metricPair_components (b₃).toBasis (lower hg x) (hg.symm x) (U x i) (U x i)
  have hm (x : X) : (Matrix.of fun i j =>
      lower hg x ((b₃).toBasis i) ((b₃).toBasis j)) = matrix g x := by
    ext i j
    rw [matrix, Chart.gram_apply]
    rfl
  simp only [length, tensor_sq, he, hm]
  refine Measurable.sqrt (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun k _ => Finset.measurable_fun_sum _ fun l _ =>
    ((hu i k).mul (hu i l)).mul ?_)
  exact (Finset.measurable_fun_prod _ fun a _ =>
    (matrix_continuous hg (k.1 a) (l.1 a)).measurable).mul
      (Finset.measurable_fun_prod _ fun a _ =>
        (inverse_continuous hg (k.2 a) (l.2 a)).measurable)

theorem pointwise_sq (hQ : 1 ≤ Q) (h : Comparable g Q) (x : X)
    (U : ι → Tensor X r s) :
    Q⁻¹ ^ (r+s) * cartesian U ^ 2 ≤ length hg x U ^ 2 ∧
    length hg x U ^ 2 ≤ Q ^ (r+s) * cartesian U ^ 2 := by
  have hp := zero_lt_one.trans_le hQ
  have hc (i : ι) := Weighted.Elliptic.Comparison.compare_sq (L := lower hg x)
    (LinearEquiv.refl ℝ X) (hg.symm x) (inv_pos.mpr hp)
    ((inv_le_one_of_one_le₀ hQ).trans hQ) (h x) (U i)
  simp only [inv_inv] at hc
  rw [length, cartesian, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    pow_add, pow_add, Finset.mul_sum, Finset.mul_sum]
  simp only [tensor_sq]
  exact ⟨Finset.sum_le_sum fun i _ => (hc i).1, Finset.sum_le_sum fun i _ => (hc i).2⟩

theorem pointwise (hQ : 1 ≤ Q) (h : Comparable g Q) (x : X) (U : ι → Tensor X r s) :
    Q ^ (-((↑(r+s) : ℝ)/2)) * cartesian U ≤ length hg x U ∧
    length hg x U ≤ Q ^ ((↑(r+s) : ℝ)/2) * cartesian U := by
  have hp := zero_lt_one.trans_le hQ
  have hn : 0 ≤ cartesian U := Real.sqrt_nonneg _
  obtain ⟨hl,hu⟩ := pointwise_sq hg hQ h x U
  rw [Real.rpow_neg hp.le, Real.rpow_div_two_eq_sqrt _ hp.le, Real.rpow_natCast]
  constructor
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow, inv_pow, pow_right_comm, Real.sq_sqrt hp.le, ← inv_pow]
    exact hl
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, pow_right_comm, Real.sq_sqrt hp.le]
    exact hu

theorem scalar (hQ : 1 ≤ Q) (h : Comparable g Q) (x : X) (U : ι → Tensor X 0 0) :
    length hg x U = cartesian U := by
  have hh := pointwise hg hQ h x U
  simp at hh
  exact hh.2.antisymm hh.1

end Curvature.MetricWeights
