import Curvature.Initial.ScalarRows.Kernel

/-!
# Symmetric finite matrix estimate

The angular majorant in `st:scalar-assembly:row-sums` is symmetric.
Its scalar row bound controls the sum of the moduli of all entries,
including the case of no indices or zero coefficients.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D Bounded)
open Inversion (Seed Sign)
open Parabolic.Graph (Field)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


namespace Kernel

def major (Λ h : ℝ) (L : ℕ) (c₀ c₁ d : ℝ) : ℝ :=
  if d ≤ L * h then c₀ else c₁ * K₁ Λ d

theorem major_nonneg {Λ c₀ c₁ : ℝ} (hΛ : 1 ≤ Λ) {h : ℝ} {L : ℕ}
    (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (ν w : Sphere) :
    0 ≤ major Λ h L c₀ c₁ (dist ν w) := by
  unfold major
  split
  · exact h₀
  exact mul_nonneg h₁ (nonneg hΛ dist_nonneg)

theorem matrix {ι : Type*} [Fintype ι] (k : ι → ι → ℝ) (hk : ∀ i j, 0 ≤ k i j)
    (hs : ∀ i j, k i j = k j i) {C : ℝ} (hr : ∀ i, ∑ j, k i j ≤ C)
    (x : ι → ℝ) (E : ι → ι → ℂ) (he : ∀ i j, ‖E i j‖ ≤ k i j * x i * x j) :
    ∑ i, ∑ j, ‖E i j‖ ≤ C * ∑ i, x i ^ 2 := by
  have hh (i j : ι) : ‖E i j‖ ≤ (k i j * x i ^ 2 + k i j * x j ^ 2) / 2 := by
    refine (he i j).trans ?_
    linarith [mul_nonneg (hk i j) (sq_nonneg (x i - x j))]
  have hl : ∑ i, ∑ j, k i j * x i ^ 2 ≤ C * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
  have ht : ∑ i, ∑ j, k i j * x j ^ 2 = ∑ i, ∑ j, k i j * x i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => congrArg (· * x i ^ 2) (hs j i)
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hh i j).trans ?_
  simp_rw [← Finset.sum_div,Finset.sum_add_distrib]
  rw [ht]
  linarith

end Kernel

end Curvature.Initial.ScalarAssembly
