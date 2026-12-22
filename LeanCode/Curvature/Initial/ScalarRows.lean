import Curvature.Initial.ScalarRows.Rings
import Curvature.Initial.ScalarRows.Matrix

/-!
# Row sums for the angular cap partition

Lemma 63.7, `st:scalar-assembly:row-sums`. The finite label type
can be any subset of the coarse labels. We specialize the estimate
both to one fixed coarse label and to the entire partition.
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

open Kernel (major)

variable {C Λ c₀ c₁ : ℝ} {hΛ : 1 ≤ Λ} {L : ℕ}

namespace Fine
variable (Q : Fine C (width hΛ))

theorem major_sum (ν : Sphere) (hL : 1 ≤ L) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) :
    ∑ i : Q.Z, major Λ (width hΛ).val L c₀ c₁ (dist ν i.val) ≤
      ((2:ℝ) * L + 1)^2 * c₀ + CK * c₁ := by
  set h := (width hΛ).val
  have he (d : ℝ) : major Λ h L c₀ c₁ d =
      (if d ≤ L * h then c₀ else 0) + (if L * h < d then c₁ * K₁ Λ d else 0) := by
    rcases le_or_gt d (L * h) with h₁ | h₂
    · simp [major,h₁,h₁.not_gt]
    · simp [major,h₂,h₂.not_ge]
  simp_rw [he,Finset.sum_add_distrib,← Finset.sum_filter]
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,mul_comm CK]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ h₀)
    (mul_le_mul_of_nonneg_left (Q.sum_separated ν hL) h₁)
  exact_mod_cast Q.nearby_count ν L

theorem single (hL : 1 ≤ L) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁)
    (x : Q.Z → ℝ) (E : Q.Z → Q.Z → ℂ)
    (hne : ∀ i j, dist i.val j.val ≤ L * (width hΛ).val → ‖E i j‖ ≤ c₀ * x i * x j)
    (hfar : ∀ i j, L * (width hΛ).val < dist i.val j.val →
      ‖E i j‖ ≤ c₁ * K₁ Λ (dist i.val j.val) * x i * x j) :
    ∑ i, ∑ j, ‖E i j‖ ≤ (((2:ℝ) * L + 1)^2 * c₀ + CK * c₁) * ∑ i, x i ^ 2 := by
  refine Kernel.matrix (fun i j => major Λ (width hΛ).val L c₀ c₁ (dist i.val j.val))
    (fun i j => Kernel.major_nonneg hΛ h₀ h₁ i.val j.val)
    (fun i j => by rw [dist_comm]) (fun i => Q.major_sum i.val hL h₀ h₁) x E ?_
  intro i j
  unfold major
  split
  · exact hne _ _ ‹_›
  · exact hfar _ _ (lt_of_not_ge ‹_›)

theorem rows {ι : Type*} [Fintype ι] (hL : 1 ≤ L) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁)
    (x : ι × ↥Q.Z → ℝ) (E : ι × ↥Q.Z → ι × ↥Q.Z → ℂ)
    (hne : ∀ i j, dist i.2.val j.2.val ≤ L * (width hΛ).val → ‖E i j‖ ≤ c₀ * x i * x j)
    (hfar : ∀ i j, L * (width hΛ).val < dist i.2.val j.2.val →
      ‖E i j‖ ≤ c₁ * K₁ Λ (dist i.2.val j.2.val) * x i * x j) :
    ∑ i, ∑ j, ‖E i j‖ ≤
      Fintype.card ι * (((2:ℝ) * L + 1)^2 * c₀ + CK * c₁) * ∑ i, x i ^ 2 := by
  refine Kernel.matrix (fun i j => major Λ (width hΛ).val L c₀ c₁ (dist i.2.val j.2.val))
    (fun i j => Kernel.major_nonneg hΛ h₀ h₁ i.2.val j.2.val)
    (fun i j => by rw [dist_comm]) ?_ x E ?_
  · intro i
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Q.major_sum i.2.val hL h₀ h₁) (by positivity)
  · intro i j
    unfold major
    split
    · exact hne _ _ ‹_›
    · exact hfar _ _ (lt_of_not_ge ‹_›)

end Fine

namespace Partitions
variable (P : Partitions)

theorem valid_one (hL : P.valid L) : 1 ≤ L := by
  have : 1 ≤ (L:ℝ) := by unfold valid at hL; linarith [P.constant]
  exact_mod_cast this

theorem rows (hΛ : 1 ≤ Λ) (hL : P.valid L) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁)
    (x : P.Label (width hΛ) → ℝ) (E : P.Label (width hΛ) → P.Label (width hΛ) → ℂ)
    (hne : ∀ i j, P.near (width hΛ) L i j → ‖E i j‖ ≤ c₀ * x i * x j)
    (hfar : ∀ i j, L * (width hΛ).val < P.separation (width hΛ) i j →
      ‖E i j‖ ≤ c₁ * K₁ Λ (P.separation (width hΛ) i j) * x i * x j) :
    ∑ i, ∑ j, ‖E i j‖ ≤
      (P.neighborCount L * c₀ + P.N * CK * c₁) * ∑ i, x i ^ 2 := by
  refine ((P.fine (width hΛ)).rows (P.valid_one hL) h₀ h₁ x E hne hfar).trans_eq ?_
  rw [Fintype.card_fin,neighborCount]
  push_cast
  ring

end Partitions

end Curvature.Initial.ScalarAssembly
