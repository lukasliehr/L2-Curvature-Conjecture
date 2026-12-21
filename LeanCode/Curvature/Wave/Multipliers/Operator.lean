import Curvature.Wave.Multipliers.Expansion

/-!
# Multiplication as a bounded bilinear map

For `st:a3-linear-wave:multipliers`, the weak product formula and the
real integer-order norm comparison give the constant Pₘ. The input field
is any smooth field with bounded derivatives through order m.
-/

open Filter MeasureTheory Set
open scoped ContDiff
noncomputable section

namespace Curvature.Wave.Multipliers
open Sobolev Mixed

variable {d m q : ℕ}

private theorem product_exists (A : Field d m q) (u : H d q m) :
    ∃ w : H d q m, physical m w = productL A u ∧ ‖w‖ ≤ P d m * ‖A‖ * ‖u‖ := by
  let b (α : MultiIndex d) := (4 : ℝ) ^ (∑ i, α i) * (‖A‖ * ‖u‖)^2
  have hb (α) (ha : α ∈ indices d m) :
      ∃ v : Wave.L d q, HasWeakPartial ⊤ α (productL A u) v ∧ ‖v‖^2 ≤ b α := by
    refine ⟨expansion A α u, product_weak A ha u,
      (pow_le_pow_left₀ (norm_nonneg _) (expansion_bound A α u) 2).trans_eq ?_⟩
    rw [mul_pow, ← pow_mul, mul_comm (∑ i, α i) 2, pow_mul]
    rw [show (2 : ℝ)^2 = 4 by norm_num]
  obtain ⟨w,hw,hn⟩ := lift_partials hb
  refine ⟨w,hw,le_of_sq_le_sq (hn.trans_eq ?_)
    (mul_nonneg (mul_nonneg (P_nonneg d m) (norm_nonneg A)) (norm_nonneg u))⟩
  unfold b P
  rw [← Finset.sum_mul, mul_pow, mul_pow, mul_pow, mul_pow, D_sq, L_sq]
  ring

private def product (A : Field d m q) (u : H d q m) : H d q m :=
  (product_exists A u).choose

private theorem product_physical (A : Field d m q) (u : H d q m) :
    physical m (product A u) = productL A u :=
  (product_exists A u).choose_spec.1

private theorem coefficient_add (A B : Field d m q) :
    coefficient (A+B) 0 = coefficient A 0 + coefficient B 0 := by
  apply BoundedContinuousFunction.ext
  intro x
  rw [coefficient_zero, smoothBounded.field_add]
  exact congrArg₂ (· + ·) (coefficient_zero A x).symm (coefficient_zero B x).symm

private theorem coefficient_smul (c : ℝ) (A : Field d m q) :
    coefficient (c • A) 0 = c • coefficient A 0 := by
  apply BoundedContinuousFunction.ext
  intro x
  rw [coefficient_zero, smoothBounded.field_smul]
  exact congrArg (c • ·) (coefficient_zero A x).symm

/-- Bounded bilinear multiplication, using the inherited smooth Cᵐ norm
on the coefficient field and the Fourier norm on the Sobolev class. -/
def mulH (m : ℕ) {d q : ℕ} : Field d m q →L[ℝ] H d q m →L[ℝ] H d q m := by
  let F : Field d m q →ₗ[ℝ] H d q m →ₗ[ℝ] H d q m :=
    { toFun := fun A =>
        { toFun := product A
          map_add' := by
            intro u v
            apply Hs.realPhysical_injective (Nat.cast_nonneg m)
            change physical m (product A (u+v)) = physical m (product A u + product A v)
            rw [map_add, product_physical, product_physical, product_physical, map_add]
          map_smul' := by
            intro c u
            apply Hs.realPhysical_injective (Nat.cast_nonneg m)
            change physical m (product A (c • u)) = physical m (c • product A u)
            rw [map_smul, product_physical, product_physical, map_smul] }
      map_add' := by
        intro A B
        apply LinearMap.ext
        intro u
        apply Hs.realPhysical_injective (Nat.cast_nonneg m)
        change physical m (product (A+B) u) = physical m (product A u + product B u)
        rw [map_add, product_physical, product_physical, product_physical]
        simp only [productL, ContinuousLinearMap.comp_apply, coefficient_add, map_add, add_apply]
      map_smul' := by
        intro c A
        apply LinearMap.ext
        intro u
        apply Hs.realPhysical_injective (Nat.cast_nonneg m)
        change physical m (product (c • A) u) = physical m (c • product A u)
        rw [map_smul, product_physical, product_physical]
        simp only [productL, ContinuousLinearMap.comp_apply, coefficient_smul, map_smul, smul_apply] }
  exact LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ) (E := Field d m q)
    (F := H d q m) (G := H d q m) F (P d m) fun A u => (product_exists A u).choose_spec.2

theorem mulH_bound (A : Field d m q) (u : H d q m) :
    ‖mulH m A u‖ ≤ P d m * ‖A‖ * ‖u‖ := (product_exists A u).choose_spec.2

theorem mulH_physical (A : Field d m q) (u : H d q m) :
    physical m (mulH m A u) = multiply (coefficient A 0) (physical m u) :=
  product_physical A u

theorem mulH_ae (A : Field d m q) (u : H d q m) :
    (physical m (mulH m A u) : Eucl d → Eucl q) =ᵐ[volume]
      (fun x => smoothBounded.field A x (physical m u x)) := by
  rw [show physical m (mulH m A u) = productL A u from product_physical A u]
  exact productL_ae A u

theorem mulH_partial (A : Field d m q) {α : MultiIndex d} (ha : α ∈ indices d m)
    (u : H d q m) : partialSlot m α (mulH m A u) = expansion A α u := by
  have h := partialSlot_weak ha (mulH m A u)
  rw [show physical m (mulH m A u) = productL A u from product_physical A u] at h
  apply Lp.ext
  simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
    h.unique (product_weak A ha u)

theorem product_rule (A : Field d m q) {α : MultiIndex d} (ha : α ∈ indices d m)
    (u : H d q m) :
    partialSlot m α (mulH m A u) = ∑ β ∈ subindices α, (binomial α β : ℝ) •
      multiply (coefficient A β) (partialSlot m (α-β) u) :=
  (mulH_partial A ha u).trans (expansion_apply A α u)

end Curvature.Wave.Multipliers
