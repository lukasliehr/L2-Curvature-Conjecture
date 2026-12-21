import Curvature.Wave.EnergyFamily.Basic
import Curvature.Wave.SobolevEnergy

/-!
# Coercivity on L² and on finite energy families

For `st:fd029-1:energy-family` and `st:a3-linear-wave:support-independent`,
integrate the pointwise quadratic bounds using the almost-everywhere
action of the operator field. The energy convention includes one half.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Wave

variable {d q : ℕ} {ι : Type*} {A : Coeff d q} {lam Λ : ℝ}

theorem multiply_lower (hl : ∀ x v, lam * ‖v‖^2 ≤ ⟪v,A x v⟫) (u : L d q) :
    lam * ‖u‖^2 ≤ ⟪multiply A u,u⟫ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def,← integral_const_mul]
  apply integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) u u).const_mul lam)
    (L2.integrable_inner _ _)
  filter_upwards [multiply_ae A u] with x hx
  rw [hx,real_inner_self_eq_norm_sq,real_inner_comm]
  exact hl x (u x)

theorem multiply_upper (hu : ∀ x v, ⟪v,A x v⟫ ≤ Λ * ‖v‖^2) (u : L d q) :
    ⟪multiply A u,u⟫ ≤ Λ * ‖u‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def,← integral_const_mul]
  apply integral_mono_ae (L2.integrable_inner _ _)
    ((L2.integrable_inner (𝕜 := ℝ) u u).const_mul Λ)
  filter_upwards [multiply_ae A u] with x hx
  rw [hx,real_inner_self_eq_norm_sq,real_inner_comm]
  exact hu x (u x)

theorem multiply_coercive
    (h : ∀ x v, lam * ‖v‖^2 ≤ ⟪v,A x v⟫ ∧ ⟪v,A x v⟫ ≤ Λ * ‖v‖^2) (u : L d q) :
    lam * ‖u‖^2 ≤ ⟪multiply A u,u⟫ ∧ ⟪multiply A u,u⟫ ≤ Λ * ‖u‖^2 :=
  ⟨multiply_lower (fun x v => (h x v).1) u,multiply_upper (fun x v => (h x v).2) u⟩

theorem multiply_pairing_le {b : ℝ} (hb : ‖A‖ ≤ b) (u : L d q) :
    |⟪multiply A u,u⟫| ≤ b * ‖u‖^2 := by
  rw [sq,← mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((multiply A).le_of_opNorm_le ((multiply_norm_le A).trans hb) _) (norm_nonneg _))

def familyEnergy (S : Finset ι) (a : ℝ → Coeff d q) (u : ι → ℝ → H d q 1) (t : ℝ) : ℝ :=
  ∑ i ∈ S, sliceEnergy a (u i) t

variable (S : Finset ι) {a : ℝ → Coeff d q} {u : ι → ℝ → H d q 1} {t : ℝ}

theorem family_energy_bounds
    (h : ∀ x v, lam * ‖v‖^2 ≤ ⟪v,a t x v⟫ ∧ ⟪v,a t x v⟫ ≤ Λ * ‖v‖^2) :
    lam * familyNorm S (fun i => value (u i t)) ^ 2 ≤ 2 * familyEnergy S a u t ∧
      2 * familyEnergy S a u t ≤ Λ * familyNorm S (fun i => value (u i t)) ^ 2 := by
  rw [familyEnergy,familyNorm_sq,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  have he (i : ι) : 2 * sliceEnergy a (u i) t =
      ⟪multiply (a t) (value (u i t)),value (u i t)⟫ := by
    rw [sliceEnergy,← mul_assoc]
    norm_num
  simp only [he]
  exact ⟨Finset.sum_le_sum fun i _ => (multiply_coercive h (value (u i t))).1,
    Finset.sum_le_sum fun i _ => (multiply_coercive h (value (u i t))).2⟩

theorem family_energy_derivative {T : ℝ} (hT : 0 < T)
    {r : ι → ℝ → ℝ}
    (h : ∀ i ∈ S, ContDiffOn ℝ 1 (sliceEnergy a (u i)) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (sliceEnergy a (u i)) (r i t) (Icc 0 T) t) :
    ContinuousOn (fun t => ∑ i ∈ S, r i t) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (familyEnergy S a u) (∑ i ∈ S, r i t) (Icc 0 T) t := by
  refine ⟨continuousOn_finsetSum S fun i hi => ?_,
    fun t ht => HasDerivWithinAt.fun_sum fun i hi => (h i hi).2 t ht⟩
  have hc := (h i hi).1.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  exact hc.congr fun t ht => ((h i hi).2 t ht).derivWithin (uniqueDiffOn_Icc hT t ht) |>.symm

end Curvature.Wave
