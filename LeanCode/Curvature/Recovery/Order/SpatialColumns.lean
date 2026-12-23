import Curvature.Recovery.Order.SpatialRows

/-!
# The columns `L³` and `L⁶` of the spatial table

For `st:fd175-1:spatial-norms`. Two consecutive jets in `L²` bound the lower one in `L⁶` and by
interpolation in `L³`. The remainder `E₀`, the second fundamental form, the acceleration and the
rotation are fixed linear images of `A`, `dB` and `A₀`. At the highest order the norm in `L³`
contains the square root of the highest norm in `L²`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery

open Connection (Setting)

/-! ### Fixed linear maps -/

section Maps

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t)

/-- The second fundamental form as a projection of `A`. -/
def secondMap : (Fin 3 × Fin 4 × Fin 4 → ℝ) →ₗ[ℝ] Fin 3 × Fin 3 → ℝ :=
  -LinearMap.funLeft ℝ ℝ fun a : Fin 3 × Fin 3 => (a.1,(0 : Fin 4),a.2.succ)

/-- The acceleration as a projection of `A₀`. -/
def accelerationMap : (Unit × Fin 4 × Fin 4 → ℝ) →ₗ[ℝ] Fin 3 → ℝ :=
  LinearMap.funLeft ℝ ℝ fun i : Fin 3 => ((),(0 : Fin 4),i.succ)

/-- The rotation as a projection of `A₀`. -/
def rotationMap : (Unit × Fin 4 × Fin 4 → ℝ) →ₗ[ℝ] Fin 3 × Fin 3 → ℝ :=
  LinearMap.funLeft ℝ ℝ fun a : Fin 3 × Fin 3 => ((),a.1.succ,a.2.succ)

theorem second_projection : secondField C = fun p => secondMap (spatialField C p) :=
  funext fun p => funext fun a => (FramedSlab.boost_signs C p a.1 a.2).2.1

theorem acceleration_projection :
    accelerationField C = fun p => accelerationMap (temporalField C p) :=
  funext fun p => funext fun i => (FramedSlab.boost_signs C p i 0).1

theorem rotation_projection : rotationField C = fun p => rotationMap (temporalField C p) := rfl

/-- The numerical curl as a map of the gradient. -/
def curlMap {κ : Type*} : (Fin 3 × Fin 3 × κ → ℝ) →ₗ[ℝ] Fin 3 × κ → ℝ where
  toFun v a := ∑ m, ∑ l, WeylArray.epsilon a.1 m l * v (m,l,a.2)
  map_add' v w := funext fun a => by
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c v := funext fun a => by
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring

theorem curl_projection {κ : Type*} (Y : M → Fin 3 × κ → ℝ) :
    curl C Y = fun p => curlMap (grad C Y p) := rfl

/-- The map `(v,w) ↦ v - curl w` for `E₀`. -/
def errorMap : ((Fin 3 × Fin 4 × Fin 4) ⊕ (Fin 3 × Fin 3 × Fin 4 × Fin 4) → ℝ) →ₗ[ℝ]
    Fin 3 × Fin 4 × Fin 4 → ℝ :=
  LinearMap.funLeft ℝ ℝ Sum.inl - curlMap ∘ₗ LinearMap.funLeft ℝ ℝ Sum.inr

theorem error_projection (B : Fin 3 → M → Connection.Mat) : curlError C B =
    fun p => errorMap (joined (spatialField C) (grad C (matrices B)) p) := rfl

end Maps

namespace SpatialLeaf

open Optical.FixedFace (Dominated)

variable {Λ : SpatialConstants} {m : ℕ}

theorem finite_row {f : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞} {i : ℕ} (h : f ≲ fun x => x.Q i)
    (x : SpatialLeaf Λ m) : f x < ⊤ := h.lt_top (x.Q_lt_top i)

/-- Two consecutive jets in `L²` give the norms of the lower one in `L⁶` and in `L³`. -/
theorem upgrade {κ : Type*} [Fintype κ] {U : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ → ℝ}
    (hU : ∀ x, SmoothArray x.I (U x)) {j i k : ℕ} (hik : i ≤ k)
    (h₀ : (fun x : SpatialLeaf Λ m => x.jets 2 j (U x)) ≲ fun x => x.Q i)
    (h₁ : (fun x : SpatialLeaf Λ m => x.jets 2 (j + 1) (U x)) ≲ fun x => x.Q k) :
    ((fun x : SpatialLeaf Λ m => x.jets 6 j (U x)) ≲ fun x => x.Q k) ∧
      (fun x : SpatialLeaf Λ m => x.jets 3 j (U x)) ≲ fun x => x.Q k := by
  have h₆ := (six_le hU (finite_row h₀) (finite_row h₁)).trans h₁
  exact ⟨h₆,three_row hU (h₀.trans (Q_row hik)) h₆⟩

variable {j : ℕ}

/-! ### `A` and `dB` -/

theorem A_two' (hj : j ≤ m) :
    (fun x : SpatialLeaf Λ m => x.jets 2 j x.A) ≲ fun x => x.Q (j - 1) := by
  cases j with
  | zero => exact .le_of (fun x => (x.jets_zero 2 x.A).le) ((A_low (by simp)).trans (eta_row _))
  | succ i => exact A_two (by omega)

theorem B_two' (hj : j ≤ m) :
    (fun x : SpatialLeaf Λ m => x.jets 2 (j + 1) x.B') ≲ fun x => x.Q (j - 1) := by
  cases j with
  | zero => exact (dB_low (by simp)).trans (eta_row _)
  | succ i => exact B_two (by omega)

theorem A_six (hj : j ≤ m) :
    (fun x : SpatialLeaf Λ m => x.jets 6 j x.A) ≲ fun x => x.Q j :=
  (upgrade (fun x => x.smooth_A) (Nat.sub_le _ _) (A_two' hj) (A_two hj)).1

theorem A_three (hj : j ≤ m) :
    (fun x : SpatialLeaf Λ m => x.jets 3 j x.A) ≲ fun x => x.Q j :=
  (upgrade (fun x => x.smooth_A) (Nat.sub_le _ _) (A_two' hj) (A_two hj)).2

theorem B_six (hj : j ≤ m) :
    (fun x : SpatialLeaf Λ m => x.jets 6 (j + 1) x.B') ≲ fun x => x.Q j :=
  (upgrade (fun x => x.smooth_B') (Nat.sub_le _ _) (B_two' hj) (B_two hj)).1

theorem B_three (hj : j ≤ m) :
    (fun x : SpatialLeaf Λ m => x.jets 3 (j + 1) x.B') ≲ fun x => x.Q j :=
  (upgrade (fun x => x.smooth_B') (Nat.sub_le _ _) (B_two' hj) (B_two hj)).2

/-! ### `𝐑`, `TA` and `dE₀` -/

theorem R_six (hj : j < m) :
    (fun x : SpatialLeaf Λ m => x.jets 6 j x.R) ≲ fun x => x.Q (j + 1) :=
  (upgrade (fun x => x.smooth_R) (Nat.le_succ _) (R_two hj.le) (R_two hj)).1

theorem R_three (hj : j < m) :
    (fun x : SpatialLeaf Λ m => x.jets 3 j x.R) ≲ fun x => x.Q (j + 1) :=
  (upgrade (fun x => x.smooth_R) (Nat.le_succ _) (R_two hj.le) (R_two hj)).2

theorem TA_six (hj : j < m) :
    (fun x : SpatialLeaf Λ m => x.jets 6 j x.TA) ≲ fun x => x.Q (j + 1) :=
  (upgrade (fun x => x.smooth_TA) (Nat.le_succ _) (TA_two hj.le) (TA_two hj)).1

theorem TA_three (hj : j < m) :
    (fun x : SpatialLeaf Λ m => x.jets 3 j x.TA) ≲ fun x => x.Q (j + 1) :=
  (upgrade (fun x => x.smooth_TA) (Nat.le_succ _) (TA_two hj.le) (TA_two hj)).2

/-- A bound for `A` and `dB` gives the bound for `E₀`. -/
theorem E₀_row {p : ℝ≥0∞} (hp : 1 ≤ p) {G : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞}
    (hA : (fun x : SpatialLeaf Λ m => x.jets p j x.A) ≲ G)
    (hB : (fun x : SpatialLeaf Λ m => x.jets p (j + 1) x.B') ≲ G) :
    (fun x : SpatialLeaf Λ m => x.jets p j x.E₀) ≲ G :=
  (linear_row (U := fun x : SpatialLeaf Λ m => joined x.A (grad x.C x.B'))
    (fun x => x.smooth_A.joined x.smooth_B'.grad) errorMap p j).trans
      (joined_row (fun x => x.smooth_A) (fun x => x.smooth_B'.grad) hp hA
        (.le_of (fun x => (x.jets_grad p j x.B').le) hB))

theorem E₀_two (hj : j ≤ m) :
    (fun x : SpatialLeaf Λ m => x.jets 2 (j + 1) x.E₀) ≲ fun x => x.Q j :=
  E₀_row (by norm_num) (A_two hj) (B_two hj)

theorem E₀_six (hj : j < m) :
    (fun x : SpatialLeaf Λ m => x.jets 6 (j + 1) x.E₀) ≲ fun x => x.Q (j + 1) :=
  (upgrade (fun x => x.smooth_E₀) (Nat.le_succ _) (E₀_two hj.le) (E₀_two hj)).1

theorem E₀_three (hj : j < m) :
    (fun x : SpatialLeaf Λ m => x.jets 3 (j + 1) x.E₀) ≲ fun x => x.Q (j + 1) :=
  (upgrade (fun x => x.smooth_E₀) (Nat.le_succ _) (E₀_two hj.le) (E₀_two hj)).2

/-! ### `TB` -/

theorem TB_two' (h₁ : 1 ≤ j) (hj : j ≤ m) :
    (fun x : SpatialLeaf Λ m => x.jets 2 j x.TB) ≲ fun x => x.Q (j - 1) := by
  cases j with
  | zero => omega
  | succ i => exact TB_two (by omega)

theorem TB_three (h₁ : 1 ≤ j) (hj : j ≤ m) :
    (fun x : SpatialLeaf Λ m => x.jets 3 j x.TB) ≲ fun x => x.Q j :=
  (upgrade (fun x => x.smooth_TB) (Nat.sub_le _ _) (TB_two' h₁ hj) (TB_two hj)).2

theorem TB_six (hj : j ≤ m) :
    (fun x : SpatialLeaf Λ m => x.jets 6 j x.TB) ≲ fun x => x.Q j := by
  rcases Nat.eq_zero_or_pos j with rfl | h₁
  · exact .le_of (fun x => (x.jets_zero 6 x.TB).le) (TB_low.trans (eta_row _))
  · exact (upgrade (fun x => x.smooth_TB) (Nat.sub_le _ _) (TB_two' h₁ hj) (TB_two hj)).1

/-! ### `A₀` and its projections -/

theorem A₀_two (hj : j < m) :
    (fun x : SpatialLeaf Λ m => x.jets 2 (j + 1) x.A₀) ≲ fun x => x.Q j := A₀_base hj (by simp)

theorem A₀_three (hj : j < m) :
    (fun x : SpatialLeaf Λ m => x.jets 3 (j + 1) x.A₀) ≲ fun x => x.Q j := A₀_base hj (by simp)

theorem A₀_six (hj : j < m) :
    (fun x : SpatialLeaf Λ m => x.jets 6 j x.A₀) ≲ fun x => x.Q j := by
  cases j with
  | zero => exact .le_of (fun x => (x.jets_zero 6 x.A₀).le) ((A₀_low (by simp)).trans (eta_row _))
  | succ i => exact (upgrade (fun x => x.smooth_A₀) (Nat.le_succ i) (A₀_two (by omega))
      (A₀_two hj)).1

theorem k_row (p : ℝ≥0∞) (j : ℕ) :
    (fun x : SpatialLeaf Λ m => x.jets p j x.k) ≲ fun x => x.jets p j x.A :=
  .le_of (fun x => (congrArg (x.jets p j) (second_projection x.C)).le)
    (linear_row (U := fun x : SpatialLeaf Λ m => x.A) (fun x => x.smooth_A) secondMap p j)

theorem a_row (p : ℝ≥0∞) (j : ℕ) :
    (fun x : SpatialLeaf Λ m => x.jets p j x.a) ≲ fun x => x.jets p j x.A₀ :=
  .le_of (fun x => (congrArg (x.jets p j) (acceleration_projection x.C)).le)
    (linear_row (U := fun x : SpatialLeaf Λ m => x.A₀) (fun x => x.smooth_A₀) accelerationMap p j)

theorem q_row (p : ℝ≥0∞) (j : ℕ) :
    (fun x : SpatialLeaf Λ m => x.jets p j x.q) ≲ fun x => x.jets p j x.A₀ :=
  linear_row (U := fun x : SpatialLeaf Λ m => x.A₀) (fun x => x.smooth_A₀) rotationMap p j

end SpatialLeaf

end Curvature.Recovery
