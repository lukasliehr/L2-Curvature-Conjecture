import Curvature.Recovery.Remainder.Source

/-!
# The time derivative of the curl remainder on one leaf

Lemma `st:fd175-2:w-hessian`. The formula `w ∈ Z + XH` bounds `d^jw` in `L²` for `j ≤ m`, so that
`u = d^(m-1)w` and `du` are square integrable. The four kinds of products in `Δu` are bounded in
`L^(6/5)` and `L^(3/2)` by Hölder's inequality with the exponents of the table and by the products
of the budgets. The scalar gradient estimate gives the bound of `du`, and then (E2) and the Sobolev
inequality give the bounds of `d²u` and `u`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery

open Connection (Setting)
open Leafwise (size exponent_two exponent_three)
open Optical.FixedFace (Dominated)

namespace SpatialLeaf

variable {Λ : SpatialConstants} {m : ℕ} {κ : Type*} [Fintype κ]

/-! ### The rows of the table -/

theorem weight_four (hm : 1 ≤ m) {i k l n : ℕ} (h : i + k + l + n ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.Q i * x.Q k * x.Q l * x.Q n) ≲ totalSize := by
  have hw := (weight_row (Λ := Λ) (m := m) (l := 4) (by omega) (by omega) (i := ![i,k,l,n])
    (by simpa [Fin.sum_univ_four] using h)).1
  simp only [Fin.prod_univ_four] at hw
  exact hw

theorem sixth_two : (3:ℝ≥0∞)⁻¹ + 2⁻¹ = (6/5)⁻¹ ∧ (2:ℝ≥0∞)⁻¹ + 3⁻¹ = (6/5)⁻¹ ∧
    (6:ℝ≥0∞)⁻¹ + 2⁻¹ = (3/2)⁻¹ ∧ (2:ℝ≥0∞)⁻¹ + 6⁻¹ = (3/2)⁻¹ := by
  have h₁ : (6/5:ℝ≥0∞) ≠ 0 := by simp
  have h₂ : (3/2:ℝ≥0∞) ≠ 0 := by simp
  refine ⟨?_,?_,?_,?_⟩ <;>
    exact exponent_two (by norm_num) (by norm_num) (by assumption)
      (by norm_num [ENNReal.toReal_div])

theorem sixth_three : (2:ℝ≥0∞)⁻¹ + 6⁻¹ + 6⁻¹ = (6/5)⁻¹ ∧
    (6:ℝ≥0∞)⁻¹ + 3⁻¹ + 6⁻¹ = (3/2)⁻¹ := by
  have h₁ : (6/5:ℝ≥0∞) ≠ 0 := by simp
  have h₂ : (3/2:ℝ≥0∞) ≠ 0 := by simp
  refine ⟨?_,?_⟩ <;>
    exact exponent_three (by norm_num) (by norm_num) (by norm_num) (by assumption)
      (by norm_num [ENNReal.toReal_div])

theorem sixth_four : (3:ℝ≥0∞)⁻¹ + 6⁻¹ + 6⁻¹ + 6⁻¹ = (6/5)⁻¹ ∧
    (6:ℝ≥0∞)⁻¹ + 6⁻¹ + 6⁻¹ + 6⁻¹ = (3/2)⁻¹ := by
  have h : (6:ℝ≥0∞)⁻¹ + 6⁻¹ = 3⁻¹ :=
    exponent_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₁ : (6/5:ℝ≥0∞) ≠ 0 := by simp
  have h₂ : (3/2:ℝ≥0∞) ≠ 0 := by simp
  constructor
  · rw [add_assoc,h]
    exact exponent_three (by norm_num) (by norm_num) (by norm_num) h₁
      (by norm_num [ENNReal.toReal_div])
  · rw [add_assoc,h]
    exact exponent_two (by norm_num) (by norm_num) h₂ (by norm_num [ENNReal.toReal_div])

theorem one_le_exponents : (1:ℝ≥0∞) ≤ 6/5 ∧ (1:ℝ≥0∞) ≤ 3/2 := by
  constructor <;> rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))] <;>
    norm_num

section Rows

variable (hm : 1 ≤ m)
include hm

/-- The products of the four kinds in `L^(6/5)`. -/
theorem rows_low : ProductRows (Λ := Λ) (m := m) (6/5) totalSize.{u₁,u₂,u₃,u₄} := by
  have rX := jetLength_regular fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_firstX
  have rH := jetLength_regular fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_bothH
  have rZ := jetLength_regular fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_allZ
  refine ⟨one_le_exponents.1,fun r s h => ?_,fun r s h => ?_,fun r s t h => ?_,
    fun r s t k h => ?_⟩
  · exact .of_size ((rX r).mul (rZ _)) ((Leafwise.size_mul sixth_two.1 (rX r) (rZ _)
      (jets_size (firstX_three (by omega))) (jets_size (allZ_two hm (by omega)))).trans
        (weight_two (by omega)).1)
  · exact .of_size ((rZ r).mul (rZ s)) ((Leafwise.size_mul sixth_two.2.1 (rZ r) (rZ s)
      (jets_size (allZ_two hm (by omega))) (jets_size (allZ_three hm (by omega)))).trans
        (weight_two (by omega)).1)
  · refine Small.congr (.of_size (((rZ r).mul (rX s)).mul (rH t)) ((Leafwise.size_mul_three
      sixth_three.1 (rZ r) (rX s) (rH t) (jets_size (allZ_two hm (by omega)))
        (jets_size (firstX_six hm (by omega))) (jets_size (bothH_six hm (by omega)))).trans
          (weight_three (by omega)).1)) fun z => (mul_assoc _ _ _).symm
  · refine Small.congr (.of_size ((((rX r).mul (rX s)).mul (rH t)).mul (rH k))
      ((Leafwise.size_mul_four sixth_four.1 (rX r) (rX s) (rH t) (rH k)
        (jets_size (firstX_three (by omega))) (jets_size (firstX_six hm (by omega)))
        (jets_size (bothH_six hm (by omega))) (jets_size (bothH_six hm (by omega)))).trans
          (weight_four hm (by omega)))) fun z => by simp only [mul_assoc]

/-- The products of the four kinds in `L^(3/2)`. -/
theorem rows_high : ProductRows (Λ := Λ) (m := m) (3/2) totalSize.{u₁,u₂,u₃,u₄} := by
  have rX := jetLength_regular fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_firstX
  have rH := jetLength_regular fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_bothH
  have rZ := jetLength_regular fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_allZ
  refine ⟨one_le_exponents.2,fun r s h => ?_,fun r s h => ?_,fun r s t h => ?_,
    fun r s t k h => ?_⟩
  · exact .of_size ((rX r).mul (rZ _)) ((Leafwise.size_mul sixth_two.2.2.1 (rX r) (rZ _)
      (jets_size (firstX_six hm (by omega))) (jets_size (allZ_two hm (by omega)))).trans
        (weight_two (by omega)).1)
  · exact .of_size ((rZ r).mul (rZ s)) ((Leafwise.size_mul sixth_two.2.2.2 (rZ r) (rZ s)
      (jets_size (allZ_two hm (by omega))) (jets_size (allZ_six hm (by omega)))).trans
        (weight_two (by omega)).1)
  · refine Small.congr (.of_size (((rZ r).mul (rX s)).mul (rH t)) ((Leafwise.size_mul_three
      sixth_three.2 (rZ r) (rX s) (rH t) (jets_size (allZ_six hm (by omega)))
        (jets_size (firstX_three (by omega))) (jets_size (bothH_six hm (by omega)))).trans
          (weight_three (by omega)).1)) fun z => (mul_assoc _ _ _).symm
  · refine Small.congr (.of_size ((((rX r).mul (rX s)).mul (rH t)).mul (rH k))
      ((Leafwise.size_mul_four sixth_four.2 (rX r) (rX s) (rH t) (rH k)
        (jets_size (firstX_six hm (by omega))) (jets_size (firstX_six hm (by omega)))
        (jets_size (bothH_six hm (by omega))) (jets_size (bothH_six hm (by omega)))).trans
          (weight_four hm (by omega)))) fun z => by simp only [mul_assoc]

/-! ### The estimates -/

/-- The bound of `d^jw` in `L²` from `w ∈ Z + XH`. -/
theorem errorTime_two {j : ℕ} (hj : j ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 2 j x.errorTime) ≲ fun x => x.Q m := by
  have rX := jetLength_regular fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_firstX
  have rH := jetLength_regular fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_bothH
  have rZ := jetLength_regular fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_allZ
  have h := Small.bare (Slot.errorTime_small (Λ := Λ) (m := m) (p := 2) (f := fun _ => 1) (i := j)
    (G := fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.Q m) (by norm_num)
    ((Small.of_size (rZ j) ((jets_size (allZ_two hm hj)).trans (Q_row hj))).congr
      fun z => one_mul _) fun r s h => ((Small.of_size ((rX r).mul (rH s)) ((Leafwise.size_mul
        (exponent_two (by norm_num) (by norm_num) (by norm_num) (by norm_num) :
          (3:ℝ≥0∞)⁻¹ + 6⁻¹ = 2⁻¹) (rX r) (rH s) (jets_size (firstX_three (by omega)))
            (jets_size (bothH_six hm (by omega)))).trans
              ((weight_two (by omega)).1.trans total_top))).congr fun z => one_mul _))
  have h' := h.size_le
  rwa [size_jetLength] at h'

/-- The Laplacian of `u = d^(m-1)w`. -/
theorem errorTime_laplacian {p : ℝ≥0∞} (hp : p = 6/5 ∨ p = 3/2) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m =>
      x.norm p (lapField x.C (jet x.C (m - 1) x.errorTime))) ≲ totalSize := by
  have h (p : ℝ≥0∞) (R : ProductRows (Λ := Λ) (m := m) p totalSize.{u₁,u₂,u₃,u₄}) :
      (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m =>
        x.norm p (lapField x.C (jet x.C (m - 1) x.errorTime))) ≲ totalSize :=
    .le_of (fun x => (size_length p (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m =>
      lapField x.C (jet x.C (m - 1) x.errorTime)) x).ge)
        (R.laplacian_small (i := m - 1) (by omega)).size_le
  rcases hp with rfl | rfl
  exacts [h _ (rows_low hm),h _ (rows_high hm)]

/-- The gradient of `u = d^(m-1)w`. -/
theorem errorTime_top : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m =>
    x.jets 2 m x.errorTime + x.jets 3 m x.errorTime) ≲ totalSize := by
  have hf (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : x.totalSize < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (x.Q_lt_top m)
  have h₁ := errorTime_laplacian (Λ := Λ) hm (.inl rfl)
  have h₂ := errorTime_laplacian (Λ := Λ) hm (.inr rfl)
  have hj : m - 1 + 1 = m := by omega
  have h₆ := six_le (Λ := Λ) (m := m) (j := m - 1) (fun x => x.smooth_errorTime)
    (finite_row (errorTime_two hm (by omega))) (finite_row (errorTime_two hm (by omega)))
  refine .le_of (fun x => ?_) (((h₁.add h₂).scale Λ.scalar).natCast_mul
    (Fintype.card ((Fin (m - 1) → Fin 3) × Fin 3 × Fin 4 × Fin 4)))
  have he (p : ℝ≥0∞) : x.norm p (grad x.C (jet x.C (m - 1) x.errorTime)) =
      x.jets p m x.errorTime := (x.grad_jets p (m - 1) x.errorTime).trans (by rw [hj])
  have h := level_gradient x.C x.level (x.smooth_errorTime.jet (m - 1)) x.inputs
    (h₆.lt_top (finite_row (errorTime_two hm (by omega)) x))
    ((he 2).trans_lt (finite_row (errorTime_two hm le_rfl) x)) (h₁.lt_top (hf x))
    (h₂.lt_top (hf x))
  exact (congrArg₂ (· + ·) (he 2) (he 3)).symm.trans_le h

/-- (E2) for `u = d^(m-1)w`. -/
theorem errorTime_second :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets (3/2) (m + 1) x.errorTime) ≲ totalSize := by
  have hf (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : x.totalSize < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (x.Q_lt_top m)
  have h₂ := errorTime_laplacian (Λ := Λ) hm (.inr rfl)
  have h₃ := errorTime_top (Λ := Λ) hm
  have hj : m - 1 + 1 = m := by omega
  have hj' : m - 1 + 2 = m + 1 := by omega
  have h₆ := six_le (Λ := Λ) (m := m) (j := m - 1) (fun x => x.smooth_errorTime)
    (finite_row (errorTime_two hm (by omega))) (finite_row (errorTime_two hm (by omega)))
  have h := second_row (Λ := Λ) (m := m) (i := m - 1) (p := 3/2)
    (fun x => x.smooth_errorTime) (.inr rfl)
    (fun x => h₆.lt_top (finite_row (errorTime_two hm (by omega)) x))
    (finite_row (errorTime_two hm (by omega))) fun x => h₂.lt_top (hf x)
  simp only [hj,hj'] at h
  exact h.trans (h₂.add (.le_of (fun x => le_self_add) h₃))

/-- The Sobolev inequality for `u = d^(m-1)w`. -/
theorem errorTime_six :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 6 (m - 1) x.errorTime) ≲ totalSize := by
  have hj : m - 1 + 1 = m := by omega
  have h₆ := six_le (Λ := Λ) (m := m) (j := m - 1) (fun x => x.smooth_errorTime)
    (finite_row (errorTime_two hm (by omega))) (finite_row (errorTime_two hm (by omega)))
  simp only [hj] at h₆
  exact h₆.trans (.le_of (fun x => le_self_add) (errorTime_top hm))

end Rows

end SpatialLeaf

open SpatialLeaf in
/-- **Lemma** `st:fd175-2:w-hessian`. For `w = TE₀`, `E₀ = A - curl B`, the estimate
`‖d^mw‖_{2∩3} + ‖d^(m+1)w‖_{3/2} + ‖d^(m-1)w‖₆ ≤ C η Q_m`, `Q_m = N_m + D_m`, holds on every leaf,
with one constant for all data with the fixed parameters. -/
theorem remainder_time_hessian (Λ : SpatialConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (D : SpatialModel.{u₁,u₂,u₃,u₄} Λ m) (s : D.K.interval),
      let w := time D.C (curlError D.C D.B.B)
      (D.h.over D.K).meet (jet D.C m w) [2,3] s + (D.h.over D.K).slice (3/2) (jet D.C (m + 1) w) s +
          (D.h.over D.K).slice 6 (jet D.C (m - 1) w) s ≤
        ENNReal.ofReal c * (ENNReal.ofReal D.η * (D.h.sizeN D.K D.B m + D.h.sizeD D.K D.η m)) := by
  by_cases hm : 1 ≤ m
  · obtain ⟨c,h₁,hc⟩ := (((errorTime_top.{u₁,u₂,u₃,u₄} (Λ := Λ) hm).add
      (errorTime_second hm)).add (errorTime_six hm)).bound
    refine ⟨c,h₁,fun D s => ?_⟩
    let x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m := ⟨D,s⟩
    have h := hc x
    rw [totalSize,x.Q_top] at h
    refine le_trans (le_of_eq ?_) h
    have h₃ : (D.h.over D.K).meet (jet D.C m x.errorTime) [2,3] s =
        x.jets 2 m x.errorTime + x.jets 3 m x.errorTime :=
      congrArg (x.jets 2 m x.errorTime + ·) (add_zero _)
    exact congrArg (· + x.jets (3/2) (m + 1) x.errorTime + x.jets 6 (m - 1) x.errorTime) h₃
  · exact ⟨1,le_rfl,fun D _ => (hm D.datum.order).elim⟩

end Curvature.Recovery
