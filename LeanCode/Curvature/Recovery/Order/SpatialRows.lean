import Curvature.Recovery.Order.SliceSup
import Curvature.Recovery.Order.SpatialCalculus

/-!
# The rows of the spatial table

The bounds of `st:fd175-1:spatial-norms`, each in the form `f ≲ g` over all data with the given
parameters and all their leaves. The norms in `L²` are summands of `N_i`, and for the temporal
connection they are bounded by the essential suprema in time of the datum. The Sobolev inequality
and interpolation give the other two columns. The low fields are bounded in (LB1).
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

namespace Curvature.Recovery.SpatialLeaf

open Connection (Level Setting)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_sq)
open Harmonic (X volumeMeasure)
open Optical.FixedFace (Dominated)

variable {Λ : SpatialConstants} {m : ℕ}

/-! ### Budgets -/

theorem eta_row (i : ℕ) :
    (fun x : SpatialLeaf Λ m => ENNReal.ofReal x.η) ≲ fun x => x.Q i := .of_le fun x => x.eta_le_Q i

theorem Q_row {i i' : ℕ} (h : i ≤ i') : (fun x : SpatialLeaf Λ m => x.Q i) ≲ fun x => x.Q i' :=
  .of_le fun x => x.Q_mono h

/-- The sizes `N_i` are bounded by the budgets up to the order `m`. -/
theorem sizeN_row {i : ℕ} (hi : i ≤ m) :
    (fun x : SpatialLeaf Λ m => x.h.sizeN x.K x.B i) ≲ fun x => x.Q i := by
  rcases hi.eq_or_lt with rfl | hi
  · exact .of_le fun x => by rw [x.Q_top]; exact le_self_add
  rcases Nat.eq_zero_or_pos i with rfl | h₀
  · refine .of_real Λ.low fun x => (x.datum.fields).trans ?_
    rw [ENNReal.ofReal_mul (zero_le_one.trans Λ.one_le_low)]
    exact mul_le_mul_right (x.eta_le_Q 0) _
  · refine .of_real (Λ.step i) fun x => (le_self_add.trans (x.datum.lower i h₀ hi)).trans_eq ?_
    rw [x.Q_of_lt hi]

theorem summands (x : SpatialLeaf Λ m) (i : ℕ) :
    x.jets 2 i x.R ≤ x.h.sizeN x.K x.B i ∧ x.jets 2 (i + 1) x.A ≤ x.h.sizeN x.K x.B i ∧
      x.jets 2 i x.TA ≤ x.h.sizeN x.K x.B i ∧ x.jets 2 (i + 2) x.B' ≤ x.h.sizeN x.K x.B i ∧
      x.jets 2 (i + 1) x.TB ≤ x.h.sizeN x.K x.B i := by
  have h := x.h.slice_le_sizeN (K := x.K) (B := x.B) (le_refl i) x.s
  refine ⟨le_trans ?_ h,le_trans ?_ h,le_trans ?_ h,le_trans ?_ h,le_trans ?_ h⟩
  · exact le_add_right (le_add_right (le_add_right le_self_add))
  · exact le_add_right (le_add_right (le_add_right le_add_self))
  · exact le_add_right (le_add_right le_add_self)
  · exact le_add_right le_add_self
  · exact le_add_self

section Two

variable {i : ℕ} (hi : i ≤ m)
include hi

theorem R_two : (fun x : SpatialLeaf Λ m => x.jets 2 i x.R) ≲ fun x => x.Q i :=
  .le_of (fun x => (x.summands i).1) (sizeN_row hi)

theorem A_two : (fun x : SpatialLeaf Λ m => x.jets 2 (i + 1) x.A) ≲ fun x => x.Q i :=
  .le_of (fun x => (x.summands i).2.1) (sizeN_row hi)

theorem TA_two : (fun x : SpatialLeaf Λ m => x.jets 2 i x.TA) ≲ fun x => x.Q i :=
  .le_of (fun x => (x.summands i).2.2.1) (sizeN_row hi)

theorem B_two : (fun x : SpatialLeaf Λ m => x.jets 2 (i + 2) x.B') ≲ fun x => x.Q i :=
  .le_of (fun x => (x.summands i).2.2.2.1) (sizeN_row hi)

theorem TB_two : (fun x : SpatialLeaf Λ m => x.jets 2 (i + 1) x.TB) ≲ fun x => x.Q i :=
  .le_of (fun x => (x.summands i).2.2.2.2) (sizeN_row hi)

end Two

/-! ### Low norms -/

section Low

theorem low_row {f : SpatialLeaf Λ m → ℝ≥0∞} (h : ∀ x, f x ≤ ENNReal.ofReal (Λ.low * x.η)) :
    f ≲ fun x => ENNReal.ofReal x.η :=
  .of_real Λ.low fun x => (h x).trans_eq (ENNReal.ofReal_mul (zero_le_one.trans Λ.one_le_low))

theorem norm_meet (x : SpatialLeaf Λ m) {κ : Type*} [Fintype κ] {U : x.M → κ → ℝ}
    {ps : List ℝ≥0∞} {p : ℝ≥0∞} (hp : p ∈ ps) : x.norm p U ≤ x.h.leaves.meet U ps x.time :=
  x.h.leaves.slice_le_meet hp x.time

section Leaf

variable (x : SpatialLeaf Λ m) {p : ℝ≥0∞}

theorem A_le (hp : p ∈ [(2:ℝ≥0∞),6]) : x.norm p x.A ≤ ENNReal.ofReal (Λ.low * x.η) :=
  (x.norm_meet hp).trans ((le_add_right (le_add_right le_self_add)).trans
    (x.datum.leaf.connection x.time))

theorem connection_le (hp : p ∈ [(4:ℝ≥0∞),6]) :
    x.norm p (connectionField x.C) ≤ ENNReal.ofReal (Λ.low * x.η) :=
  (x.norm_meet hp).trans ((le_add_right (le_add_right le_add_self)).trans
    (x.datum.leaf.connection x.time))

theorem A₀_le (hp : p ∈ [(4:ℝ≥0∞),6]) : x.norm p x.A₀ ≤ ENNReal.ofReal (Λ.low * x.η) := by
  refine (x.norm_mono p fun q => ?_).trans (x.connection_le hp)
  refine le_of_sq_le_sq ?_ (arrayNorm_nonneg _)
  rw [arrayNorm_sq,arrayNorm_sq,Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_unique]
  exact Finset.single_le_sum (f := fun μ : Fin 4 => ∑ b, connectionField x.C q (μ,b) ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ 0)

theorem a_le (hp : p ∈ [(3:ℝ≥0∞),6]) : x.norm p x.a ≤ ENNReal.ofReal (Λ.low * x.η) :=
  (x.norm_meet hp).trans ((le_add_right le_add_self).trans (x.datum.leaf.connection x.time))

theorem k_le (hp : p ∈ [(3:ℝ≥0∞),6]) : x.norm p x.k ≤ ENNReal.ofReal (Λ.low * x.η) :=
  (x.norm_meet hp).trans (le_add_self.trans (x.datum.leaf.connection x.time))

theorem dB_le (hp : p ∈ [(2:ℝ≥0∞),6]) : x.jets p 1 x.B' ≤ ENNReal.ofReal (Λ.low * x.η) :=
  (x.jets_one p x.B').trans_le ((x.norm_meet hp).trans
    ((le_add_right le_add_self).trans (x.datum.leaf.energy x.time)))

theorem TB_le : x.norm 6 x.TB ≤ ENNReal.ofReal (Λ.low * x.η) :=
  le_add_self.trans (x.datum.leaf.energy x.time)

/-- The gradient of `A₀` on every leaf, from its essential bounds in time. -/
theorem gradient_le (hp : p ∈ [(2:ℝ≥0∞),3]) : x.jets p 1 x.A₀ ≤ ENNReal.ofReal (Λ.low * x.η) := by
  have hp₁ : 1 ≤ p := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  exact (x.jets_one p x.A₀).trans_le ((x.h.slice_le_top x.chart x.K x.datum.long
    x.smooth_A₀.grad.continuous hp₁ hp x.s).trans x.datum.temporal)

end Leaf

theorem A_low {p : ℝ≥0∞} (hp : p ∈ [(2:ℝ≥0∞),6]) :
    (fun x : SpatialLeaf Λ m => x.norm p x.A) ≲ fun x => ENNReal.ofReal x.η :=
  low_row fun x => x.A_le hp

theorem connection_low {p : ℝ≥0∞} (hp : p ∈ [(4:ℝ≥0∞),6]) :
    (fun x : SpatialLeaf Λ m => x.norm p (connectionField x.C)) ≲ fun x => ENNReal.ofReal x.η :=
  low_row fun x => x.connection_le hp

theorem A₀_low {p : ℝ≥0∞} (hp : p ∈ [(4:ℝ≥0∞),6]) :
    (fun x : SpatialLeaf Λ m => x.norm p x.A₀) ≲ fun x => ENNReal.ofReal x.η :=
  low_row fun x => x.A₀_le hp

theorem a_low {p : ℝ≥0∞} (hp : p ∈ [(3:ℝ≥0∞),6]) :
    (fun x : SpatialLeaf Λ m => x.norm p x.a) ≲ fun x => ENNReal.ofReal x.η :=
  low_row fun x => x.a_le hp

theorem a_top : (fun x : SpatialLeaf Λ m => x.norm ⊤ x.a) ≲ fun x => ENNReal.ofReal x.η :=
  low_row fun x => x.datum.leaf.acceleration x.time

theorem k_low {p : ℝ≥0∞} (hp : p ∈ [(3:ℝ≥0∞),6]) :
    (fun x : SpatialLeaf Λ m => x.norm p x.k) ≲ fun x => ENNReal.ofReal x.η :=
  low_row fun x => x.k_le hp

theorem dB_low {p : ℝ≥0∞} (hp : p ∈ [(2:ℝ≥0∞),6]) :
    (fun x : SpatialLeaf Λ m => x.jets p 1 x.B') ≲ fun x => ENNReal.ofReal x.η :=
  low_row fun x => x.dB_le hp

theorem TB_low : (fun x : SpatialLeaf Λ m => x.norm 6 x.TB) ≲ fun x => ENNReal.ofReal x.η :=
  low_row fun x => x.TB_le

/-- The gradient of `E₀` is quadratic in the size. -/
theorem E₀_low (x : SpatialLeaf Λ m) {p : ℝ≥0∞} (hp : p ∈ [(2:ℝ≥0∞),3]) :
    x.jets p 1 x.E₀ ≤ ENNReal.ofReal (Λ.low * x.η ^ 2) :=
  (x.jets_one p x.E₀).trans_le ((x.norm_meet hp).trans (x.datum.leaf.error x.time))

end Low

/-! ### The temporal connection -/

/-- The essential bounds of the datum hold on every leaf. -/
theorem A₀_base {j : ℕ} (hj : j < m) {p : ℝ≥0∞} (hp : p ∈ [(2:ℝ≥0∞),3]) :
    (fun x : SpatialLeaf Λ m => x.jets p (j + 1) x.A₀) ≲ fun x => x.Q j := by
  have hp₁ : 1 ≤ p := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  rcases Nat.eq_zero_or_pos j with rfl | h₀
  · exact (low_row fun x => x.gradient_le hp).trans (eta_row 0)
  · refine .of_real (Λ.step j) fun x => ((x.h.slice_le_top x.chart x.K x.datum.long
      (x.smooth_A₀.jet (j + 1)).continuous hp₁ hp x.s).trans
        (le_add_self.trans (x.datum.lower j h₀ hj))).trans_eq ?_
    rw [x.Q_of_lt hj]

end Curvature.Recovery.SpatialLeaf
