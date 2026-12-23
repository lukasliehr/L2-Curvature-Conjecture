import Curvature.Recovery.Order.EllipticProducts
import Curvature.Recovery.Order.SpatialNorms
import Curvature.Recovery.Order.TemporalGradient

/-!
# Joint elliptic recovery of the remainder and the temporal connection

Lemma `st:fd175-1:remainder-elliptic`. Below the order `m` the products in `Δd^jP` are bounded in
`L²` with the exponents `(6,3)` and `(6,6,6)`, and (E3) gives by induction from the lowest gradient
`‖d^(i+1)P‖₂ ≤ C η (D_m + U)` for `i ≤ m`. At the order `m` the exponents `(6,2)` and `(3,6,6)`,
(E2) and the Sobolev inequality give the remaining bounds by `C η S`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery

open Leafwise (size exponent_two exponent_three)
open Optical.FixedFace (Dominated)

namespace SpatialLeaf

variable {Λ : SpatialConstants} {m : ℕ} {κ : Type*} [Fintype κ]

/-! ### The weights -/

/-- `D_m` -/
def dataSize (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : ℝ≥0∞ := x.h.sizeD x.K x.η m
/-- `D_m + U` -/
def lowSize (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : ℝ≥0∞ := x.dataSize + x.h.topU x.K x.B m x.s
/-- `η (D_m + U)` -/
def smallSize (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : ℝ≥0∞ := ENNReal.ofReal x.η * x.lowSize
/-- `η S` with `S = N_m + D_m` -/
def totalSize (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : ℝ≥0∞ := ENNReal.ofReal x.η * x.Q m

theorem small_mul (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) (a : ℝ≥0∞) : ENNReal.ofReal x.η * a ≤ a :=
  (mul_le_mul_left (ENNReal.ofReal_le_one.mpr x.datum.small) _).trans_eq (one_mul _)

/-- The powers of the small parameter in the weights. -/
theorem weight_row {l : ℕ} (hl : 2 ≤ l) (hl' : l ≤ m + 3) {i : Fin l → ℕ}
    (h : ∑ ν, i ν ≤ m) :
    ((fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => ∏ ν, x.Q (i ν)) ≲ totalSize) ∧
    ((∀ ν, i ν < m) →
      (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => ∏ ν, x.Q (i ν)) ≲ smallSize) := by
  have hp (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : ENNReal.ofReal x.η ^ (l - 1) ≤
      ENNReal.ofReal x.η :=
    pow_le_of_le_one zero_le (ENNReal.ofReal_le_one.mpr x.datum.small) (by omega)
  constructor
  · refine .of_real (weightConstant Λ m) fun x => ?_
    refine (x.datum.weights (by omega) hl' i h).1.trans ?_
    rw [mul_assoc,totalSize,x.Q_top]
    exact mul_le_mul_right (mul_le_mul_left (hp x) _) _
  · intro hi
    refine .of_real (weightConstant Λ m) fun x => ?_
    refine ((x.datum.weights (by omega) hl' i h).2 hi).trans ?_
    rw [mul_assoc,smallSize,lowSize]
    exact mul_le_mul_right (mul_le_mul' (hp x) le_self_add) _

theorem weight_two {i k : ℕ} (h : i + k ≤ m) :
    ((fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.Q i * x.Q k) ≲ totalSize) ∧
    (i < m → k < m →
      (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.Q i * x.Q k) ≲ smallSize) := by
  have hw := weight_row (Λ := Λ) (m := m) (l := 2) le_rfl (by omega) (i := ![i,k])
    (by simpa [Fin.sum_univ_two] using h)
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hw
  exact ⟨hw.1,fun hi hk => hw.2 fun ν => by fin_cases ν <;> simpa⟩

theorem weight_three {i k l : ℕ} (h : i + k + l ≤ m) :
    ((fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.Q i * x.Q k * x.Q l) ≲ totalSize) ∧
    (i < m → k < m → l < m →
      (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.Q i * x.Q k * x.Q l) ≲ smallSize) := by
  have hw := weight_row (Λ := Λ) (m := m) (l := 3) (by omega) (by omega) (i := ![i,k,l])
    (by simpa [Fin.sum_univ_three] using h)
  simp only [Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons] at hw
  exact ⟨hw.1,fun hi hk hl => hw.2 fun ν => by fin_cases ν <;> simpa⟩

/-! ### Rows of the three lists -/

section Rows

variable {p : ℝ≥0∞} {i : ℕ} {G : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞}

theorem lowers_row (hp : 1 ≤ p) (h₁ : (fun x : SpatialLeaf Λ m => x.jets p i x.A) ≲ G)
    (h₂ : (fun x : SpatialLeaf Λ m => x.jets p (i + 1) x.B') ≲ G)
    (h₃ : (fun x : SpatialLeaf Λ m => x.jets p i x.a) ≲ G) :
    (fun x : SpatialLeaf Λ m => x.jets p i x.lowers) ≲ G :=
  joined_row (fun x => x.smooth_A) (fun x => x.smooth_B'.grad.joined x.smooth_a) hp h₁
    (joined_row (fun x => x.smooth_B'.grad) (fun x => x.smooth_a) hp
      (.le_of (fun x => (x.jets_grad p i x.B').le) h₂) h₃)

theorem fields_row (hp : 1 ≤ p) (h₁ : (fun x : SpatialLeaf Λ m => x.jets p i x.A) ≲ G)
    (h₂ : (fun x : SpatialLeaf Λ m => x.jets p (i + 1) x.B') ≲ G)
    (h₃ : (fun x : SpatialLeaf Λ m => x.jets p i x.A₀) ≲ G) :
    (fun x : SpatialLeaf Λ m => x.jets p i x.fields) ≲ G :=
  joined_row (fun x => x.smooth_A) (fun x => x.smooth_B'.grad.joined x.smooth_A₀) hp h₁
    (joined_row (fun x => x.smooth_B'.grad) (fun x => x.smooth_A₀) hp
      (.le_of (fun x => (x.jets_grad p i x.B').le) h₂) h₃)

theorem uppers_row (hp : 1 ≤ p) (h₁ : (fun x : SpatialLeaf Λ m => x.jets p i x.R) ≲ G)
    (h₂ : (fun x : SpatialLeaf Λ m => x.jets p (i + 1) x.A) ≲ G)
    (h₃ : (fun x : SpatialLeaf Λ m => x.jets p (i + 2) x.B') ≲ G)
    (h₄ : (fun x : SpatialLeaf Λ m => x.jets p (i + 1) x.A₀) ≲ G) :
    (fun x : SpatialLeaf Λ m => x.jets p i x.uppers) ≲ G :=
  joined_row (fun x => x.smooth_R)
    (fun x => x.smooth_A.grad.joined ((x.smooth_B'.jet 2).joined x.smooth_A₀.grad)) hp h₁
    (joined_row (fun x => x.smooth_A.grad) (fun x => (x.smooth_B'.jet 2).joined x.smooth_A₀.grad) hp
      (.le_of (fun x => (x.jets_grad p i x.A).le) h₂)
      (joined_row (fun x => x.smooth_B'.jet 2) (fun x => x.smooth_A₀.grad) hp
        (.le_of (fun x => (x.jets_jet p 2 x.B' i).le) h₃)
        (.le_of (fun x => (x.jets_grad p i x.A₀).le) h₄)))

theorem lowers_six (hi : i < m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 6 i x.lowers) ≲ fun x => x.Q i :=
  lowers_row (by norm_num) (A_six hi.le) (B_six hi.le) ((a_row 6 i).trans (A₀_six hi))

theorem fields_six (hi : i < m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 6 i x.fields) ≲ fun x => x.Q i :=
  fields_row (by norm_num) (A_six hi.le) (B_six hi.le) (A₀_six hi)

/-- The undifferentiated factor `L` is small in `L⁶`. -/
theorem lowers_low : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 6 0 x.lowers) ≲
    fun x => ENNReal.ofReal x.η :=
  lowers_row (by norm_num) (.le_of (fun x => (x.jets_zero 6 x.A).le) (A_low (by simp)))
    (dB_low (by simp)) (.le_of (fun x => (x.jets_zero 6 x.a).le) (a_low (by simp)))

theorem uppers_three (hi : i + 1 < m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 3 i x.uppers) ≲ fun x => x.Q (i + 1) :=
  uppers_row (by norm_num) (R_three (by omega)) (A_three hi.le) (B_three hi.le)
    ((A₀_three (by omega)).trans (Q_row (by omega)))

/-- The top orders below `m` in `L³` are bounded by `D_m + U`. -/
theorem uppers_top (hm : 1 ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 3 (m - 1) x.uppers) ≲ lowSize := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1,by omega⟩
  refine uppers_row (by norm_num) (.of_le fun x => ?_) (.of_le fun x => ?_) (.of_le fun x => ?_)
    ((A₀_three (by omega)).trans (.of_le fun x => ?_))
  · exact (le_add_self.trans le_self_add).trans le_add_self
  · exact (le_self_add.trans le_self_add).trans le_add_self
  · exact le_add_self.trans le_add_self
  · rw [x.Q_of_lt (by omega)]
    exact (x.h.sizeD_mono (K := x.K) x.η (by omega)).trans le_self_add

/-! ### The Laplacian below the order `m` -/

theorem low_top (hm : 1 ≤ m) :
    (lowSize : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞) ≲ fun x => x.Q m :=
  .add (.of_le fun x => le_add_self.trans_eq x.Q_top.symm) (U_row hm)

theorem small_total (hm : 1 ≤ m) :
    (smallSize : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞) ≲ totalSize :=
  (Dominated.refl _).mul (low_top hm)

theorem small_finite (hm : 1 ≤ m) (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : x.smallSize < ⊤ :=
  (small_total hm).lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (x.Q_lt_top m))

theorem jets_size {U : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ → ℝ}
    (h : (fun x : SpatialLeaf Λ m => x.jets p i (U x)) ≲ G) :
    size (fun x : SpatialLeaf Λ m => x.measure) p (jetLength i U) ≲ G := by
  rw [size_jetLength]
  exact h

/-- A bound of all products in the pointwise estimate bounds `Δd^iP`. -/
theorem laplacian_row (hp : 1 ≤ p)
    (h₂ : ∀ e ∈ Finset.antidiagonal i, size (fun x : SpatialLeaf Λ m => x.measure) p
      (fun z => jetLength e.1 lowers z * jetLength e.2 uppers z) ≲ G)
    (h₃ : ∀ e ∈ Finset.antidiagonal i, ∀ e' ∈ Finset.antidiagonal e.2,
      size (fun x : SpatialLeaf Λ m => x.measure) p (fun z =>
        jetLength e.1 lowers z * jetLength e'.1 fields z * jetLength e'.2 fields z) ≲ G) :
    (fun x : SpatialLeaf Λ m => x.norm p (lapField x.C (jet x.C i x.pair))) ≲ G := by
  have q₂ := quadratic_regular (j := i) (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_lowers)
    fun x => x.smooth_uppers
  have q₃ := cubicSum_regular (j := i) (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_lowers)
    (fun x => x.smooth_fields) fun x => x.smooth_fields
  have h₄ := quadratic_size (fun x => x.smooth_lowers) (fun x => x.smooth_uppers) hp h₂
  have h₅ := cubicSum_size (fun x => x.smooth_lowers) (fun x => x.smooth_fields)
    (fun x => x.smooth_fields) hp h₃
  have h₆ := Leafwise.size_mono (μ := fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.measure)
    (q₂.add q₃) (lap_row i) p
  have h₇ := h₆.trans (Leafwise.size_add hp q₂ q₃ h₄ h₅)
  have h₈ := size_length (Λ := Λ) (m := m) p fun x => lapField x.C (jet x.C i x.pair)
  exact .le_of (fun x => (h₈ x).ge) h₇

/-- The bound of `Δd^iP` in `L²` for `i < m`. -/
theorem laplacian_two (hm : 1 ≤ m) (hi : i < m) : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m =>
    x.norm 2 (lapField x.C (jet x.C i x.pair))) ≲ smallSize := by
  have rL := jetLength_regular fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_lowers
  have rH := jetLength_regular fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_fields
  have rZ := jetLength_regular fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_uppers
  refine laplacian_row (by norm_num) (fun e he => ?_) fun e he e' he' => ?_
  · have he := Finset.mem_antidiagonal.mp he
    have hx : (6:ℝ≥0∞)⁻¹ + 3⁻¹ = 2⁻¹ :=
      exponent_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases h : e.2 + 1 < m
    · exact (Leafwise.size_mul hx (rL e.1) (rZ e.2) (jets_size (lowers_six (by omega)))
        (jets_size (uppers_three h))).trans ((weight_two (by omega)).2 (by omega) h)
    · obtain ⟨h₁,h₂⟩ : e.1 = 0 ∧ e.2 = m - 1 := by omega
      rw [h₁,h₂]
      exact Leafwise.size_mul hx (rL 0) (rZ (m - 1)) (jets_size lowers_low)
        (jets_size (uppers_top hm))
  · have he := Finset.mem_antidiagonal.mp he
    have he' := Finset.mem_antidiagonal.mp he'
    have hx : (6:ℝ≥0∞)⁻¹ + 6⁻¹ + 6⁻¹ = 2⁻¹ :=
      exponent_three (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact (Leafwise.size_mul_three hx (rL e.1) (rH e'.1) (rH e'.2)
      (jets_size (lowers_six (by omega))) (jets_size (fields_six (by omega)))
      (jets_size (fields_six (by omega)))).trans
        ((weight_three (by omega)).2 (by omega) (by omega) (by omega))

/-! ### The induction with the second derivatives -/

/-- (E2) and (E3) in the uniform calculus. -/
theorem second_row {U : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ → ℝ}
    (hU : ∀ x, SmoothArray x.I (U x)) (hp : p = 2 ∨ p = 3/2)
    (h₀ : ∀ x : SpatialLeaf Λ m, x.jets 6 i (U x) < ⊤)
    (h₁ : ∀ x : SpatialLeaf Λ m, x.jets 2 (i + 1) (U x) < ⊤)
    (h₂ : ∀ x : SpatialLeaf Λ m, x.norm p (lapField x.C (jet x.C i (U x))) < ⊤) :
    (fun x : SpatialLeaf Λ m => x.jets p (i + 2) (U x)) ≲ fun x =>
      x.norm p (lapField x.C (jet x.C i (U x))) + x.jets 2 (i + 1) (U x) := by
  have hp₁ : 1 ≤ p := by
    rcases hp with rfl | rfl
    · norm_num
    · rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))]
      norm_num
  refine .le_of (fun x => ?_) (((Dominated.refl _).scale Λ.scalar).natCast_mul
    (Fintype.card ((Fin i → Fin 3) × κ)))
  have hs : SecondOrderInput (x.C.spatial x.level) (spatialFrame x.C x.level) Λ.scalar p := by
    rcases hp with rfl | rfl
    exacts [x.inputs.second_two,x.inputs.second_low]
  have h := level_second x.C x.level ((hU x).jet i) hp₁ hs (h₀ x)
    ((x.grad_jets 2 i (U x)).trans_lt (h₁ x)) (h₂ x)
  refine ((x.jets_jet p i (U x) 2).trans (congrArg (x.jets p · (U x)) (add_comm 2 i))).symm.trans_le
    (h.trans_eq ?_)
  exact congrArg (fun a => (Fintype.card ((Fin i → Fin 3) × κ) : ℝ≥0∞) * (ENNReal.ofReal Λ.scalar *
    (x.norm p (lapField x.C (jet x.C i (U x))) + a))) (x.grad_jets 2 i (U x))

theorem data_low (hm : 1 ≤ m) (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) :
    ENNReal.ofReal (x.η ^ 2) ≤ x.smallSize := by
  rw [sq,ENNReal.ofReal_mul x.datum.positive.le]
  refine mul_le_mul_right ((x.eta_le_Q 0).trans ?_) _
  rw [x.Q_of_lt hm]
  exact (x.h.sizeD_mono (K := x.K) x.η (Nat.zero_le m)).trans le_self_add

/-- The lowest gradient, from (LB1) and the source of `A₀`. -/
theorem pair_first (hm : 1 ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 2 1 x.pair) ≲ smallSize := by
  refine joined_row (fun x => x.smooth_E₀) (fun x => x.smooth_A₀) (by norm_num) ?_ ?_
  · refine .of_real Λ.low fun x => (x.E₀_low (by simp)).trans ?_
    rw [ENNReal.ofReal_mul (zero_le_one.trans Λ.one_le_low)]
    exact mul_le_mul_right (data_low hm x) _
  · have h := (BaseLeaf.base_row.{u₁,u₂,u₃,u₄} (c := Λ.low) (c' := Λ.scalar)).comp
      fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => ⟨x,rfl,rfl⟩
    exact .le_of (fun x => le_self_add) (h.trans (.of_le fun x => data_low hm x))

theorem pair_six (hi : i < m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 6 i x.pair) ≲ fun x => x.Q i :=
  joined_row (fun x => x.smooth_E₀) (fun x => x.smooth_A₀) (by norm_num)
    (E₀_row (by norm_num) (A_six hi.le) (B_six hi.le)) (A₀_six hi)

/-- The bounds `‖d^(i+1)P‖₂ ≤ C η (D_m + U)` for all `i ≤ m`. -/
theorem pair_two (hm : 1 ≤ m) : ∀ i ≤ m,
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 2 (i + 1) x.pair) ≲ smallSize
  | 0, _ => pair_first hm
  | i + 1, hi => by
    have h := pair_two hm i (by omega)
    have h' := laplacian_two (Λ := Λ) hm (i := i) hi
    exact (second_row (fun x => x.smooth_pair) (.inl rfl) (finite_row (pair_six hi))
      (fun x => h.lt_top (small_finite hm x))
      fun x => h'.lt_top (small_finite hm x)).trans (h'.add h)

/-! ### The order `m` -/

theorem total_top : (totalSize : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞) ≲ fun x => x.Q m :=
  .of_le fun x => x.small_mul _

theorem temporal_two (hm : 1 ≤ m) (hi : i ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 2 (i + 1) x.A₀) ≲ fun x => x.Q i := by
  rcases hi.lt_or_eq with hi | rfl
  · exact A₀_two hi
  · exact .le_of (fun x => joined_right 2 _ x x.E₀ x.A₀)
      ((pair_two hm i le_rfl).trans ((small_total hm).trans total_top))

theorem temporal_six (hm : 1 ≤ m) (hi : i ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 6 i x.A₀) ≲ fun x => x.Q i := by
  rcases hi.lt_or_eq with hi | rfl
  · exact A₀_six hi
  · obtain ⟨n,rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1,by omega⟩
    exact (six_le (fun x => x.smooth_A₀) (finite_row (A₀_two (by omega)))
      (finite_row (temporal_two hm le_rfl))).trans (temporal_two hm le_rfl)

/-- The slot `a` in `L³` uses its low bound at zero and the preceding index at positive order. -/
theorem acceleration_three (hi : i ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 3 i x.a) ≲ fun x => x.Q i := by
  cases i with
  | zero => exact .le_of (fun x => (x.jets_zero 3 x.a).le) ((a_low (by simp)).trans (eta_row 0))
  | succ n => exact (a_row 3 (n + 1)).trans ((A₀_three hi).trans (Q_row (Nat.le_succ n)))

/-- The bound of `Δd^mP` in `L^(3/2)`. -/
theorem laplacian_top (hm : 1 ≤ m) : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m =>
    x.norm (3/2) (lapField x.C (jet x.C m x.pair))) ≲ totalSize := by
  have rL := jetLength_regular fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_lowers
  have rH := jetLength_regular fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_fields
  have rZ := jetLength_regular fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_uppers
  have hL {i : ℕ} (hi : i ≤ m) :
      (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 6 i x.lowers) ≲ fun x => x.Q i :=
    lowers_row (by norm_num) (A_six hi) (B_six hi) ((a_row 6 i).trans (temporal_six hm hi))
  have hL' {i : ℕ} (hi : i ≤ m) :
      (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 3 i x.lowers) ≲ fun x => x.Q i :=
    lowers_row (by norm_num) (A_three hi) (B_three hi) (acceleration_three hi)
  have hH {i : ℕ} (hi : i ≤ m) :
      (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 6 i x.fields) ≲ fun x => x.Q i :=
    fields_row (by norm_num) (A_six hi) (B_six hi) (temporal_six hm hi)
  have hZ {i : ℕ} (hi : i ≤ m) :
      (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 2 i x.uppers) ≲ fun x => x.Q i :=
    uppers_row (by norm_num) (R_two hi) (A_two hi) (B_two hi) (temporal_two hm hi)
  have h₀ : (3/2:ℝ≥0∞) ≠ 0 := by simp
  have h₁ : (1:ℝ≥0∞) ≤ 3/2 := by
    rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))]
    norm_num
  refine laplacian_row h₁ (fun e he => ?_) fun e he e' he' => ?_
  · have he := Finset.mem_antidiagonal.mp he
    exact (Leafwise.size_mul (exponent_two (by norm_num) (by norm_num) h₀
      (by norm_num [ENNReal.toReal_div])) (rL e.1) (rZ e.2) (jets_size (hL (by omega)))
        (jets_size (hZ (by omega)))).trans (weight_two (by omega)).1
  · have he := Finset.mem_antidiagonal.mp he
    have he' := Finset.mem_antidiagonal.mp he'
    exact (Leafwise.size_mul_three (exponent_three (by norm_num) (by norm_num) (by norm_num) h₀
      (by norm_num [ENNReal.toReal_div])) (rL e.1) (rH e'.1) (rH e'.2)
        (jets_size (hL' (by omega))) (jets_size (hH (by omega)))
        (jets_size (hH (by omega)))).trans (weight_three (by omega)).1

/-- (E2) for `d^mP`. -/
theorem pair_second (hm : 1 ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets (3/2) (m + 2) x.pair) ≲ totalSize := by
  have h := pair_two (Λ := Λ) hm m le_rfl
  have h' := laplacian_top (Λ := Λ) hm
  have hf (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : x.totalSize < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (x.Q_lt_top m)
  have h₆ : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 6 m x.pair) ≲ fun x => x.Q m :=
    joined_row (fun x => x.smooth_E₀) (fun x => x.smooth_A₀) (by norm_num)
      (E₀_row (by norm_num) (A_six le_rfl) (B_six le_rfl)) (temporal_six hm le_rfl)
  exact (second_row (fun x => x.smooth_pair) (.inr rfl) (finite_row h₆)
    (fun x => h.lt_top (small_finite hm x)) fun x => h'.lt_top (hf x)).trans
      (h'.add (h.trans (small_total hm)))

/-- The Sobolev inequality for `d^(m+1)P`. -/
theorem pair_three (hm : 1 ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 3 (m + 1) x.pair) ≲ totalSize := by
  have h := pair_two (Λ := Λ) hm m le_rfl
  have h' := pair_second (Λ := Λ) hm
  refine .le_of (fun x => ?_) ((h'.scale Λ.scalar).natCast_mul
    (Fintype.card ((Fin (m + 1) → Fin 3) × ((Fin 3 × Fin 4 × Fin 4) ⊕ (Unit × Fin 4 × Fin 4)))))
  have he := x.grad_jets (3/2) (m + 1) x.pair
  have hs := level_sobolev x.C x.level (x.smooth_pair.jet (m + 1)) x.inputs.sobolev
    (.inr ⟨rfl,rfl⟩) ⟨2,by norm_num,by norm_num,h.lt_top (small_finite hm x)⟩
    (he.trans_lt (h'.lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (x.Q_lt_top m))))
  exact hs.trans_eq (congrArg (fun a => (Fintype.card ((Fin (m + 1) → Fin 3) ×
    ((Fin 3 × Fin 4 × Fin 4) ⊕ (Unit × Fin 4 × Fin 4))) : ℝ≥0∞) * (ENNReal.ofReal Λ.scalar * a)) he)

end Rows

end SpatialLeaf

open SpatialLeaf in
/-- **Lemma** `st:fd175-1:remainder-elliptic`. For `P = (E₀,A₀)` and `u = d^mP` the estimates
`‖du‖₂ ≤ C η (D_m + U)` and `‖du‖_{2∩3} + ‖d²u‖_{3/2} ≤ C η S`, `S = N_m + D_m`, hold on every leaf,
with one constant for all data with the fixed parameters. -/
theorem remainder_elliptic (Λ : SpatialConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (D : SpatialModel.{u₁,u₂,u₃,u₄} Λ m) (s : D.K.interval),
      let u := jet D.C m (joined (curlError D.C D.B.B) (temporalField D.C))
      (D.h.over D.K).slice 2 (grad D.C u) s ≤ ENNReal.ofReal c *
        (ENNReal.ofReal D.η * (D.h.sizeD D.K D.η m + D.h.topU D.K D.B m s)) ∧
      (D.h.over D.K).meet (grad D.C u) [2,3] s + (D.h.over D.K).slice (3/2) (jet D.C 2 u) s ≤
        ENNReal.ofReal c * (ENNReal.ofReal D.η * (D.h.sizeN D.K D.B m + D.h.sizeD D.K D.η m)) := by
  by_cases hm : 1 ≤ m
  · obtain ⟨c₁,h₁,hc₁⟩ := (pair_two.{u₁,u₂,u₃,u₄} (Λ := Λ) hm m le_rfl).bound
    obtain ⟨c₂,h₂,hc₂⟩ := ((((pair_two (Λ := Λ) hm m le_rfl).trans (small_total hm)).add
      (pair_three hm)).add (pair_second.{u₁,u₂,u₃,u₄} hm)).bound
    refine ⟨max c₁ c₂,h₁.trans (le_max_left _ _),fun D s => ?_⟩
    let x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m := ⟨D,s⟩
    constructor
    · refine (x.grad_jets 2 m x.pair).trans_le ((hc₁ x).trans ?_)
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
    · have h := (hc₂ x).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right c₁ c₂)) _)
      rw [totalSize,x.Q_top] at h
      refine le_trans (le_of_eq ?_) h
      have h₃ : (D.h.over D.K).meet (grad D.C (jet D.C m x.pair)) [2,3] s =
          x.jets 2 (m + 1) x.pair + x.jets 3 (m + 1) x.pair :=
        congrArg₂ (· + ·) (x.grad_jets 2 m x.pair)
          ((add_zero _).trans (x.grad_jets 3 m x.pair))
      have h₄ : (D.h.over D.K).slice (3/2) (jet D.C 2 (jet D.C m x.pair)) s =
          x.jets (3/2) (m + 2) x.pair :=
        (x.jets_jet (3/2) m x.pair 2).trans (congrArg (x.jets (3/2) · x.pair) (add_comm 2 m))
      exact congrArg₂ (· + ·) h₃ h₄
  · exact ⟨1,le_rfl,fun D _ => (hm D.datum.order).elim⟩

end Curvature.Recovery
