import Curvature.Recovery.Order.FamilyArrays
import Curvature.Recovery.Order.TemporalDatum
import Curvature.Recovery.ReducedArrays

/-!
# The factors of the reduced equation on families of leaves

For `st:fd176-1:energy` and `st:fd176-1:upgrade`. The factors of `st:fd176-1:reduced` are the
arrays `dA₀`, `Z = (𝐑,TA,dA,dA₀)`, `H = (A,A₀)`, `U = (A,a)`, `dv`, `v` and `v_b`. The spatial
endpoint estimates bound the jets of `Z`, `H` and `U` by the budgets `Q_r`. At order zero
`Q₀ ≤ C₀ η`, and the low bounds of the datum give the rows with `η`. An evaluated table is bounded
pointwise by the sum of the products of its rows, since the lapse lies in `[1/2,3/2]`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology LaurentPolynomial Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery

open Connection (bound bound_nonneg)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_sq)
open Leafwise (Regular size)
open Optical.FixedFace (Dominated)

variable {Λ : SpatialConstants} {m : ℕ} {ι : Type*}

/-! ### Exponents -/

namespace Exponent

open Leafwise (exponent_two)

theorem three_two : (3:ℝ≥0∞)⁻¹ + 2⁻¹ = (6/5)⁻¹ :=
  exponent_two (by norm_num) (by norm_num) (by simp) (by norm_num [ENNReal.toReal_div])
theorem three_three : (3:ℝ≥0∞)⁻¹ + 3⁻¹ = (3/2)⁻¹ :=
  exponent_two (by norm_num) (by norm_num) (by simp) (by norm_num [ENNReal.toReal_div])
theorem six_two : (6:ℝ≥0∞)⁻¹ + 2⁻¹ = (3/2)⁻¹ :=
  exponent_two (by norm_num) (by norm_num) (by simp) (by norm_num [ENNReal.toReal_div])
theorem six_six : (6:ℝ≥0∞)⁻¹ + 6⁻¹ = 3⁻¹ :=
  exponent_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem four_four : (4:ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ :=
  exponent_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem six_three : (6:ℝ≥0∞)⁻¹ + 3⁻¹ = 2⁻¹ :=
  exponent_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem three_six : (3:ℝ≥0∞)⁻¹ + 6⁻¹ = 2⁻¹ := (add_comm _ _).trans six_three
/-- A factor in `L^∞` preserves the exponent. -/
theorem top_add (r : ℝ≥0∞) : (⊤:ℝ≥0∞)⁻¹ + r⁻¹ = r⁻¹ := by rw [ENNReal.inv_top,zero_add]

end Exponent

/-- The leaf belongs to a datum for the temporal estimate. -/
abbrev SpatialLeaf.Temporal (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : Prop :=
  TemporalDatum x.h x.K x.chart x.B Λ m x.η

namespace FamilyArray

variable (u : ι → SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m)

/-- The factor `x` of the reduced equation. -/
def part (x : Factor) : FamilyArray u x.Index :=
  ⟨fun i => array (u i).C x,fun i => array_smooth (u i).C x⟩

/-- The array `A₀`. -/
def temporal : FamilyArray u (Unit × Fin 4 × Fin 4) :=
  ⟨fun i => (u i).A₀,fun i => (u i).smooth_A₀⟩

/-- The unknown `v = (dTn,Tq)`. -/
def unknown : FamilyArray u TemporalIndex :=
  ⟨fun i => temporalVector (u i).C,fun i => temporalVector_smooth (u i).C⟩

/-- The boost `v_b = dTn`. -/
def boosts : FamilyArray u (Fin 3) :=
  ⟨fun i => boostField (u i).C,fun i => boostField_smooth (u i).C⟩

section Points

private theorem le_of_squares {x a b c d z : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h : x ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) (h₁ : a ≤ z) (h₂ : b ≤ z)
    (h₃ : c ≤ z) (h₄ : d ≤ z) : x ≤ 2 * z := by
  refine le_of_sq_le_sq ?_ (mul_nonneg zero_le_two hz)
  have := pow_le_pow_left₀ ha h₁ 2
  have := pow_le_pow_left₀ hb h₂ 2
  have := pow_le_pow_left₀ hc h₃ 2
  have := pow_le_pow_left₀ hd h₄ 2
  linarith

variable (j : ℕ) (p : ℝ≥0∞)

theorem temporal_part : (part u .temporal).row p j ≲ (temporal u).row p (j + 1) := by
  have h : (part u .temporal).point j ≲ (temporal u).grad.point j := point_le 1 fun i q => by
    rw [one_mul]
    exact (array_jets (u i).C j q).1.le
  rw [← grad_row]
  exact row_of_point h p

theorem first_part : (part u .first).row p j ≲ fun i => (u i).jets p j (u i).allZ :=
  row_of_point (V := ⟨fun i => (u i).allZ,fun i => (u i).smooth_allZ⟩)
    (point_le 2 fun i q => by
      have h₁ := (u i).jet_joined (u i).R (joined (u i).TA (joined (Recovery.grad (u i).C (u i).A)
        (joined (Recovery.grad (u i).C (u i).A₀) (joined (jet (u i).C 2 (u i).B')
          (Recovery.grad (u i).C (u i).TB))))) j q
      have h₂ := (u i).jet_joined (u i).TA (joined (Recovery.grad (u i).C (u i).A)
        (joined (Recovery.grad (u i).C (u i).A₀) (joined (jet (u i).C 2 (u i).B')
          (Recovery.grad (u i).C (u i).TB)))) j q
      have h₃ := (u i).jet_joined (Recovery.grad (u i).C (u i).A)
        (joined (Recovery.grad (u i).C (u i).A₀) (joined (jet (u i).C 2 (u i).B')
          (Recovery.grad (u i).C (u i).TB))) j q
      have h₄ := (u i).jet_joined (Recovery.grad (u i).C (u i).A₀)
        (joined (jet (u i).C 2 (u i).B') (Recovery.grad (u i).C (u i).TB)) j q
      exact le_of_squares (arrayNorm_nonneg _) (arrayNorm_nonneg _) (arrayNorm_nonneg _)
        (arrayNorm_nonneg _) (arrayNorm_nonneg _) (array_jets (u i).C j q).2.1 h₁.2.1
        (h₂.2.1.trans h₁.2.2) (h₃.2.1.trans (h₂.2.2.trans h₁.2.2))
        (h₄.2.1.trans (h₃.2.2.trans (h₂.2.2.trans h₁.2.2)))) p

theorem conn_part : (part u .conn).row p j ≲ fun i => (u i).jets p j (u i).bothH :=
  row_of_point (V := ⟨fun i => (u i).bothH,fun i => (u i).smooth_bothH⟩)
    (point_le 2 fun i q => by
      have h₁ := (u i).jet_joined (u i).firstX (u i).secondY j q
      have h₂ := (u i).jet_joined (u i).A (joined (u i).a (Recovery.grad (u i).C (u i).B')) j q
      have h₃ := (u i).jet_joined (u i).A₀ (u i).TB j q
      have h := (array_jets (u i).C j q).2.2.1
      exact le_of_squares (arrayNorm_nonneg _) (arrayNorm_nonneg _) (arrayNorm_nonneg _)
        le_rfl le_rfl (h.trans (by ring)) (h₂.2.1.trans h₁.2.1) (h₃.2.1.trans h₁.2.2)
        (arrayNorm_nonneg _) (arrayNorm_nonneg _)) p

theorem tag_part : (part u .tag).row p j ≲ fun i => (u i).jets p j (u i).firstX :=
  row_of_point (V := ⟨fun i => (u i).firstX,fun i => (u i).smooth_firstX⟩)
    (point_le 2 fun i q => by
      have h₁ := (u i).jet_joined (u i).A (joined (u i).a (Recovery.grad (u i).C (u i).B')) j q
      have h₂ := (u i).jet_joined (u i).a (Recovery.grad (u i).C (u i).B') j q
      have h := (array_jets (u i).C j q).2.2.2.1
      exact le_of_squares (arrayNorm_nonneg _) (arrayNorm_nonneg _) (arrayNorm_nonneg _)
        le_rfl le_rfl (h.trans (by ring)) h₁.2.1 (h₂.2.1.trans h₁.2.2)
        (arrayNorm_nonneg _) (arrayNorm_nonneg _)) p

private theorem joined_squares {κ κ' : Type*} [Fintype κ] [Fintype κ'] (U : FamilyArray u κ)
    (V : FamilyArray u κ') (i : ι) (q : (u i).M) {x : ℝ} (hx : 0 ≤ x)
    (h : x ^ 2 = arrayNorm (jet (u i).C j (U.val i) q) ^ 2 +
      arrayNorm (jet (u i).C j (V.val i) q) ^ 2) :
    x ≤ 1 * arrayNorm (jet (u i).C j ((U.join V).val i) q) := by
  have hs : arrayNorm (jet (u i).C j (joined (U.val i) (V.val i)) q) ^ 2 =
      arrayNorm (jet (u i).C j (U.val i) q) ^ 2 + arrayNorm (jet (u i).C j (V.val i) q) ^ 2 :=
    words_sum (u i).C _ (joined (U.val i) (V.val i)) q
  rw [one_mul]
  exact ((sq_eq_sq₀ hx (arrayNorm_nonneg _)).mp (h.trans hs.symm)).le

/-- The bounds of `H` and `U` by the jets of their parts. -/
theorem parts_le {G : ι → ℝ≥0∞} (hp : 1 ≤ p) (h₁ : (fun i => (u i).jets p j (u i).A) ≲ G) :
    ((fun i => (u i).jets p j (u i).A₀) ≲ G → (part u .conn).row p j ≲ G) ∧
    ((fun i => (u i).jets p j (u i).a) ≲ G → (part u .tag).row p j ≲ G) := by
  let a : FamilyArray u (Fin 3) := ⟨fun i => (u i).a,fun i => (u i).smooth_a⟩
  have hc : (part u .conn).point j ≲ ((connection u).join (temporal u)).point j :=
    point_le 1 fun i q => joined_squares u j (connection u) (temporal u) i q (arrayNorm_nonneg _)
      (array_jets (u i).C j q).2.2.1
  have ht : (part u .tag).point j ≲ ((connection u).join a).point j :=
    point_le 1 fun i q => joined_squares u j (connection u) a i q (arrayNorm_nonneg _)
      (array_jets (u i).C j q).2.2.2.1
  exact ⟨fun h₂ => (row_of_point hc p).trans (join_row (V := temporal u) hp h₁ h₂),
    fun h₂ => (row_of_point ht p).trans (join_row (V := a) hp h₁ h₂)⟩

theorem vector_part : (part u .vel).row p j = (unknown u).row p j ∧
    (part u .dvel).row p j = (unknown u).row p (j + 1) ∧
    (part u .boost).row p j = (boosts u).row p j := by
  refine ⟨funext fun i => congrArg ((u i).jets p j) (funext fun q => ?_),?_,
    funext fun i => congrArg ((u i).jets p j) (funext fun q => funext fun a => ?_)⟩
  · exact congrFun (array_jets (u i).C 0 q).2.2.2.2.1 q
  · rw [← grad_row]
    exact funext fun i => congrArg ((u i).jets p j) (funext fun q =>
      congrFun (array_jets (u i).C 0 q).2.2.2.2.2.1 q)
  · exact (array_entries (u i).C q 0 a 0 0 0 0 (.inl 0)).2.2.2.2.2.2.2.2.2.2.2

end Points

/-! ### Rows -/

section Rows

open SpatialLeaf

variable {p : ℝ≥0∞} {j : ℕ}

theorem zero_row : (fun i => (u i).Q 0) ≲ fun i => ENNReal.ofReal (u i).η :=
  .of_real Λ.zero fun i => (u i).datum.budget_zero.trans_eq
    (ENNReal.ofReal_mul (zero_le_one.trans Λ.one_le_zero))

theorem temporal_low (hm : 1 ≤ m) : (part u .temporal).row 3 0 ≲
    fun i => ENNReal.ofReal (u i).η :=
  (temporal_part u 0 3).trans (((temporal_three hm (Nat.zero_le m)).comp u).trans (zero_row u))

theorem conn_low (hp : p ∈ [(4:ℝ≥0∞),6]) : (part u .conn).row p 0 ≲
    fun i => ENNReal.ofReal (u i).η := by
  have h₁ : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.norm p x.A) ≲
      fun x => ENNReal.ofReal x.η := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    exacts [A_four,A_low (by simp)]
  have hp' : 1 ≤ p := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  exact (parts_le u 0 p hp' (.le_of (fun i => ((u i).jets_zero p _).le) (h₁.comp u))).1
    (.le_of (fun i => ((u i).jets_zero p _).le) ((A₀_low hp).comp u))

section Orders

variable (hm : 1 ≤ m)
include hm

theorem conn_six (hj : j ≤ m) : (part u .conn).row 6 j ≲ fun i => (u i).Q j :=
  (conn_part u j 6).trans ((bothH_six hm hj).comp u)

theorem conn_two (hj : j ≤ m) : (part u .conn).row 2 (j + 1) ≲ fun i => (u i).Q j :=
  (conn_part u (j + 1) 2).trans ((bothH_two hm hj).comp u)

theorem conn_top (hj : j < m) : (part u .conn).row ⊤ j ≲ fun i => (u i).Q (j + 1) :=
  (conn_part u j ⊤).trans ((bothH_top hm hj).comp u)

theorem tag_six (hj : j ≤ m) : (part u .tag).row 6 j ≲ fun i => (u i).Q j :=
  (tag_part u j 6).trans ((firstX_six hm hj).comp u)

omit hm in
theorem tag_three (hj : j ≤ m) : (part u .tag).row 3 j ≲ fun i => (u i).Q j :=
  (tag_part u j 3).trans ((firstX_three hj).comp u)

theorem first_two (hj : j ≤ m) : (part u .first).row 2 j ≲ fun i => (u i).Q j :=
  (first_part u j 2).trans ((allZ_two hm hj).comp u)

theorem first_three (hj : j < m) : (part u .first).row 3 j ≲ fun i => (u i).Q (j + 1) :=
  (first_part u j 3).trans ((allZ_three hm hj).comp u)

theorem first_six (hj : j < m) : (part u .first).row 6 j ≲ fun i => (u i).Q (j + 1) :=
  (first_part u j 6).trans ((allZ_six hm hj).comp u)

end Orders

variable (hu : ∀ i, (u i).Temporal)
include hu

theorem tag_low (hm : 1 ≤ m) (hp : p ∈ [(2:ℝ≥0∞),3,6]) : (part u .tag).row p 0 ≲
    fun i => ENNReal.ofReal (u i).η := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl
  · refine (parts_le u 0 2 (by norm_num) (.le_of (fun i => ((u i).jets_zero 2 _).le)
      ((A_low (by simp)).comp u))).2 (.of_real Λ.zero fun i => ?_)
    rw [← ENNReal.ofReal_mul (zero_le_one.trans Λ.one_le_zero),SpatialLeaf.jets_zero]
    exact (hu i).acceleration (u i).s
  · exact (tag_three u (Nat.zero_le m)).trans (zero_row u)
  · exact (tag_six u hm (Nat.zero_le m)).trans (zero_row u)

theorem boost_low (hp : p ∈ [(2:ℝ≥0∞),3]) : (boosts u).row p 0 ≲
    fun i => ENNReal.ofReal (u i).η := .of_real Λ.zero fun i => by
  rw [← ENNReal.ofReal_mul (zero_le_one.trans Λ.one_le_zero),row_zero]
  exact (((u i).h.over (u i).K).slice_le_meet hp _).trans ((hu i).boost (u i).s)

end Rows

/-! ### Evaluated tables -/

section Tables

variable {u} {κ : Type*} {rows : List (List Factor)}

/-- The values of a finite family of tables. -/
def evaluated (u : ι → SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) (c : κ → Entry rows → ℝ[T;T⁻¹]) :
    FamilyArray u κ :=
  ⟨fun i q z => reduced (u i).C (c z) q,fun i z => reduced_smooth (u i).C (c z)⟩

theorem evaluated_val (u : ι → SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) (c : κ → Entry rows → ℝ[T;T⁻¹])
    (i : ι) (z : κ) : (fun q => (evaluated u c).val i q z) = reduced (u i).C (c z) := rfl

/-- The product of the lengths of the factors in a row. -/
def rowPoint (u : ι → SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) (W : List Factor) (z : Σ i, (u i).leaf) :
    ℝ≥0∞ := (W.map fun x => (part u x).point 0 z).prod

theorem rowPoint_cons (x : Factor) (W : List Factor) : rowPoint u (x :: W) = fun z =>
    (part u x).point 0 z * rowPoint u W z := funext fun _ => List.prod_cons

theorem rowPoint_regular (W : List Factor) : Regular (rowPoint u W) := by
  induction W with
  | nil => exact fun i => measurable_const
  | cons x W ih => exact rowPoint_cons x W ▸ ((part u x).point_regular 0).mul ih

theorem rowPoint_eq (W : List Factor) (i : ι) (y : (u i).leaf) : rowPoint u W ⟨i,y⟩ =
    ENNReal.ofReal (∏ l, arrayNorm (array (u i).C (W.get l) ((u i).map y))) := by
  have h : rowPoint u W ⟨i,y⟩ = ∏ l, (part u (W.get l)).point 0 ⟨i,y⟩ := by
    rw [rowPoint,← List.prod_ofFn]
    refine congrArg List.prod ?_
    conv_lhs => rw [← List.ofFn_get W]
    exact List.map_ofFn
  rw [h,ENNReal.ofReal_prod_of_nonneg fun l _ => arrayNorm_nonneg _]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [point_eq,jet_zero]
  rfl

section Products

variable {x y z w : Factor} {p q s v r : ℝ≥0∞} {F F' F'' F₃ G : ι → ℝ≥0∞}
  (h₁ : (part u x).row p 0 ≲ F) (h₂ : (part u y).row q 0 ≲ F')

private theorem rowPoint_nil (z : Σ i, (u i).leaf) : rowPoint u [] z = 1 := List.prod_nil

include h₁ h₂

theorem row_two (hr : p⁻¹ + q⁻¹ = r⁻¹) (hG : (fun i => F i * F' i) ≲ G) :
    size (fun i => (u i).measure) r (rowPoint u [x,y]) ≲ G := by
  rw [← size_point] at h₁ h₂
  simp only [rowPoint_cons,rowPoint_nil,mul_one]
  exact (Leafwise.size_mul hr (point_regular _ 0) (point_regular _ 0) h₁ h₂).trans hG

theorem row_three (hr : p⁻¹ + q⁻¹ + s⁻¹ = r⁻¹) (h₃ : (part u z).row s 0 ≲ F'')
    (hG : (fun i => F i * F' i * F'' i) ≲ G) :
    size (fun i => (u i).measure) r (rowPoint u [x,y,z]) ≲ G := by
  rw [← size_point] at h₁ h₂ h₃
  simp only [rowPoint_cons,rowPoint_nil,mul_one,← mul_assoc]
  exact (Leafwise.size_mul_three hr (point_regular _ 0) (point_regular _ 0) (point_regular _ 0)
    h₁ h₂ h₃).trans hG

theorem row_four (hr : p⁻¹ + q⁻¹ + s⁻¹ + v⁻¹ = r⁻¹) (h₃ : (part u z).row s 0 ≲ F'')
    (h₄ : (part u w).row v 0 ≲ F₃) (hG : (fun i => F i * F' i * F'' i * F₃ i) ≲ G) :
    size (fun i => (u i).measure) r (rowPoint u [x,y,z,w]) ≲ G := by
  rw [← size_point] at h₁ h₂ h₃ h₄
  simp only [rowPoint_cons,rowPoint_nil,mul_one,← mul_assoc]
  exact (Leafwise.size_mul_four hr (point_regular _ 0) (point_regular _ 0) (point_regular _ 0)
    (point_regular _ 0) h₁ h₂ h₃ h₄).trans hG

end Products

variable [Fintype κ]
  (hn : ∀ i (y : (u i).leaf), lapse (u i).I (u i).g (u i).t ((u i).map y) ∈ Icc (1/2) (3/2))
include hn

theorem evaluated_point (c : κ → Entry rows → ℝ[T;T⁻¹]) : (evaluated u c).point 0 ≲
    fun z => ∑ k, rowPoint u (rows.get k) z := by
  let K : ℝ := ∑ z, ∑ k, ∑ a, bound (c z ⟨k,a⟩)
  refine .of_real K fun ⟨i,y⟩ => ?_
  let P (k : Fin rows.length) : ℝ :=
    ∏ l, arrayNorm (array (u i).C ((rows.get k).get l) ((u i).map y))
  have hP (k : Fin rows.length) : 0 ≤ P k := Finset.prod_nonneg fun _ _ => arrayNorm_nonneg _
  have hb (z : κ) (k : Fin rows.length) : 0 ≤ ∑ a, bound (c z ⟨k,a⟩) :=
    Finset.sum_nonneg fun _ _ => bound_nonneg _
  have hK (z : κ) (k : Fin rows.length) : ∑ a, bound (c z ⟨k,a⟩) ≤ ∑ k, ∑ a, bound (c z ⟨k,a⟩) :=
    Finset.single_le_sum (f := fun k => ∑ a, bound (c z ⟨k,a⟩)) (fun k _ => hb z k)
      (Finset.mem_univ k)
  have h : arrayNorm ((evaluated u c).val i ((u i).map y)) ≤ K * ∑ k, P k := by
    refine (Strategy.norm_le_sum _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun z _ => (reduced_le (u i).C (c z) (hn i y)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hK z k) (hP k)
  rw [point_eq,jet_zero]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun k _ => hb z k),
    ENNReal.ofReal_sum_of_nonneg fun k _ => hP k]
  exact congrArg (ENNReal.ofReal K * ·) (Finset.sum_congr rfl fun k _ => (rowPoint_eq _ i y).symm)

/-- The bound of an evaluated table by its rows. -/
theorem evaluated_row {G : ι → ℝ≥0∞} {r : ℝ≥0∞} (hr : 1 ≤ r) (c : κ → Entry rows → ℝ[T;T⁻¹])
    (h : ∀ W ∈ rows, size (fun i => (u i).measure) r (rowPoint u W) ≲ G) :
    (evaluated u c).row r 0 ≲ G := by
  rw [← size_point]
  have hs : Regular fun z => ∑ k, rowPoint u (rows.get k) z :=
    Regular.sum _ fun k _ => rowPoint_regular (rows.get k)
  exact (Leafwise.size_mono hs (evaluated_point hn c) r).trans (Leafwise.size_sum hr _
    (fun k _ => rowPoint_regular (rows.get k)) fun k _ => h _ (List.get_mem rows k))

end Tables

end FamilyArray

end Curvature.Recovery
