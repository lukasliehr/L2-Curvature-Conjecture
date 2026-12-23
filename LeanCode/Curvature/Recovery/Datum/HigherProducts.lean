import Curvature.Recovery.Datum.QuadraticTime

/-!
# The higher products in the differentiated forcing

Lemma `st:fd178-1:higher`. Three factors, among them the exceptional one if it is present, are taken
in `L⁶` and the others in `L^∞`. A factor of the degree `u` then has a bound by `X_{u-1}` if it is
chosen and by `X_u` otherwise, so that the orders add up to at most `m`. Only the exceptional factor
uses `L²` in time, and the product calculus gives the bound `C η X_m`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology Pointwise Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery.ForcingModel

open DivCurl (arrayNorm)
open Generators (Field higherProducts)
open Optical.FixedFace (Dominated)

variable {κ : ForcingConstants} {m : ℕ}

instance : Finite Field :=
  Finite.of_injective (β := Fin 8) (fun
    | .A => 0 | .A₀ => 1 | .TB => 2 | .R => 3 | .TA => 4 | .TA₀ => 5 | .TTB => 6 | .B => 7) (by
    intro a b h
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide))

/-! ### One factor -/

/-- The time exponent of a factor: `2` for the exceptional factors and `∞` for the others. -/
def timeExponent (φ : Field) : ℝ≥0∞ := if φ.exceptional then 2 else ⊤

/-- The factors `d^h φ` of the degree table. -/
def factorSet (φ : Field) (h : ℕ) (x : ForcingModel.{u₁,u₂,u₃} κ m) : Set (x.M → ℝ) :=
  Generators.jets x.C h (φ.entries x.C x.B.B)

/-- A nonnegative function which bounds the members of the set, with its mixed norm -/
def FactorBound (q p : ℝ≥0∞) (S : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, Set (x.M → ℝ)) (i : ℕ) :
    Prop :=
  ∃ L : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ℝ,
    LengthBound q p L (fun x => x.X' i) ∧ ∀ x, ∀ F ∈ S x, ∀ y, |F y| ≤ L x y

/-- A chosen factor of the degree `i + 1` in `L⁶` -/
theorem chosen_row {φ : Field} {h i : ℕ} (hB : φ = .B → 1 ≤ h) (hd : φ.degree + h = i + 1)
    (hi : i ≤ m) :
    FactorBound (timeExponent φ) 6 (factorSet.{u₁,u₂,u₃} (κ := κ) (m := m) φ h) i := by
  cases φ
  case A =>
    obtain rfl : h = i := by simpa [Field.degree,add_comm] using hd
    exact ⟨_,(A_six hi).length (fun x => x.smooth_A) fun _ => le_rfl,
      fun x => (space_entries x).jets⟩
  case A₀ =>
    obtain rfl : h = i := by simpa [Field.degree,add_comm] using hd
    exact ⟨_,(A₀_six hi).length (fun x => x.smooth_A₀) fun _ => le_rfl,
      fun x => (time_entries x).jets⟩
  case TB =>
    obtain rfl : h = i := by simpa [Field.degree,add_comm] using hd
    exact ⟨_,(TB_six hi).length (fun x => x.smooth_TB) fun _ => le_rfl,
      fun x => (triple_entries x).time.jets⟩
  case R =>
    obtain rfl : i = h + 1 := by simp only [Field.degree] at hd; omega
    exact ⟨_,(R_six hi).length (fun x => x.smooth_R) fun _ => le_rfl,fun x => curvature_jets x⟩
  case TA =>
    obtain rfl : i = h + 1 := by simp only [Field.degree] at hd; omega
    exact ⟨_,(TA_six hi).length (fun x => x.smooth_TA) fun _ => le_rfl,
      fun x => (space_entries x).time.jets⟩
  case TA₀ =>
    obtain rfl : i = h + 1 := by simp only [Field.degree] at hd; omega
    exact ⟨_,(TA₀_row h).length fun x => x.smooth_TA₀,fun x => (time_entries x).time.jets⟩
  case TTB =>
    obtain rfl : i = h + 1 := by simp only [Field.degree] at hd; omega
    exact ⟨_,((TTB_six hi).weaken fun x => x.H_le_X _).length fun x => x.smooth_TTB,
      fun x => (triple_entries x).time.time.jets⟩
  case B =>
    obtain rfl : h = i + 1 := by simpa [Field.degree] using hd
    exact ⟨_,(B_six hi).length (fun x => x.smooth_B') fun _ => le_rfl,
      fun x => (triple_entries x).jets⟩

/-- Another factor of the degree `i` in `L^∞` -/
theorem other_row {φ : Field} {h i : ℕ} (hB : φ = .B → 1 ≤ h) (hd : φ.degree + h = i)
    (he : φ.exceptional = false) (hi : i ≤ m) :
    FactorBound (timeExponent φ) ⊤ (factorSet.{u₁,u₂,u₃} (κ := κ) (m := m) φ h) i := by
  subst hd
  cases φ
  case A =>
    exact ⟨_,(A_top (by simpa [Field.degree,add_comm] using hi)).length (fun x => x.smooth_A)
      fun x => (congrArg x.H' (add_comm _ _)).le,fun x => (space_entries x).jets⟩
  case A₀ =>
    exact ⟨_,(A₀_top (by simpa [Field.degree,add_comm] using hi)).length (fun x => x.smooth_A₀)
      fun x => (congrArg x.H' (add_comm _ _)).le,fun x => (time_entries x).jets⟩
  case TB =>
    exact ⟨_,(TB_top (by simpa [Field.degree,add_comm] using hi)).length (fun x => x.smooth_TB)
      fun x => (congrArg x.H' (add_comm _ _)).le,fun x => (triple_entries x).time.jets⟩
  case R =>
    exact ⟨_,(R_top (by simpa [Field.degree,add_comm] using hi)).length (fun x => x.smooth_R)
      fun x => (congrArg x.H' (add_comm _ _)).le,fun x => curvature_jets x⟩
  case TA =>
    exact ⟨_,(TA_top (by simpa [Field.degree,add_comm] using hi)).length (fun x => x.smooth_TA)
      fun x => (congrArg x.H' (add_comm _ _)).le,fun x => (space_entries x).time.jets⟩
  case TA₀ => exact absurd he (by decide)
  case TTB => exact absurd he (by decide)
  case B =>
    obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le' (hB rfl)
    exact ⟨_,(B_top (by simpa [Field.degree] using hi)).length (fun x => x.smooth_B')
      fun x => (congrArg x.H' (zero_add _)).ge,fun x => (triple_entries x).jets⟩

theorem degree_pos {φ : Field} {h : ℕ} (hB : φ = .B → 1 ≤ h) : 1 ≤ φ.degree + h := by
  cases φ
  case B => exact (hB rfl).trans le_add_self
  all_goals exact Nat.le_add_right_of_le (by decide)

/-! ### The product -/

/-- The products of `b` scalar factors `d^(h k) (φ k)` of the degree table -/
def factorProduct {b : ℕ} (φ : Fin b → Field) (h : Fin b → ℕ) (x : ForcingModel.{u₁,u₂,u₃} κ m) :
    Set (x.M → ℝ) :=
  {F | ∃ f : Fin b → x.M → ℝ, (∀ k, f k ∈ factorSet (φ k) (h k) x) ∧ F = ∏ k, f k}

/-- The estimate for a fixed choice of the fields and of the orders -/
theorem factor_product {b : ℕ} (hb : 3 ≤ b) {φ : Fin b → Field} {h : Fin b → ℕ}
    (hB : ∀ k, φ k = .B → 1 ≤ h k) (hd : ∑ k, ((φ k).degree + h k) ≤ m + 3)
    (he : ∀ k l, (φ k).exceptional → (φ l).exceptional → k = l) :
    ProductBound (factorProduct.{u₁,u₂,u₃} (κ := κ) (m := m) φ h) := by
  classical
  have hu (k : Fin b) := degree_pos (hB k)
  -- the three chosen factors
  obtain ⟨T,hT,hT₃⟩ : ∃ T : Finset (Fin b),
      (Finset.univ.filter fun k => (φ k).exceptional) ⊆ T ∧ T.card = 3 := by
    obtain ⟨T,h₁,-,h₃⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ (Finset.univ.filter fun k => (φ k).exceptional)) (n := 3)
      ((Finset.card_le_one.mpr fun k hk l hl => he k l (Finset.mem_filter.mp hk).2
        (Finset.mem_filter.mp hl).2).trans (by norm_num)) (by simpa using hb)
    exact ⟨T,h₁,h₃⟩
  set i : Fin b → ℕ := fun k => (φ k).degree + h k - if k ∈ T then 1 else 0 with hi
  have hsum : ∑ k, i k + 3 = ∑ k, ((φ k).degree + h k) := by
    have hc : ∑ k, (if k ∈ T then 1 else 0) = 3 := by simp [hT₃]
    rw [← hc,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel ?_
    split_ifs
    exacts [hu k,Nat.zero_le _]
  have him (k : Fin b) : i k ≤ m :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans (by omega)
  have key (k : Fin b) : FactorBound (timeExponent (φ k)) (if k ∈ T then 6 else ⊤)
      (factorSet.{u₁,u₂,u₃} (κ := κ) (m := m) (φ k) (h k)) (i k) := by
    by_cases hk : k ∈ T
    · rw [if_pos hk]
      refine chosen_row (hB k) ?_ (him k)
      have := hu k
      simp only [hi,if_pos hk]
      omega
    · rw [if_neg hk]
      refine other_row (hB k) (by simp only [hi,if_neg hk,Nat.sub_zero]) ?_ (him k)
      exact Bool.eq_false_iff.mpr fun h' => hk (hT (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩))
  choose L hL hS using key
  refine .of_lengths (by omega) (L := L) ?_ (fun k => ?_) (fun k l hk hl => ?_) (by omega) hL ?_
  · have hs : ∑ k, (if k ∈ T then (6:ℝ≥0∞) else ⊤)⁻¹ = ∑ k ∈ T, (6:ℝ≥0∞)⁻¹ := by
      rw [← Finset.univ_inter T,← Finset.sum_ite_mem]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.univ_inter]
      split_ifs <;> simp
    rw [hs,Finset.sum_const,hT₃,nsmul_eq_mul]
    rw [show (6:ℝ≥0∞) = 3 * 2 by norm_num,ENNReal.mul_inv (by simp) (by simp),← mul_assoc]
    rw [Nat.cast_ofNat,ENNReal.mul_inv_cancel (by simp) (by simp),one_mul]
  · unfold timeExponent
    split_ifs <;> simp
  · have hx (k : Fin b) (hk : timeExponent (φ k) = 2) : (φ k).exceptional := by
      by_contra h'
      simp [timeExponent,h'] at hk
    exact he k l (hx k hk) (hx l hl)
  · rintro x _ ⟨f,hf,rfl⟩ y
    rw [Finset.prod_apply,Finset.abs_prod]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => hS k x _ (hf k) y

/-- **Lemma** `st:fd178-1:higher`. One constant serves all data with the fixed parameters, all
`b ≥ 3` and all scalar factors of the degree table with degree sum at most `m + 3` and at most one
exceptional factor. -/
theorem higher_products (κ : ForcingConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (x : ForcingModel.{u₁,u₂,u₃} κ m) (b : ℕ), 3 ≤ b → ∀ (φ : Fin b → Field) (h : Fin b → ℕ),
      (∀ k, φ k = .B → 1 ≤ h k) → ∑ k, ((φ k).degree + h k) ≤ m + 3 →
      (∀ k l, (φ k).exceptional → (φ l).exceptional → k = l) → ∀ f : Fin b → x.M → ℝ,
      (∀ k, f k ∈ Generators.jets x.C (h k) ((φ k).entries x.C x.B.B)) →
      x.leaves.bulk (single (∏ k, f k)) ≤ ENNReal.ofReal c * (ENNReal.ofReal x.η * x.X' m) := by
  have key := ProductBound.iUnion (κ := κ) (m := m)
    fun a : {a : Σ b : Fin (m + 4), (Fin b → Field) × (Fin b → Fin (m + 4)) // 3 ≤ a.1.val ∧
      (∀ k, a.2.1 k = .B → 1 ≤ (a.2.2 k).val) ∧ ∑ k, ((a.2.1 k).degree + (a.2.2 k).val) ≤ m + 3 ∧
      ∀ k l, (a.2.1 k).exceptional → (a.2.1 l).exceptional → k = l} =>
    factor_product.{u₁,u₂,u₃} (κ := κ) a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
  obtain ⟨c,h₁,hc⟩ := key
  refine ⟨c,h₁,fun x b hb φ h hB hd he f hf => hc x _ (mem_iUnion.mpr ?_)⟩
  have hu (k : Fin b) := degree_pos (hB k)
  have hb' : b ≤ m + 3 := by
    refine le_trans ?_ hd
    simpa using Finset.card_nsmul_le_sum Finset.univ (fun k => (φ k).degree + h k) 1 fun k _ => hu k
  have hh (k : Fin b) : h k ≤ m + 3 :=
    (Nat.le_add_left _ _).trans ((Finset.single_le_sum (f := fun k => (φ k).degree + h k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans hd)
  exact ⟨⟨⟨⟨b,by omega⟩,φ,fun k => ⟨h k,by have := hh k; omega⟩⟩,hb,hB,hd,he⟩,f,hf,rfl⟩

/-- Two different positions with the property count at least twice. -/
theorem two_le_count {α : Type*} (L : List α) (p : α → Bool) {k l : Fin L.length} (hkl : k ≠ l)
    (hk : p (L.get k)) (hl : p (L.get l)) : 2 ≤ L.countP p := by
  classical
  have h : L.countP p = ((List.finRange L.length).filter (p ∘ L.get)).length := by
    conv_lhs => rw [← List.ofFn_get L,List.ofFn_eq_map]
    rw [List.countP_map,List.countP_eq_length_filter]
  rw [h,← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),← Finset.card_pair hkl]
  refine Finset.card_le_card fun j hj => ?_
  rw [List.mem_toFinset,List.mem_filter]
  rcases Finset.mem_insert.mp hj with rfl | hj
  · exact ⟨List.mem_finRange _,hk⟩
  · obtain rfl := Finset.mem_singleton.mp hj
    exact ⟨List.mem_finRange _,hl⟩

/-- The higher products among the generators (T) -/
theorem higher_generators (κ : ForcingConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, ∀ F ∈ higherProducts x.C x.B.B m,
      x.leaves.bulk (single F) ≤ ENNReal.ofReal c * (ENNReal.ofReal x.η * x.X' m) := by
  obtain ⟨c,h₁,hc⟩ := higher_products.{u₁,u₂,u₃} κ m
  refine ⟨c,h₁,fun x F hF => ?_⟩
  obtain ⟨L,h₃,hB,hd,he,hF⟩ := hF
  rw [← List.ofFn_get L,List.map_ofFn,Set.mem_prod_list_ofFn] at hF
  obtain ⟨f,rfl⟩ := hF
  rw [List.prod_ofFn]
  refine hc x L.length h₃ (fun k => (L.get k).1) (fun k => (L.get k).2)
    (fun k => hB _ (L.get_mem k)) ?_ (fun k l hk hl => ?_) (fun k => f k) fun k => (f k).2
  · refine le_of_eq (Eq.trans ?_ hd)
    conv_rhs => rw [← List.ofFn_get L,List.map_ofFn,List.sum_ofFn]
    rfl
  · by_contra hkl
    exact absurd (two_le_count L (fun x => x.1.exceptional) hkl hk hl) (by omega)

end Curvature.Recovery.ForcingModel
