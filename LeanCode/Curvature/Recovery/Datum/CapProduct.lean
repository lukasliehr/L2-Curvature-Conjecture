import Curvature.Recovery.Datum.Model
import Curvature.Recovery.Order.Weights

/-!
# Product estimate from cap indices

Lemma `st:fd178-1:balance`. In a product of `b` factors whose indices have sum at most `j`, either
one index is `j` and the others are zero, or all are below `j` and the interpolated cap budgets
balance. All factors but one are worth a power of `η`, since `D₀ ≤ L η`. The budgets `H_i`, `Z_i`,
`X_i` and `P_i` of the orders `i < m` are bounded by `D_i`, so the estimate applies to products of
factors which are bounded by these budgets.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

namespace Curvature.Recovery.ForcingModel

open Balance (L_le_constant constant)
open Optical.FixedFace (Dominated)
open Sequence.InitialHierarchy (L one_le_L)

variable {κ : ForcingConstants} {m : ℕ}

section Single

variable (x : ForcingModel κ m) {j b : ℕ} {i : Fin b → ℕ}

/-- `D₀ ≤ L η` -/
theorem D_zero : x.D 0 ≤ ENNReal.ofReal (κ.low * x.η) :=
  (le_self_add.trans (le_self_add.trans le_self_add)).trans x.datum.low

/-- The product of cap budgets whose indices have sum at most `j`. -/
theorem lower_product (h₁ : 1 ≤ j) (hj : j ≤ m) (hb : 1 ≤ b) (hi : ∑ k, i k ≤ j) :
    ∏ k, x.D (i k) ≤ ENNReal.ofReal (constant j ^ b) * x.D 0 ^ (b - 1) * x.D j := by
  let s := x.K.start
  let hg := x.C.spatial (x.P.slab.level s)
  let hk := IsometricPullback.regular_of_coarea _ (x.P.slab.leafForm_regular s)
  let d (r : ℕ) : ℝ≥0∞ := Sequence.InitialHierarchy.D hg hk x.η r
  have hf : d j < ⊤ := (x.quantities_lt_top hj).1
  have hr (r : ℕ) (hr : r ≤ j) : d r ≠ ⊤ :=
    ((Sequence.InitialHierarchy.D_mono hg hk x.η hr).trans_lt hf).ne
  have h := leaf_balance hg hk (x.P.slab.complete s) x.datum.positive h₁ hf i hi
  rw [show ((b:ℤ) - 1) = ((b - 1 : ℕ) : ℤ) by omega,zpow_natCast] at h
  have hij (k : Fin b) : i k ≤ j :=
    (Finset.single_le_sum (fun l _ => Nat.zero_le (i l)) (Finset.mem_univ k)).trans hi
  have hp : ∏ k, d (i k) ≠ ⊤ := ENNReal.prod_ne_top fun k _ => hr _ (hij k)
  change ∏ k, d (i k) ≤ ENNReal.ofReal (constant j ^ b) * d 0 ^ (b - 1) * d j
  have hc : 0 ≤ constant j := (zero_le_one.trans (one_le_L j)).trans (L_le_constant j)
  rw [← ENNReal.ofReal_toReal hp,ENNReal.toReal_prod,← ENNReal.ofReal_toReal hf.ne,
    ← ENNReal.ofReal_toReal (hr 0 (Nat.zero_le j)),← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (pow_nonneg hc _),← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hc _)
      (pow_nonneg ENNReal.toReal_nonneg _))]
  refine ENNReal.ofReal_le_ofReal (h.trans ?_)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (pow_nonneg
    ENNReal.toReal_nonneg _)) ENNReal.toReal_nonneg
  exact pow_le_pow_left₀ (zero_le_one.trans (one_le_L j)) (L_le_constant j) b

/-- The product estimate for extended numbers. The number `Y` can be infinite. -/
theorem extended_balance (hj : j ≤ m) {Y : ℝ≥0∞} (hY : x.D j ≤ Y) {c : ℝ} (hc : 1 ≤ c) (hb : 1 ≤ b)
    (hi : ∑ k, i k ≤ j) {a : Fin b → ℝ≥0∞}
    (h₁ : ∀ k, i k < j → a k ≤ ENNReal.ofReal c * x.D (i k))
    (h₂ : ∀ k, i k = j → a k ≤ ENNReal.ofReal c * Y)
    (h₀ : j = 0 → ∀ k, a k ≤ ENNReal.ofReal c * x.D 0) :
    ∏ k, a k ≤ ENNReal.ofReal (c ^ b * κ.low ^ (b - 1) * max 1 (constant j) ^ b *
      x.η ^ (b - 1)) * Y := by
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hl₀ : 0 ≤ κ.low := zero_le_one.trans κ.one_le_low
  have hη := x.datum.positive.le
  have hm₀ : (0:ℝ) ≤ max 1 (constant j) := zero_le_one.trans (le_max_left _ _)
  have hm₁ : 1 ≤ ENNReal.ofReal (max 1 (constant j) ^ b) :=
    ENNReal.one_le_ofReal.mpr (one_le_pow₀ (le_max_left _ _))
  have hbb : b - 1 + 1 = b := Nat.sub_add_cancel hb
  suffices h : ∏ k, a k ≤ ENNReal.ofReal c ^ b *
      (ENNReal.ofReal (max 1 (constant j) ^ b) * x.D 0 ^ (b - 1)) * Y by
    refine h.trans (mul_le_mul_left ?_ _)
    rw [show c ^ b * κ.low ^ (b - 1) * max 1 (constant j) ^ b * x.η ^ (b - 1) =
      c ^ b * (max 1 (constant j) ^ b * (κ.low * x.η) ^ (b - 1)) by rw [mul_pow]; ring,
      ENNReal.ofReal_mul (pow_nonneg hc₀ _),ENNReal.ofReal_mul (pow_nonneg hm₀ _),
      ENNReal.ofReal_pow hc₀,ENNReal.ofReal_pow (mul_nonneg hl₀ hη)]
    exact mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' x.D_zero _) _) _
  have hsum (μ : Fin b) (hμ : i μ = j) (k : Fin b) (hk : k ≠ μ) : i k = 0 := by
    have h := Finset.add_sum_erase Finset.univ i (Finset.mem_univ μ)
    exact Finset.sum_eq_zero_iff.mp (by omega) k (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ k⟩)
  by_cases hlow : j ≠ 0 ∧ ∀ k, i k < j
  · obtain ⟨hj₀,hlt⟩ := hlow
    calc ∏ k, a k ≤ ∏ k, ENNReal.ofReal c * x.D (i k) :=
          Finset.prod_le_prod' fun k _ => h₁ k (hlt k)
      _ = ENNReal.ofReal c ^ b * ∏ k, x.D (i k) := by
          rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin]
      _ ≤ ENNReal.ofReal c ^ b * (ENNReal.ofReal (constant j ^ b) * x.D 0 ^ (b - 1) * x.D j) :=
          mul_le_mul_right (x.lower_product (Nat.one_le_iff_ne_zero.mpr hj₀) hj hb hi) _
      _ ≤ ENNReal.ofReal c ^ b * (ENNReal.ofReal (max 1 (constant j) ^ b) * x.D 0 ^ (b - 1) *
          Y) := by
          refine mul_le_mul_right (mul_le_mul' (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
            hY) _
          exact pow_le_pow_left₀ ((zero_le_one.trans (one_le_L j)).trans (L_le_constant j))
            (le_max_right _ _) b
      _ = _ := by ring
  -- one factor has the index `j` and the others have the index zero
  · obtain ⟨μ,hμ⟩ : ∃ μ, i μ = j := by
      have hij (k : Fin b) : i k ≤ j :=
        (Finset.single_le_sum (fun l _ => Nat.zero_le (i l)) (Finset.mem_univ k)).trans hi
      by_cases hj₀ : j = 0
      · let μ : Fin b := ⟨0,Nat.lt_of_lt_of_le Nat.zero_lt_one hb⟩
        have h := hij μ
        exact ⟨μ,by omega⟩
      · push Not at hlow
        obtain ⟨μ,hμ⟩ := hlow hj₀
        exact ⟨μ,le_antisymm (hij μ) hμ⟩
    have hother (k : Fin b) (hk : k ∈ Finset.univ.erase μ) : a k ≤ ENNReal.ofReal c * x.D 0 := by
      have hz := hsum μ hμ k (Finset.ne_of_mem_erase hk)
      by_cases hj₀ : j = 0
      · exact h₀ hj₀ k
      · exact hz ▸ h₁ k (by omega)
    calc ∏ k, a k = a μ * ∏ k ∈ Finset.univ.erase μ, a k :=
          (Finset.mul_prod_erase Finset.univ a (Finset.mem_univ μ)).symm
      _ ≤ ENNReal.ofReal c * Y * ∏ k ∈ Finset.univ.erase μ, ENNReal.ofReal c * x.D 0 :=
          mul_le_mul' (h₂ μ hμ) (Finset.prod_le_prod' hother)
      _ = ENNReal.ofReal c ^ (b - 1 + 1) * (1 * x.D 0 ^ (b - 1)) * Y := by
          rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ μ),Finset.card_fin,
            mul_pow]
          ring
      _ ≤ _ := by
          rw [hbb]
          exact mul_le_mul_left (mul_le_mul_right (mul_le_mul_left hm₁ _) _) _

/-- **Lemma** `st:fd178-1:balance`. The number of factors does not have to be bounded by `m+3`. The
constant `constant j` is `c_j = (2j+3) 3^{j²/16}`. -/
theorem balance (hj : j ≤ m) {Y : ℝ} (hY : (x.D j).toReal ≤ Y) {c : ℝ} (hc : 1 ≤ c) (hb : 1 ≤ b)
    (hi : ∑ k, i k ≤ j) {a : Fin b → ℝ} (ha : ∀ k, 0 ≤ a k)
    (h₁ : ∀ k, i k < j → a k ≤ c * (x.D (i k)).toReal) (h₂ : ∀ k, i k = j → a k ≤ c * Y)
    (h₀ : j = 0 → ∀ k, a k ≤ c * (x.D 0).toReal) :
    ∏ k, a k ≤ c ^ b * κ.low ^ (b - 1) * max 1 (constant j) ^ b * x.η ^ (b - 1) * Y := by
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hl₀ : 0 ≤ κ.low := zero_le_one.trans κ.one_le_low
  have hη := x.datum.positive.le
  have hm₀ : (0:ℝ) ≤ max 1 (constant j) := zero_le_one.trans (le_max_left _ _)
  have hY₀ : 0 ≤ Y := ENNReal.toReal_nonneg.trans hY
  have hD (r : ℕ) (hr : r ≤ j) : ENNReal.ofReal (c * (x.D r).toReal) =
      ENNReal.ofReal c * x.D r := by
    rw [ENNReal.ofReal_mul hc₀,ENNReal.ofReal_toReal (x.quantities_lt_top (hr.trans hj)).1.ne]
  have h := x.extended_balance (Y := ENNReal.ofReal Y) (a := fun k => ENNReal.ofReal (a k)) hj
    ((ENNReal.le_ofReal_iff_toReal_le (x.quantities_lt_top hj).1.ne hY₀).mpr hY) hc hb hi
    (fun k hk => (ENNReal.ofReal_le_ofReal (h₁ k hk)).trans_eq (hD _ hk.le))
    (fun k hk => (ENNReal.ofReal_le_ofReal (h₂ k hk)).trans_eq (ENNReal.ofReal_mul hc₀))
    (fun hj₀ k => (ENNReal.ofReal_le_ofReal (h₀ hj₀ k)).trans_eq (hD 0 (Nat.zero_le j)))
  rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => ha k,← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

end Single

/-! ### Uniform products -/

/-- Products of factors which are bounded by budgets `F_i` with `F_i ≲ D_i` for `i < m`. The factors
may depend on further data `y` besides the datum `π y`. -/
theorem budget_product {ι : Type*} {π : ι → ForcingModel κ m} {F : ℕ → ForcingModel κ m → ℝ≥0∞}
    {j b : ℕ} {i : Fin b → ℕ} (hF : ∀ r < m, F r ≲ fun x => x.D r) (hD : ∀ x, x.D j ≤ F j x)
    (hj : j ≤ m) (hb : 1 ≤ b) (hi : ∑ k, i k ≤ j) {a : Fin b → ι → ℝ≥0∞}
    (ha : ∀ k, a k ≲ fun y => F (i k) (π y)) :
    (fun y => ∏ k, a k y) ≲ fun y => ENNReal.ofReal (π y).η ^ (b - 1) * F j (π y) := by
  have hij (k : Fin b) : i k ≤ j :=
    (Finset.single_le_sum (fun l _ => Nat.zero_le (i l)) (Finset.mem_univ k)).trans hi
  have hlow (k : Fin b) : ∃ c : ℝ, 1 ≤ c ∧
      (∀ y, a k y ≤ ENNReal.ofReal c * F (i k) (π y)) ∧
      (i k < m → ∀ y, a k y ≤ ENNReal.ofReal c * (π y).D (i k)) := by
    obtain ⟨c,hc,h⟩ := (ha k).bound
    by_cases hk : i k < m
    · obtain ⟨c',hc',h'⟩ := ((ha k).trans ((hF _ hk).comp π)).bound
      refine ⟨max c c',hc.trans (le_max_left _ _),fun y => (h y).trans ?_,fun _ y =>
        (h' y).trans ?_⟩
      · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
      · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _
    · exact ⟨c,hc,h,fun h => absurd h hk⟩
  choose c hc h h' using hlow
  obtain ⟨C,hC⟩ : ∃ C, ∀ k, c k ≤ C := ⟨∑ k, c k,fun k => Finset.single_le_sum
    (fun l _ => zero_le_one.trans (hc l)) (Finset.mem_univ k)⟩
  have hC₁ : 1 ≤ max 1 C := le_max_left _ _
  have hup (k : Fin b) (z : ℝ≥0∞) : ENNReal.ofReal (c k) * z ≤ ENNReal.ofReal (max 1 C) * z :=
    mul_le_mul_left (ENNReal.ofReal_le_ofReal ((hC k).trans (le_max_right _ _))) _
  refine .of_real (max 1 C ^ b * κ.low ^ (b - 1) * max 1 (constant j) ^ b) fun y => ?_
  have hm := (π y).datum.order
  have hl₀ : 0 ≤ κ.low := zero_le_one.trans κ.one_le_low
  have hm₀ : (0:ℝ) ≤ max 1 (constant j) := zero_le_one.trans (le_max_left _ _)
  have hk := (π y).extended_balance hj (hD (π y)) hC₁ hb hi (a := fun k => a k y)
    (fun k hk => (h' k (hk.trans_le hj) y).trans (hup k _))
    (fun k hk => (h k y).trans (hk ▸ hup k _))
    (fun hj₀ k => by
      have hz : i k = 0 := Nat.le_zero.mp (hj₀ ▸ hij k)
      have h := (h' k (by omega) y).trans (hup k _)
      rwa [hz] at h)
  refine hk.trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (π y).datum.positive.le,mul_assoc]

/-! ### The budgets below the top order -/

section Lower

variable {r : ℕ}

private theorem lower_sum (hr : r < m) :
    (fun x : ForcingModel κ m => x.N r + x.energy r + x.signed r) ≲ fun x => x.D r := by
  rcases Nat.eq_zero_or_pos r with rfl | h₁
  · refine .of_real κ.low fun x => ?_
    have h := x.datum.low
    rw [ENNReal.ofReal_mul (zero_le_one.trans κ.one_le_low)] at h
    refine le_trans ?_ (h.trans (mul_le_mul_right (x.eta_le_D 0) _))
    exact add_le_add (add_le_add le_add_self le_rfl) le_rfl
  · exact .of_real (κ.step r) fun x => x.datum.lower r h₁ hr

theorem N_lower (hr : r < m) : (fun x : ForcingModel κ m => x.N r) ≲ fun x => x.D r :=
  .le_of (fun _ => le_self_add.trans le_self_add) (lower_sum hr)

theorem energy_lower (hr : r < m) : (fun x : ForcingModel κ m => x.energy r) ≲ fun x => x.D r :=
  .le_of (fun _ => le_add_self.trans le_self_add) (lower_sum hr)

theorem signed_lower (hr : r < m) : (fun x : ForcingModel κ m => x.signed r) ≲ fun x => x.D r :=
  .le_of (fun _ => le_add_self) (lower_sum hr)

theorem H_lower (hr : r < m) : (fun x : ForcingModel κ m => x.H' r) ≲ fun x => x.D r :=
  (N_lower hr).add (.refl _)

theorem Z_lower (hr : r < m) : (fun x : ForcingModel κ m => x.Z r) ≲ fun x => x.D r :=
  (energy_lower hr).add (H_lower hr)

/-- `V_r ≲ η D_r` for `1 ≤ r < m` -/
theorem V_lower (h₁ : 1 ≤ r) (hr : r < m) : (fun x : ForcingModel κ m => x.V r) ≲
    fun x => ENNReal.ofReal x.η * x.D r := by
  refine .of_real (κ.step r) fun x => ?_
  have h := x.datum.lower_forcing r h₁ hr
  rw [ENNReal.ofReal_mul (zero_le_one.trans (κ.one_le_step r)),mul_assoc] at h
  exact le_self_add.trans h

theorem X_lower (hr : r < m) : (fun x : ForcingModel κ m => x.X' r) ≲ fun x => x.D r := by
  cases r with
  | zero => exact H_lower hr
  | succ r =>
    exact (H_lower hr).add ((V_lower (by omega) hr).le_right fun x =>
      mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr x.datum.small))

end Lower

/-- Products of factors with the budgets `H_i`. -/
theorem H_product {ι : Type*} {π : ι → ForcingModel κ m} {j b : ℕ} {i : Fin b → ℕ} (hj : j ≤ m)
    (hb : 1 ≤ b) (hi : ∑ k, i k ≤ j) {a : Fin b → ι → ℝ≥0∞}
    (ha : ∀ k, a k ≲ fun y => (π y).H' (i k)) :
    (fun y => ∏ k, a k y) ≲ fun y => ENNReal.ofReal (π y).η ^ (b - 1) * (π y).H' j :=
  budget_product (F := fun r x => x.H' r) (fun _ hr => H_lower hr) (fun _ => le_add_self) hj hb hi
    ha

/-- Products of factors with the budgets `X_i`. -/
theorem X_product {ι : Type*} {π : ι → ForcingModel κ m} {j b : ℕ} {i : Fin b → ℕ} (hj : j ≤ m)
    (hb : 1 ≤ b) (hi : ∑ k, i k ≤ j) {a : Fin b → ι → ℝ≥0∞}
    (ha : ∀ k, a k ≲ fun y => (π y).X' (i k)) :
    (fun y => ∏ k, a k y) ≲ fun y => ENNReal.ofReal (π y).η ^ (b - 1) * (π y).X' j :=
  budget_product (F := fun r x => x.X' r) (fun _ hr => X_lower hr)
    (fun x => le_add_self.trans (x.H_le_X j)) hj hb hi ha

end Curvature.Recovery.ForcingModel
