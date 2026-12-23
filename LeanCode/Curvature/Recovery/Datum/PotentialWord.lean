import Mathlib.Combinatorics.Enumerative.Composition
import Curvature.Recovery.Datum.TimeCartan
import Curvature.Recovery.TimeWord.Single

/-!
# Commuting the normal derivative of the potential with spatial words on a leaf

Lemma `st:fd175-1:potential-time-word`. The entries of `d^(m+1)TB - T(d^(m+1)B)` are bounded lists
of the products in the formula for one time letter. The products with one coefficient have the
exponents of a quadratic term. In the others the receiver and two coefficients are taken in `L⁶`
and the remaining coefficients in `L^∞`, and the orders of the weights add up to `m - 1`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery

open Connection (Setting)
open DivCurl (arrayNorm arrayNorm_nonneg)
open LapseWords (Term dW)
open Leafwise (Regular size exponent_two exponent_three)
open Optical.FixedFace (Dominated)
open TimeWord (lapseProducts shiftProducts wordCount time_word)

/-- The bound of a list at a point where its members are bounded. -/
theorem list_enorm_le {M : Type*} {S : Set (M → ℝ)} {N : ℕ} {F : M → ℝ} (hF : F ∈ lists S N 1)
    {p : M} {a : ℝ≥0∞} (h : ∀ u ∈ S, ‖u p‖ₑ ≤ a) : ‖F p‖ₑ ≤ N * a := by
  obtain ⟨r,hr,c,u,hu,hc,rfl⟩ := mem_lists.mp hF
  calc ‖∑ k, c k * u k p‖ₑ ≤ ∑ k, ‖c k * u k p‖ₑ := enorm_sum_le _ _
    _ ≤ ∑ _k : Fin r, a := Finset.sum_le_sum fun k _ => by
        rw [enorm_mul,Real.enorm_eq_ofReal_abs (c k)]
        exact (mul_le_mul' (ENNReal.ofReal_le_one.mpr (hc k)) (h _ (hu k))).trans_eq (one_mul a)
    _ ≤ N * a := by
        rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
        exact mul_le_mul_left (Nat.cast_le.mpr hr) a

theorem array_enorm_le {κ : Type*} [Fintype κ] (v : κ → ℝ) : ‖arrayNorm v‖ₑ ≤ ∑ a, ‖v a‖ₑ := by
  rw [Real.enorm_of_nonneg (arrayNorm_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal (Strategy.norm_le_sum v)).trans_eq ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  exact Finset.sum_congr rfl fun a _ => (Real.enorm_eq_ofReal_abs _).symm

theorem antidiagonal_member {r s m : ℕ} (h : r + s = m) (f : ℕ → ℕ → ℝ≥0∞) :
    f r s ≤ ∑ e ∈ Finset.antidiagonal m, f e.1 e.2 :=
  Finset.single_le_sum (f := fun e : ℕ × ℕ => f e.1 e.2) (fun _ _ => zero_le)
    (Finset.mem_antidiagonal.mpr h : (r,s) ∈ Finset.antidiagonal m)

/-- The triangle inequality for a difference of arrays. -/
theorem array_sub_le {κ : Type*} [Fintype κ] (u v : κ → ℝ) :
    arrayNorm (fun a => u a - v a) ≤ arrayNorm u + arrayNorm v := by
  refine (le_of_eq (congrArg arrayNorm (funext fun a => sub_eq_add_neg _ _))).trans
    ((DivCurl.arrayNorm_add u fun a => -v a).trans_eq ?_)
  simp only [arrayNorm,neg_sq]

namespace SpatialLeaf

variable {Λ : SpatialConstants} {m : ℕ}

/-! ### The products with several coefficients -/

section Long

/-- The weights for a list of orders below `m`. -/
theorem weight_list {L : List ℕ} (h₂ : 2 ≤ L.length) (h₃ : L.length ≤ m + 3) (hs : L.sum ≤ m)
    (hi : ∀ i ∈ L, i < m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => (L.map fun i => x.Q i).prod) ≲ smallSize := by
  have h := (weight_row.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m) h₂ h₃ (i := fun k => L[k.val])
    ((Fin.sum_univ_getElem L).trans_le hs)).2 fun k => hi _ (List.getElem_mem _)
  exact .le_of (fun x => (Fin.prod_univ_fun_getElem L fun i => x.Q i).ge) h

/-- The product of the jets of the joined factors of the orders `b - 1`. -/
def blockProduct (L : List ℕ) (z : Σ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.leaf) : ℝ≥0∞ :=
  (L.map fun b => jetLength (b - 1) bothH z).prod

theorem bothH_regular (i : ℕ) :
    Regular (jetLength i (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.bothH)) :=
  jetLength_regular (fun x => x.smooth_bothH) i

theorem blockProduct_cons (b : ℕ) (L : List ℕ)
    (z : Σ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.leaf) :
    blockProduct (b :: L) z = jetLength (b - 1) bothH z * blockProduct L z := by
  rw [blockProduct,List.map_cons,List.prod_cons,blockProduct]

theorem blockProduct_regular (L : List ℕ) :
    Regular fun z : Σ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.leaf => blockProduct L z := by
  induction L with
  | nil => exact fun _ => measurable_const
  | cons b L ih =>
    simp only [blockProduct_cons]
    exact (bothH_regular _).mul ih

/-- The factors in `L^∞`. -/
theorem blockProduct_top (hm : 1 ≤ m) (L : List ℕ) (h : ∀ b ∈ L, 1 ≤ b ∧ b ≤ m) :
    size (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.measure) ⊤ (fun z => blockProduct L z) ≲
      fun x => (L.map fun b => x.Q b).prod := by
  induction L with
  | nil =>
    refine .of_le fun x => ?_
    rw [size,eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun y => by simp [blockProduct])
  | cons b L ih =>
    obtain ⟨h₁,h₂⟩ := h b List.mem_cons_self
    have ht : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets ⊤ (b - 1) x.bothH) ≲
        fun x => x.Q (b - 1 + 1) := bothH_top hm (by omega)
    rw [Nat.sub_add_cancel h₁] at ht
    simp only [blockProduct_cons,List.map_cons,List.prod_cons]
    exact Leafwise.size_mul (p := ⊤) (q := ⊤) (by simp) (bothH_regular _) (blockProduct_regular L)
      (jets_size ht) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- The products with at least two coefficients. -/
theorem long_product (hm : 1 ≤ m) {L : List ℕ} {s : ℕ} (hL : ∀ b ∈ L, 1 ≤ b)
    (hs : L.sum + s = m + 1) (h₂ : 2 ≤ L.length) :
    size (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.measure) 2
      (fun z => blockProduct L z * jetLength s bothH z) ≲ smallSize := by
  obtain _ | ⟨b₁,_ | ⟨b₂,L⟩⟩ := L
  · simp at h₂
  · simp at h₂
  have h₁ := hL b₁ (by simp)
  have h₃ := hL b₂ (by simp)
  have hL' : ∀ b ∈ L, 1 ≤ b := fun b hb => hL b (by simp [hb])
  have hn := List.length_le_sum_of_one_le L hL'
  simp only [List.sum_cons] at hs
  have hb (b : ℕ) (hb : b ∈ L) : b ≤ L.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) b hb
  have he : (6:ℝ≥0∞)⁻¹ + 6⁻¹ + ⊤⁻¹ + 6⁻¹ = 2⁻¹ := by
    rw [ENNReal.inv_top,add_zero]
    exact exponent_three (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₆ {i : ℕ} (hi : i ≤ m) := jets_size (bothH_six.{u₁,u₂,u₃,u₄} (Λ := Λ) hm hi)
  have h := Leafwise.size_mul_four he (bothH_regular (b₁ - 1)) (bothH_regular (b₂ - 1))
    (blockProduct_regular L) (bothH_regular s) (h₆ (show b₁ - 1 ≤ m by omega))
    (h₆ (show b₂ - 1 ≤ m by omega))
    (blockProduct_top hm L fun b h => ⟨hL' b h,by have := hb b h; omega⟩)
    (h₆ (show s ≤ m by omega))
  have hw := weight_list.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m) (L := (b₁ - 1) :: (b₂ - 1) :: s :: L)
    (by simp) (by simp only [List.length_cons]; omega) (by simp only [List.sum_cons]; omega)
    (by
      simp only [List.mem_cons,forall_eq_or_imp]
      exact ⟨by omega,by omega,by omega,fun b h => by have := hb b h; omega⟩)
  refine .le_of (fun x => le_of_eq ?_) (h.trans (.le_of (fun x => le_of_eq ?_) hw))
  · refine congrArg (fun f => size _ 2 f x) (funext fun z => ?_)
    rw [blockProduct_cons,blockProduct_cons,← mul_assoc]
  · simp only [List.map_cons,List.prod_cons]
    ring

/-- All the products with at least two coefficients. -/
def longSum (z : Σ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.leaf) : ℝ≥0∞ :=
  ∑ c : Σ s : Fin (m + 1), Composition (m + 1 - s.val),
    if 2 ≤ c.2.length then blockProduct c.2.blocks z * jetLength c.1.val bothH z else 0

theorem le_longSum {L : List ℕ} {s : ℕ} (hL : ∀ b ∈ L, 1 ≤ b) (hs : L.sum + s = m + 1)
    (h₂ : 2 ≤ L.length) (z : Σ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.leaf) :
    blockProduct L z * jetLength s bothH z ≤ longSum z := by
  have hn := List.length_le_sum_of_one_le L hL
  let c : Σ s : Fin (m + 1), Composition (m + 1 - s.val) :=
    ⟨⟨s,by omega⟩,⟨L,fun h => hL _ h,by change L.sum = m + 1 - s; omega⟩⟩
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun c : Σ s : Fin (m + 1),
    Composition (m + 1 - s.val) => if 2 ≤ c.2.length then
      blockProduct c.2.blocks z * jetLength c.1.val bothH z else 0) (fun _ _ => zero_le)
        (Finset.mem_univ c))
  exact (if_pos h₂).symm

private theorem longSum_term (c : Σ s : Fin (m + 1), Composition (m + 1 - s.val)) :
    Regular fun z : Σ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.leaf =>
      if 2 ≤ c.2.length then blockProduct c.2.blocks z * jetLength c.1.val bothH z else 0 := by
  split_ifs
  · exact (blockProduct_regular _).mul (bothH_regular _)
  · exact fun _ => measurable_const

theorem longSum_regular :
    Regular fun z : Σ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.leaf => longSum z :=
  .sum _ fun c _ => longSum_term c

theorem longSum_row (hm : 1 ≤ m) : size (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.measure) 2
    (fun z => longSum z) ≲ smallSize := by
  refine Leafwise.size_sum one_le_two _ (fun c _ => longSum_term c) fun c _ => ?_
  split_ifs with h
  · refine long_product hm (fun b hb => c.2.blocks_pos hb) ?_ h
    have := c.2.blocks_sum
    have := c.1.isLt
    omega
  · exact .of_le fun x => by simp [size]

end Long

/-! ### The products with one coefficient -/

/-- `d^r a d^s TB` with `r + s = m` -/
theorem lapse_row (hm : 1 ≤ m) : size (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.measure) 2
    (quadratic m (fun x => x.a) fun x => x.TB) ≲ smallSize := by
  have ra := jetLength_regular fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_a
  have rT := jetLength_regular fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_TB
  refine quadratic_size (fun x => x.smooth_a) (fun x => x.smooth_TB) (by norm_num)
    fun ⟨r,s⟩ he => ?_
  have he : r + s = m := Finset.mem_antidiagonal.mp he
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain rfl : s = m := by omega
    exact Leafwise.size_mul (p := ⊤) (q := 2) (by simp) (ra 0) (rT s)
      (jets_size (.le_of (fun x => (x.jets_zero ⊤ x.a).le) a_top))
      (jets_size ((TB_two' hm le_rfl).trans (previous_low hm)))
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hr
    have hx : (3:ℝ≥0∞)⁻¹ + 6⁻¹ = 2⁻¹ :=
      exponent_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact (Leafwise.size_mul hx (ra (r + 1)) (rT s)
      (jets_size ((a_row 3 (r + 1)).trans (A₀_three (by omega))))
        (jets_size (TB_six (by omega)))).trans ((weight_two (by omega)).2 (by omega) (by omega))

/-- `d^r 𝒜 d^(s+1) B` with `r + s = m` -/
theorem shift_row (hm : 1 ≤ m) : size (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.measure) 2
    (quadratic m (fun x => x.forms) fun x => grad x.C x.B') ≲ smallSize :=
  quadratic_small (fun x => x.smooth_forms) (fun x => x.smooth_B'.grad) hm forms_low
    (.le_of (fun x => (x.jets_grad 6 0 x.B').le) (dB_low (by simp)))
    (fun _ hi => forms_six hm hi.le)
    (fun i _ hi => .le_of (fun x => (x.jets_grad 3 i x.B').le) (B_three hi.le)) (forms_top hm)
    (.le_of (fun x => (x.jets_grad 3 m x.B').le) (.of_le fun _ => le_add_self.trans le_add_self))

/-! ### The products at a point -/

section Pointwise

/-- The common bound of all products. -/
def wordMajorant (z : Σ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.leaf) : ℝ≥0∞ :=
  quadratic m (fun x => x.a) (fun x => x.TB) z +
    quadratic m (fun x => x.forms) (fun x => grad x.C x.B') z + longSum z

variable (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) (y : x.leaf)

theorem word_enorm {κ : Type*} [Fintype κ] (U : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ → ℝ)
    (W : List (Fin 3)) (b : κ) :
    ‖dW x.C W (fun q => U x q b) (x.map y)‖ₑ ≤ jetLength W.length U ⟨x,y⟩ := by
  rw [jetLength_eq,Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (word_le_jet x.C W (U x) (x.map y) b)

/-- The jets of the parts of the joined factors. -/
theorem bothH_parts (i : ℕ) :
    jetLength i (fun x => x.a) ⟨x,y⟩ ≤ jetLength i bothH ⟨x,y⟩ ∧
    jetLength i (fun x => x.A) ⟨x,y⟩ ≤ jetLength i bothH ⟨x,y⟩ ∧
    jetLength i (fun x => x.A₀) ⟨x,y⟩ ≤ jetLength i bothH ⟨x,y⟩ ∧
    jetLength i (fun x => x.TB) ⟨x,y⟩ ≤ jetLength i bothH ⟨x,y⟩ ∧
    jetLength i (fun x => grad x.C x.B') ⟨x,y⟩ ≤ jetLength i bothH ⟨x,y⟩ := by
  simp only [jetLength_eq]
  obtain ⟨-,h₁,h₂⟩ := x.jet_joined x.firstX x.secondY i (x.map y)
  obtain ⟨-,h₃,h₄⟩ := x.jet_joined x.A (joined x.a (grad x.C x.B')) i (x.map y)
  obtain ⟨-,h₅,h₆⟩ := x.jet_joined x.a (grad x.C x.B') i (x.map y)
  obtain ⟨-,h₇,h₈⟩ := x.jet_joined x.A₀ x.TB i (x.map y)
  exact ⟨ENNReal.ofReal_le_ofReal ((h₅.trans h₄).trans h₁),ENNReal.ofReal_le_ofReal (h₃.trans h₁),
    ENNReal.ofReal_le_ofReal (h₇.trans h₂),ENNReal.ofReal_le_ofReal (h₈.trans h₂),
    ENNReal.ofReal_le_ofReal ((h₆.trans h₄).trans h₁)⟩

/-- The coefficients `d_U R` with `R = k + q`. -/
theorem shift_enorm (W : List (Fin 3)) (l j : Fin 3) :
    ‖dW x.C W (x.C.R l j) (x.map y)‖ₑ ≤ 2 * jetLength W.length (fun x => x.forms) ⟨x,y⟩ ∧
    ‖dW x.C W (x.C.R l j) (x.map y)‖ₑ ≤ 2 * jetLength W.length bothH ⟨x,y⟩ := by
  have hR : x.C.R l j = fun p => x.C.A 0 p j.succ l.succ - x.C.A l.succ p j.succ 0 :=
    funext fun p => ((x.C.temporal_structure l p).2 j).symm.trans (x.C.structure_eq _ _ _ _)
  have h : ‖dW x.C W (x.C.R l j) (x.map y)‖ₑ ≤
      ‖dW x.C W (fun q => x.A₀ q ((),j.succ,l.succ)) (x.map y)‖ₑ +
        ‖dW x.C W (fun q => x.A q (l,j.succ,0)) (x.map y)‖ₑ := by
    rw [hR,dW_sub x.C W (x.C.smooth_A 0 _ _) (x.C.smooth_A l.succ _ _)]
    exact enorm_sub_le
  constructor
  · rw [two_mul]
    exact h.trans (add_le_add
      (word_enorm x y (fun x => x.forms) W (.inr ((),j.succ,l.succ)))
      (word_enorm x y (fun x => x.forms) W (.inl (l,j.succ,0))))
  · obtain ⟨-,h₁,h₂,-⟩ := bothH_parts x y W.length
    rw [two_mul]
    exact h.trans (add_le_add ((word_enorm x y (fun x => x.A₀) W _).trans h₂)
      ((word_enorm x y (fun x => x.A) W _).trans h₁))

/-- The coefficients `d_U a`. -/
theorem factors_enorm (X : Term) :
    ‖(X.map fun u => dW x.C u.1 (x.C.a u.2) (x.map y)).prod‖ₑ ≤
      blockProduct (X.map fun u => u.1.length + 1) ⟨x,y⟩ := by
  induction X with
  | nil => simp [blockProduct]
  | cons u X ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,enorm_mul,blockProduct_cons,
      Nat.add_sub_cancel]
    exact mul_le_mul' ((word_enorm x y (fun x => x.a) u.1 u.2).trans (bothH_parts x y _).1) ih

theorem ones_le (X : Term) : ∀ b ∈ X.map fun u => u.1.length + 1, 1 ≤ b := by
  simp only [List.mem_map]
  rintro _ ⟨u,-,rfl⟩
  omega

variable (b : Fin 3 × Fin 4 × Fin 4) {F : x.M → ℝ}

/-- The products with the receiver `d_V TB`. -/
theorem lapse_member (hF : F ∈ lapseProducts x.C (m + 1) fun q => x.B' q b) :
    ‖F (x.map y)‖ₑ ≤ 2 * wordMajorant ⟨x,y⟩ := by
  obtain ⟨X,V,hX,hn,rfl⟩ := hF
  have h₂ : wordMajorant (⟨x,y⟩ : Σ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.leaf) ≤
      2 * wordMajorant ⟨x,y⟩ := le_mul_of_one_le_left zero_le one_le_two
  refine le_trans ?_ h₂
  rw [enorm_mul]
  have hV := word_enorm x y (fun x => x.TB) V b
  rcases hX.lt_or_eq with hX | hX
  · have h := le_longSum (ones_le X) hn (by rwa [List.length_map]) ⟨x,y⟩
    exact (mul_le_mul' (factors_enorm x y X)
      (hV.trans (bothH_parts x y V.length).2.2.2.1)).trans (h.trans le_add_self)
  · obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp hX.symm
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.prod_cons,List.prod_nil,
      mul_one,add_zero] at hn ⊢
    exact ((mul_le_mul' (word_enorm x y (fun x => x.a) u.1 u.2) hV).trans
      (antidiagonal_member (m := m) (by omega) fun r s => jetLength r (fun x => x.a) ⟨x,y⟩ *
        jetLength s (fun x => x.TB) ⟨x,y⟩)).trans (le_self_add.trans le_self_add)

/-- The products with a coefficient `d_U R` and the receiver `d_V B`. -/
theorem shift_member (hF : F ∈ shiftProducts x.C (m + 1) fun q => x.B' q b) :
    ‖F (x.map y)‖ₑ ≤ 2 * wordMajorant ⟨x,y⟩ := by
  obtain ⟨X,U,V,l,j,s,hV,hn,rfl⟩ := hF
  have hs : ‖dW x.C V (fun q => x.B' q b) (x.map y)‖ₑ ≤
      jetLength s (fun x => grad x.C x.B') ⟨x,y⟩ := by
    refine (word_enorm x y (fun x => x.B') V b).trans_eq ?_
    rw [hV,jetLength_eq,jetLength_eq,jet_gradient]
  rw [enorm_mul,enorm_mul]
  rcases Nat.eq_zero_or_pos X.length with hX | hX
  · obtain rfl := List.eq_nil_of_length_eq_zero hX
    simp only [List.map_nil,List.sum_nil,List.prod_nil,zero_add,enorm_one,one_mul] at hn ⊢
    refine (mul_le_mul' (shift_enorm x y U l j).1 hs).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_right ((antidiagonal_member (m := m) (by omega) fun r s =>
      jetLength r (fun x => x.forms) ⟨x,y⟩ * jetLength s (fun x => grad x.C x.B') ⟨x,y⟩).trans
        (le_add_self.trans le_self_add)) 2
  · have h := le_longSum (Λ := Λ) (m := m) (s := s)
      (L := (U.length + 1) :: X.map fun u => u.1.length + 1)
      (by
        simp only [List.mem_cons,forall_eq_or_imp]
        exact ⟨by omega,ones_le X⟩)
      (by simp only [List.sum_cons]; omega)
      (by simp only [List.length_cons,List.length_map]; omega) ⟨x,y⟩
    rw [blockProduct_cons,Nat.add_sub_cancel] at h
    refine (mul_le_mul' (mul_le_mul' (factors_enorm x y X) (shift_enorm x y U l j).2)
      (hs.trans (bothH_parts x y s).2.2.2.2)).trans (le_trans (le_of_eq ?_)
        (mul_le_mul_right (h.trans le_add_self) 2))
    ring

end Pointwise

/-! ### The commutator -/

/-- `d^(m+1)TB - T(d^(m+1)B)` -/
def wordDefect (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) (p : x.M)
    (a : (Fin (m + 1) → Fin 3) × Fin 3 × Fin 4 × Fin 4) : ℝ :=
  jet x.C (m + 1) x.TB p a - Recovery.time x.C (jet x.C (m + 1) x.B') p a

theorem smooth_wordDefect (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : SmoothArray x.I x.wordDefect :=
  fun a => (x.smooth_TB.jet (m + 1) a).sub ((x.smooth_B'.jet (m + 1)).time a)

theorem defect_enorm (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) (y : x.leaf)
    (a : (Fin (m + 1) → Fin 3) × Fin 3 × Fin 4 × Fin 4) :
    ‖x.wordDefect (x.map y) a‖ₑ ≤ wordCount (m + 1) * (2 * wordMajorant ⟨x,y⟩) := by
  obtain ⟨w,b⟩ := a
  have h := time_word (C := x.C) (x.smooth_B' b) (List.ofFn w)
  rw [List.length_ofFn] at h
  have he : x.wordDefect (x.map y) (w,b) = -(x.C.T (dW x.C (List.ofFn w) fun q => x.B' q b)
      (x.map y) - dW x.C (List.ofFn w) (x.C.T fun q => x.B' q b) (x.map y)) := by
    rw [wordDefect,jet_apply,neg_sub]
    refine congrArg (_ - ·) (congrArg (fun f => x.C.T f (x.map y)) (funext fun q => ?_))
    exact jet_apply ..
  rw [he,enorm_neg]
  exact list_enorm_le h fun u hu => hu.elim (lapse_member x y b) (shift_member x y b)

/-- `‖d^(m+1)TB - T(d^(m+1)B)‖₂ ≤ C η (D_m + U)` -/
theorem defect_row (hm : 1 ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.norm 2 x.wordDefect) ≲ smallSize := by
  have ha := quadratic_regular (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_a)
    (fun x => x.smooth_TB) (j := m)
  have hb := quadratic_regular (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_forms)
    (fun x => x.smooth_B'.grad (C := x.C)) (j := m)
  have hr : Regular fun z : Σ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.leaf => wordMajorant z :=
    (ha.add hb).add longSum_regular
  have h₁ : size (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.measure) 2
      (fun z => wordMajorant z) ≲ smallSize :=
    Leafwise.size_add one_le_two (ha.add hb) longSum_regular
      (Leafwise.size_add one_le_two ha hb (lapse_row hm) (shift_row hm)) (longSum_row hm)
  let N : ℕ := Fintype.card ((Fin (m + 1) → Fin 3) × Fin 3 × Fin 4 × Fin 4) *
    (wordCount (m + 1) * 2)
  have h₂ : SpatialLeaf.length (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.wordDefect) ≲
      fun z => wordMajorant z := by
    refine .of_real N fun ⟨x,y⟩ => ?_
    refine (array_enorm_le _).trans ((Finset.sum_le_sum fun a _ => defect_enorm x y a).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ENNReal.ofReal_natCast]
    push_cast [N]
    ring
  exact .le_of (fun x => (size_length 2 (fun x : SpatialLeaf Λ m => x.wordDefect) x).ge)
    ((Leafwise.size_mono hr h₂ 2).trans h₁)

/-- `‖d^(m+1)TB - T(d^(m+1)B)‖₂ ≤ C (Z + D_m)` -/
theorem potential_word_row (hm : 1 ≤ m) : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m =>
    x.norm 2 x.wordDefect) ≲ fun x => x.jets 2 (m + 2) x.B' + x.dataSize :=
  (defect_row hm).trans (small_row hm)

/-- The two arrays `d^(m+1)TB` and `T(d^(m+1)B)` differ by the defect. -/
theorem word_exchange (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) :
    x.norm 2 (Recovery.time x.C (jet x.C (m + 1) x.B')) ≤
      x.jets 2 (m + 1) x.TB + x.norm 2 x.wordDefect ∧
    x.jets 2 (m + 1) x.TB ≤
      x.norm 2 (Recovery.time x.C (jet x.C (m + 1) x.B')) + x.norm 2 x.wordDefect := by
  have hc := x.level.smooth.continuous
  have h₁ := (level_measurable hc (x.smooth_TB.jet (C := x.C) (m + 1))).aestronglyMeasurable
    (μ := x.measure)
  have h₂ := (level_measurable hc x.smooth_wordDefect).aestronglyMeasurable (μ := x.measure)
  have h₃ := (level_measurable hc
    ((x.smooth_B'.jet (C := x.C) (m + 1)).time (C := x.C))).aestronglyMeasurable
    (μ := x.measure)
  constructor
  · refine (eLpNorm_mono_real fun y => ?_).trans (eLpNorm_add_le h₁ h₂ one_le_two)
    rw [Real.norm_of_nonneg (arrayNorm_nonneg _)]
    refine le_trans (le_of_eq (congrArg arrayNorm (funext fun a => ?_))) (array_sub_le _ _)
    exact (sub_sub_cancel _ _).symm
  · refine (eLpNorm_mono_real fun y => ?_).trans (eLpNorm_add_le h₃ h₂ one_le_two)
    rw [Real.norm_of_nonneg (arrayNorm_nonneg _)]
    refine le_trans (le_of_eq (congrArg arrayNorm (funext fun a => ?_)))
      (DivCurl.arrayNorm_add _ _)
    exact (add_sub_cancel _ _).symm

end SpatialLeaf

open SpatialLeaf in
/-- **Lemma** `st:fd175-1:potential-time-word`. `‖d^(m+1)TB - T(d^(m+1)B)‖₂ ≤ C (‖d^(m+2)B‖₂ + D_m)`
on every leaf, with one constant for all data with the fixed parameters, and `T(d^(m+1)B)` is in
`L²` on the leaf. -/
theorem potential_time_word (Λ : SpatialConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (D : SpatialModel.{u₁,u₂,u₃,u₄} Λ m) (s : D.K.interval),
      (D.h.over D.K).slice 2 (fun p a => jet D.C (m + 1) (time D.C (matrices D.B.B)) p a -
          time D.C (jet D.C (m + 1) (matrices D.B.B)) p a) s ≤
        ENNReal.ofReal c * ((D.h.over D.K).slice 2 (jet D.C (m + 2) (matrices D.B.B)) s +
          D.h.sizeD D.K D.η m) ∧
      (D.h.over D.K).slice 2 (time D.C (jet D.C (m + 1) (matrices D.B.B))) s < ⊤ := by
  by_cases hm : 1 ≤ m
  · obtain ⟨c,h₁,hc⟩ := (potential_word_row.{u₁,u₂,u₃,u₄} (Λ := Λ) hm).bound
    refine ⟨c,h₁,fun D s => ⟨hc ⟨D,s⟩,?_⟩⟩
    let x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m := ⟨D,s⟩
    obtain ⟨-,-,-,hB,hT⟩ := x.summands m
    refine (x.word_exchange).1.trans_lt (ENNReal.add_lt_top.mpr ⟨hT.trans_lt D.datum.finite.1,?_⟩)
    exact (hc x).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨hB.trans_lt D.datum.finite.1,D.datum.finite.2⟩))
  · exact ⟨1,le_rfl,fun D _ => (hm D.datum.order).elim⟩

end Curvature.Recovery
