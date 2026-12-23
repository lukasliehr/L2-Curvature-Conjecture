import Curvature.Recovery.LapseWords
import Curvature.Recovery.Order.FactorRows

/-!
# Laurent multipliers and classes of factors

For `st:fd176-1:upgrade` and `st:a25-temporal-inverse:estimate`. A derivative of `n^λ` is
`λ n^λ a`, so a Laurent multiplier costs the index `l` in `L^∞` for `l ≥ 1` derivatives and
nothing for `l = 0`. The other factors are sorted by the indices of their jets of order `r`: `r` in
`L⁶` and `r + 1` in `L^∞` for `H`, in addition `r` in `L³` for `U`, and `r + 1` in `L³` and `L⁶` for
`Z`. These classes are preserved by multipliers, and a product of two arrays of the first class
belongs to the last class. The budgets satisfy `Q_a Q_b ≤ C η Q_{a+b}` for `a + b ≤ m`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology LaurentPolynomial Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery

open Connection (Setting bound evalAt evalAt_monomial abs_evalAt_le bound_nonneg)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Optical.FixedFace (Dominated)

variable {Λ : SpatialConstants} {m : ℕ}

/-- The budgets are submultiplicative with a gain of `η`. -/
theorem SpatialLeaf.weight_add {a b : ℕ} (h : a + b ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.Q a * x.Q b) ≲
      fun x => ENNReal.ofReal x.η * x.Q (a + b) := by
  have h₀ := FamilyArray.zero_row fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_add]
    exact h₀.mul (.refl _)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact .le_of (fun x => (mul_comm _ _).le) (h₀.mul (.refl _))
  rcases h.eq_or_lt with h | h
  · subst h
    exact (SpatialLeaf.weight_two le_rfl).1
  refine .of_real (weightConstant Λ (a + b)) fun x => ?_
  have F := x.datum.lower_order (i := a + b) (by omega) h.le
  have hw := F.weights_lower (l := 2) (by norm_num) (by omega) ![a,b]
    (by simp [Fin.sum_univ_two]) (by simpa [Fin.forall_fin_two] using ⟨hb,ha⟩)
  have he {r : ℕ} (hr : r < a + b) : x.h.sizeQ x.K x.B x.η (a + b) r = x.Q r :=
    (x.h.sizeQ_lt hr).trans (x.Q_of_lt (hr.trans h)).symm
  rw [Fin.prod_univ_two] at hw
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,he (Nat.lt_add_of_pos_right hb),
    he (Nat.lt_add_of_pos_left ha),pow_one,← x.Q_of_lt h,Nat.add_one_sub_one] at hw
  exact hw.trans_eq (mul_assoc _ _ _)

/-- The budgets are submultiplicative. -/
theorem SpatialLeaf.weight_product {a b : ℕ} (h : a + b ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.Q a * x.Q b) ≲ fun x => x.Q (a + b) :=
  (weight_add h).le_right fun x => x.small_mul _

namespace FamilyArray

variable {ι : Type*} {u : ι → SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m} {κ κ' : Type*}

theorem ext_val {U V : FamilyArray u κ} (h : ∀ i q b, U.val i q b = V.val i q b) : U = V := by
  cases U
  cases V
  congr
  exact funext fun i => funext fun q => funext fun b => h i q b

theorem join_left (U : FamilyArray u κ) (V : FamilyArray u κ') (i : ι) (q : (u i).M) (b : κ) :
    (U.join V).val i q (.inl b) = U.val i q b := rfl

theorem join_right (U : FamilyArray u κ) (V : FamilyArray u κ') (i : ι) (q : (u i).M) (b : κ') :
    (U.join V).val i q (.inr b) = V.val i q b := rfl

theorem grad_val (U : FamilyArray u κ) (i : ι) (q : (u i).M) (l : Fin 3) (b : κ) :
    U.grad.val i q (l,b) = (u i).C.d (fun q => U.val i q b) q l := rfl

variable [Fintype κ] [Fintype κ']

/-! ### Classes of arrays -/

/-- A bounded multiplier. -/
structure Mult (N : FamilyArray u κ) : Prop where
  zero : N.row ⊤ 0 ≲ fun _ => 1
  succ : ∀ j, 1 ≤ j → j ≤ m → N.row ⊤ j ≲ fun i => (u i).Q j

/-- The indices of `H = (A,A₀)`. -/
structure Low (U : FamilyArray u κ) : Prop where
  six : ∀ j ≤ m, U.row 6 j ≲ fun i => (u i).Q j
  top : ∀ j < m, U.row ⊤ j ≲ fun i => (u i).Q (j + 1)

/-- The indices of `U = (A,a)`. -/
structure Tagged (U : FamilyArray u κ) : Prop extends Low U where
  three : ∀ j ≤ m, U.row 3 j ≲ fun i => (u i).Q j

/-- The indices of `Z = (𝐑,TA,dA,dA₀)`. -/
structure High (U : FamilyArray u κ) : Prop where
  three : ∀ j < m, U.row 3 j ≲ fun i => (u i).Q (j + 1)
  six : ∀ j < m, U.row 6 j ≲ fun i => (u i).Q (j + 1)

variable {N : FamilyArray u κ} {U V : FamilyArray u κ'} {W : FamilyArray u κ} {r : ℝ≥0∞} {j k : ℕ}

theorem Mult.row (hN : Mult N) (hr : 1 ≤ r) (hU : ∀ b ≤ j, U.row r b ≲ fun i => (u i).Q (b + k))
    (hj : j + k ≤ m) : (N.tensor U).row r j ≲ fun i => (u i).Q (j + k) := by
  refine tensor_row hr fun a b hab => ?_
  subst hab
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · refine ⟨⊤,r,Exponent.top_add _,_,_,hN.zero,hU b (by omega),?_⟩
    rw [zero_add]
    exact .of_le fun i => (one_mul _).le
  · refine ⟨⊤,r,Exponent.top_add _,_,_,hN.succ a ha (by omega),hU b (by omega),?_⟩
    rw [add_assoc]
    exact (SpatialLeaf.weight_product (by omega)).comp u

theorem Mult.low (hN : Mult N) (hU : Low U) : Low (N.tensor U) where
  six j hj := hN.row (k := 0) (by norm_num) (fun b hb => hU.six b (hb.trans hj)) hj
  top j hj := hN.row le_top (fun b hb => hU.top b (hb.trans_lt hj)) hj

theorem Mult.tagged (hN : Mult N) (hU : Tagged U) : Tagged (N.tensor U) where
  toLow := hN.low hU.toLow
  three j hj := hN.row (k := 0) (by norm_num) (fun b hb => hU.three b (hb.trans hj)) hj

theorem Mult.high (hN : Mult N) (hU : High U) : High (N.tensor U) where
  three j hj := hN.row (by norm_num) (fun b hb => hU.three b (hb.trans_lt hj)) hj
  six j hj := hN.row (by norm_num) (fun b hb => hU.six b (hb.trans_lt hj)) hj

/-- A product of two arrays with the indices of `H` has the indices of `Z`. -/
theorem Low.high (hW : Low W) (hU : Low U) : High (W.tensor U) where
  three j hj := tensor_row (by norm_num) fun a b hab => ⟨6,6,Exponent.six_six,_,_,
    hW.six a (by omega),hU.six b (by omega),
    ((SpatialLeaf.weight_product (by omega)).trans (SpatialLeaf.Q_row (by omega))).comp u⟩
  six j hj := tensor_row (by norm_num) fun a b hab => ⟨⊤,6,Exponent.top_add _,_,_,
    hW.top a (by omega),hU.six b (by omega),by
      have h : a + 1 + b = j + 1 := by omega
      exact h ▸ (SpatialLeaf.weight_product (by omega)).comp u⟩

/-! ### Powers of the lapse -/

variable (u)

/-- The acceleration. -/
def accel : FamilyArray u (Fin 3) := ⟨fun i => (u i).a,fun i => (u i).smooth_a⟩

/-- The powers of the lapse with exponents in a finite set. -/
def powers (S : Finset ℤ) : FamilyArray u S :=
  ⟨fun i q r => lapse (u i).I (u i).g (u i).t q ^ (r:ℤ),fun i r => by
    have h := ((u i).C.algebra.n ^ (r:ℤ) : (Connection.smoothAlgebra (u i).I (u i).M)ˣ).1.2
    exact (funext ((u i).C.lapse_zpow r)) ▸ h⟩

theorem accel_top (hm : 1 ≤ m) (hj : j < m) : (accel u).row ⊤ j ≲ fun i => (u i).Q (j + 1) := by
  refine (row_of_point (V := ⟨fun i => (u i).bothH,fun i => (u i).smooth_bothH⟩)
    (point_le 1 fun i q => ?_) ⊤).trans ((SpatialLeaf.bothH_top hm hj).comp u)
  rw [one_mul]
  exact ((u i).jet_joined (u i).a (Recovery.grad (u i).C (u i).B') j q).2.1.trans
    (((u i).jet_joined (u i).A (joined (u i).a (Recovery.grad (u i).C (u i).B')) j q).2.2.trans
      ((u i).jet_joined (u i).firstX (u i).secondY j q).2.1)

/-- The one-letter lapse rule `d_l n^r = r n^r a_l`. -/
theorem powers_grad (S : Finset ℤ) : (powers u S).grad = ((powers u S).tensor (accel u)).image
    (LinearMap.pi fun a : Fin 3 × S => ((a.2:ℤ):ℝ) • LinearMap.proj (a.2,a.1)) := by
  refine ext_val fun i q b => ?_
  have h := LapseWords.lapse_words (u i).C (b.2:ℤ) [b.1] q
  simp only [LapseWords.terms,LapseWords.children,LapseWords.hits,LapseWords.termValue,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.prod_cons,List.prod_nil,List.length_cons,List.length_nil,zero_add,pow_one,
    add_zero,mul_one] at h
  exact h.trans (mul_assoc _ _ _)

section Bounded

variable (hn : ∀ i (y : (u i).leaf),
  lapse (u i).I (u i).g (u i).t ((u i).map y) ∈ Icc (1/2) (3/2))
include hn

theorem powers_zero (S : Finset ℤ) : (powers u S).row ⊤ 0 ≲ fun _ => 1 := by
  let K : ℝ := ∑ r : S, bound (LaurentPolynomial.C 1 * LaurentPolynomial.T (r:ℤ))
  refine .of_real K fun i => ?_
  rw [mul_one,row_zero]
  refine (eLpNorm_exponent_top (μ := (u i).measure)
    (f := fun y => arrayNorm ((powers u S).val i ((u i).map y)))).trans_le
      (eLpNormEssSup_le_of_ae_bound (.of_forall fun y => ?_))
  rw [Real.norm_of_nonneg (arrayNorm_nonneg _)]
  refine (Strategy.norm_le_sum _).trans (Finset.sum_le_sum fun r _ => ?_)
  have h := abs_evalAt_le (LaurentPolynomial.C 1 * LaurentPolynomial.T (r:ℤ)) (hn i y)
  rwa [evalAt_monomial,one_mul] at h

theorem powers_mult (hm : 1 ≤ m) (S : Finset ℤ) : Mult (powers u S) := by
  have h (j : ℕ) : j ≤ m → (powers u S).row ⊤ j ≲ fun i => if j = 0 then 1 else (u i).Q j := by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases j with _ | j
      · exact fun _ => powers_zero u hn S
      intro hj
      rw [← grad_row,powers_grad]
      refine (image_row _ _ _ _).trans (tensor_row le_top fun a b hab => ?_)
      refine ⟨⊤,⊤,Exponent.top_add _,_,_,ih a (by omega) (by omega),accel_top u hm (by omega),?_⟩
      have he : a + (b + 1) = j + 1 := by omega
      by_cases ha : a = 0
      · subst ha
        rw [zero_add] at he
        exact .of_le fun i => by simp [he]
      · simp only [if_neg ha,if_neg (Nat.succ_ne_zero j)]
        exact he ▸ (SpatialLeaf.weight_product (by omega)).comp u
  refine ⟨h 0 (Nat.zero_le m),fun j h₁ hj => ?_⟩
  simpa only [if_neg (Nat.one_le_iff_ne_zero.mp h₁)] using h j hj

/-- The values of finitely many Laurent polynomials at the lapse. -/
def laurent (c : κ → ℝ[T;T⁻¹]) : FamilyArray u κ :=
  ⟨fun i q z => evalAt (c z) (lapse (u i).I (u i).g (u i).t q),fun i z =>
    (funext fun q => (u i).C.ev_coef (c z) q) ▸ ((u i).C.algebra.coef (c z)).2⟩

theorem laurent_mult (hm : 1 ≤ m) (c : κ → ℝ[T;T⁻¹]) : Mult (laurent u c) := by
  classical
  let S : Finset ℤ := Finset.univ.biUnion fun z => (c z).coeff.support
  have he : laurent u c = (powers u S).image
      (LinearMap.pi fun z => ∑ r : S, (c z).coeff (r:ℤ) • LinearMap.proj r) := by
    refine ext_val fun i q z => ?_
    have hs : (c z).coeff.support ⊆ S :=
      Finset.subset_biUnion_of_mem (fun z => (c z).coeff.support) (Finset.mem_univ z)
    have h := Finsupp.sum_of_support_subset (c z).coeff hs
      (fun r a => a * lapse (u i).I (u i).g (u i).t q ^ r) fun r _ => zero_mul _
    refine h.trans ((Finset.sum_coe_sort S fun r =>
      (c z).coeff r * lapse (u i).I (u i).g (u i).t q ^ r).symm.trans ?_)
    simp [image,powers]
  have h := powers_mult u hn hm S
  rw [he]
  exact ⟨(image_row _ _ _ _).trans h.zero,fun j h₁ hj => (image_row _ _ _ _).trans (h.succ j h₁ hj)⟩

end Bounded

end FamilyArray

end Curvature.Recovery
