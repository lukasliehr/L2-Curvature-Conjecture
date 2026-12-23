import Curvature.Recovery.Order.LapseMultiplier

/-!
# Jets of evaluated tables

For `st:fd176-1:upgrade`. A row of a table is a fixed linear image of the tensor product of its
Laurent coefficients and its factors. With the classes of factors of `LapseMultiplier` the products
of the text have two shapes, namely a product of two arrays with the indices of `Z`, and a product
of one such array with an array with the indices of `H`. Both are bounded in `L²` and `L³` with the
exponents of the text, and the weights give the factor `η Q_m`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology LaurentPolynomial Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery.FamilyArray

open Connection (ev evalAt)
open Optical.FixedFace (Dominated)

variable {Λ : SpatialConstants} {m : ℕ} {ι : Type*} {u : ι → SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m}
  {κ κ' : Type*} [Fintype κ] [Fintype κ'] {G : ι → ℝ≥0∞} {r : ℝ≥0∞} {j : ℕ}

/-! ### The classes of the factors -/

section Classes

variable (hm : 1 ≤ m)
include hm

theorem conn_class : Low (part u .conn) := ⟨fun _ => conn_six u hm,fun _ => conn_top u hm⟩

theorem first_class : High (part u .first) := ⟨fun _ => first_three u hm,fun _ => first_six u hm⟩

theorem tag_class : Tagged (part u .tag) where
  six _ := tag_six u hm
  three _ := tag_three u
  top j hj := by
    refine (tag_part u j ⊤).trans (.trans (.of_le fun i => ?_)
      ((SpatialLeaf.bothH_top hm hj).comp u))
    exact (u i).norm_mono ⊤ fun q => ((u i).jet_joined (u i).firstX (u i).secondY j q).2.1

theorem temporal_class : High (part u .temporal) where
  three j hj := (temporal_part u j 3).trans
    (((SpatialLeaf.temporal_three hm hj.le).trans (SpatialLeaf.Q_row (Nat.le_succ j))).comp u)
  six j hj := (temporal_part u j 6).trans ((SpatialLeaf.temporal_six hm hj).comp u)

/-- The connection array `A` has the indices of `U`. -/
theorem connection_class : Tagged (connection u) := by
  have h (j : ℕ) (p : ℝ≥0∞) : (connection u).row p j ≲ fun i => (u i).jets p j (u i).firstX :=
    .of_le fun i => (u i).norm_mono p fun q =>
      ((u i).jet_joined (u i).A (joined (u i).a (Recovery.grad (u i).C (u i).B')) j q).2.1
  refine ⟨⟨fun j hj => (h j 6).trans ((SpatialLeaf.firstX_six hm hj).comp u),fun j hj => ?_⟩,
    fun j hj => (h j 3).trans ((SpatialLeaf.firstX_three hj).comp u)⟩
  refine (h j ⊤).trans (.trans (.of_le fun i => ?_) ((SpatialLeaf.bothH_top hm hj).comp u))
  exact (u i).norm_mono ⊤ fun q => ((u i).jet_joined (u i).firstX (u i).secondY j q).2.1

end Classes

/-! ### Products of classes -/

section Products

variable {U : FamilyArray u κ} {V : FamilyArray u κ'}

theorem High.high_row (hU : High U) (hV : High V) (hj : j + 2 ≤ m) (hr : r = 2 ∨ r = 3) :
    (U.tensor V).row r j ≲ fun i => ENNReal.ofReal (u i).η * (u i).Q (j + 2) := by
  have hw {a b : ℕ} (h : a + b = j) : (fun i => (u i).Q (a + 1) * (u i).Q (b + 1)) ≲
      fun i => ENNReal.ofReal (u i).η * (u i).Q (j + 2) := by
    have he : a + 1 + (b + 1) = j + 2 := by omega
    exact he ▸ (SpatialLeaf.weight_add (by omega)).comp u
  rcases hr with rfl | rfl
  · exact tensor_row (by norm_num) fun a b h =>
      ⟨3,6,Exponent.three_six,_,_,hU.three a (by omega),hV.six b (by omega),hw h⟩
  · exact tensor_row (by norm_num) fun a b h =>
      ⟨6,6,Exponent.six_six,_,_,hU.six a (by omega),hV.six b (by omega),hw h⟩

theorem High.low_row (hU : High U) (hV : Low V) (hj : j + 1 ≤ m) (hr : r = 2 ∨ r = 3) :
    (U.tensor V).row r j ≲ fun i => ENNReal.ofReal (u i).η * (u i).Q (j + 1) := by
  have hw {a b : ℕ} (h : a + b = j) : (fun i => (u i).Q (a + 1) * (u i).Q b) ≲
      fun i => ENNReal.ofReal (u i).η * (u i).Q (j + 1) := by
    have he : a + 1 + b = j + 1 := by omega
    exact he ▸ (SpatialLeaf.weight_add (by omega)).comp u
  rcases hr with rfl | rfl
  · exact tensor_row (by norm_num) fun a b h =>
      ⟨3,6,Exponent.three_six,_,_,hU.three a (by omega),hV.six b (by omega),hw h⟩
  · exact tensor_row (by norm_num) fun a b h =>
      ⟨6,6,Exponent.six_six,_,_,hU.six a (by omega),hV.six b (by omega),hw h⟩

theorem Low.high_row (hU : Low U) (hV : High V) (hj : j + 1 ≤ m) (hr : r = 2 ∨ r = 3) :
    (U.tensor V).row r j ≲ fun i => ENNReal.ofReal (u i).η * (u i).Q (j + 1) := by
  have hw {a b : ℕ} (h : a + b = j) : (fun i => (u i).Q a * (u i).Q (b + 1)) ≲
      fun i => ENNReal.ofReal (u i).η * (u i).Q (j + 1) := by
    have he : a + (b + 1) = j + 1 := by omega
    exact he ▸ (SpatialLeaf.weight_add (by omega)).comp u
  rcases hr with rfl | rfl
  · exact tensor_row (by norm_num) fun a b h =>
      ⟨6,3,Exponent.six_three,_,_,hU.six a (by omega),hV.three b (by omega),hw h⟩
  · exact tensor_row (by norm_num) fun a b h =>
      ⟨6,6,Exponent.six_six,_,_,hU.six a (by omega),hV.six b (by omega),hw h⟩

theorem Pairing.grad {a b : ℕ} (h : Pairing U V r a (b + 1) G) : Pairing U V.grad r a b G := by
  obtain ⟨p,q,hpq,F,F',h₁,h₂,h₃⟩ := h
  exact ⟨p,q,hpq,F,F',h₁,(grad_row V q b).symm ▸ h₂,h₃⟩

theorem Pairing.dvel {a b : ℕ} (h : Pairing U (unknown u) r a (b + 1) G) :
    Pairing U (part u .dvel) r a b G := by
  obtain ⟨p,q,hpq,F,F',h₁,h₂,h₃⟩ := h
  have hd : (part u .dvel).row q b ≲ F' := by
    rw [(vector_part u b q).2.1]
    exact h₂
  exact ⟨p,q,hpq,F,F',h₁,hd,h₃⟩

end Products

/-! ### The rows of a table -/

section Rows

variable (u)

theorem product_smooth (W : List Factor) (a : Choice W) (i : ι) : SmoothScalar (u i).I fun q =>
    ∏ l, array (u i).C (W.get l) q (a l) := by
  have h : (choiceValue (u i).C.algebra W a).1 = fun q => ∏ l, array (u i).C (W.get l) q (a l) :=
    funext fun q => map_prod (ev (u i).I q) _ _
  exact h ▸ (choiceValue (u i).C.algebra W a).2

/-- The part of a table with one row of factors. -/
def rowArray (W : List Factor) (c : κ → Choice W → ℝ[T;T⁻¹]) : FamilyArray u κ :=
  ⟨fun i q z => ∑ a, (laurent u fun b : κ × Choice W => c b.1 b.2).val i q (z,a) *
    ∏ l, array (u i).C (W.get l) q (a l),fun i z => SmoothScalar.sum _ fun a =>
      ((laurent u fun b : κ × Choice W => c b.1 b.2).smooth i (z,a)).mul (product_smooth u W a i)⟩

variable {u} {rows : List (List Factor)}

omit [Fintype κ] in
theorem evaluated_apply (c : κ → Entry rows → ℝ[T;T⁻¹]) (i : ι) (q : (u i).M) (z : κ) :
    (evaluated u c).val i q z = reduced (u i).C (c z) q := rfl

omit [Fintype κ] in
theorem evaluated_total (c : κ → Entry rows → ℝ[T;T⁻¹]) : evaluated u c =
    total fun k => rowArray u (rows.get k) fun z a => c z ⟨k,a⟩ :=
  ext_val fun i q z => Fintype.sum_sigma fun y : Entry rows =>
    evalAt (c z y) (lapse (u i).I (u i).g (u i).t q) *
      ∏ l, array (u i).C ((rows.get y.1).get l) q (y.2 l)

/-- The jets of an evaluated table, from those of its rows. -/
theorem evaluated_jets (hr : 1 ≤ r) (c : κ → Entry rows → ℝ[T;T⁻¹])
    (h : ∀ W ∈ rows, ∀ c' : κ → Choice W → ℝ[T;T⁻¹], (rowArray u W c').row r j ≲ G) :
    (evaluated u c).row r j ≲ G := by
  rw [evaluated_total]
  exact total_row hr fun k => h _ (List.get_mem rows k) _

variable {x y z w : Factor}

/-- The coefficients of a row. -/
abbrev coefs (u : ι → SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) {W : List Factor}
    (c : κ → Choice W → ℝ[T;T⁻¹]) : FamilyArray u (κ × Choice W) :=
  laurent u fun b => c b.1 b.2

theorem rowArray_two (c : κ → Choice [x,y] → ℝ[T;T⁻¹])
    (h : (((coefs u c).tensor (part u x)).tensor (part u y)).row r j ≲ G) :
    (rowArray u [x,y] c).row r j ≲ G := by
  have he : rowArray u [x,y] c = (((coefs u c).tensor (part u x)).tensor (part u y)).image
      (LinearMap.pi fun k => ∑ a : Choice [x,y], LinearMap.proj (((k,a),a 0),a 1)) := by
    refine ext_val fun i q k => ?_
    simp only [image,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.proj_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact (congrArg ((coefs u c).val i q (k,a) * ·) (Fin.prod_univ_two fun l : Fin 2 =>
      array (u i).C ([x,y].get l) q (a l))).trans (mul_assoc _ _ _).symm
  rw [he]
  exact (image_row _ _ _ _).trans h

theorem rowArray_three (c : κ → Choice [x,y,z] → ℝ[T;T⁻¹])
    (h : ((((coefs u c).tensor (part u x)).tensor (part u y)).tensor (part u z)).row r j ≲ G) :
    (rowArray u [x,y,z] c).row r j ≲ G := by
  have he : rowArray u [x,y,z] c = ((((coefs u c).tensor (part u x)).tensor (part u y)).tensor
      (part u z)).image (LinearMap.pi fun k => ∑ a : Choice [x,y,z],
        LinearMap.proj ((((k,a),a 0),a 1),a 2)) := by
    refine ext_val fun i q k => ?_
    simp only [image,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.proj_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine (congrArg ((coefs u c).val i q (k,a) * ·) (Fin.prod_univ_three fun l : Fin 3 =>
      array (u i).C ([x,y,z].get l) q (a l))).trans ?_
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_assoc _ _ _).symm)
  rw [he]
  exact (image_row _ _ _ _).trans h

theorem rowArray_four (c : κ → Choice [x,y,z,w] → ℝ[T;T⁻¹])
    (h : ((((coefs u c).tensor (part u x)).tensor (part u y)).tensor
      ((part u z).tensor (part u w))).row r j ≲ G) : (rowArray u [x,y,z,w] c).row r j ≲ G := by
  have he : rowArray u [x,y,z,w] c = ((((coefs u c).tensor (part u x)).tensor (part u y)).tensor
      ((part u z).tensor (part u w))).image (LinearMap.pi fun k => ∑ a : Choice [x,y,z,w],
        LinearMap.proj ((((k,a),a 0),a 1),(a 2,a 3))) := by
    refine ext_val fun i q k => ?_
    simp only [image,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.proj_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine (congrArg ((coefs u c).val i q (k,a) * ·) (Fin.prod_univ_four fun l : Fin 4 =>
      array (u i).C ([x,y,z,w].get l) q (a l))).trans ?_
    refine (congrArg (_ * ·) (mul_assoc _ _ _)).trans ?_
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_assoc _ _ _).symm)
  rw [he]
  exact (image_row _ _ _ _).trans h

end Rows

end Curvature.Recovery.FamilyArray
