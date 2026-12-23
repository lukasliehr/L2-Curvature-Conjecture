import Curvature.Recovery.Order.ScalarArrays
import Curvature.Recovery.Order.TableRows

/-!
# Higher temporal estimates from two scalar Hessian bounds

Lemma `st:fd176-1:upgrade`. Let `V̂_k` be the sum of the leaf norms in `V_k(v)`. On one leaf every
product in the ordered derivatives of the equation of `v` and in the commutator is bounded in `L²`
and in `L³` by `W = η Q_m + ∑_{1 ≤ k < m} (V̂_k + Q_{m-k} V̂_k)`. The estimate (E3) and the Hessian
estimate in `L³` then bound `d^m v`, and the Sobolev inequality bounds `d^{m-1} v` in `L⁶`. Leaves
with `W = ∞` need no argument. The square integral of `W` in time is at most `C η Q_m` by the lower
estimates and the weights.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology LaurentPolynomial Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery

open Leafwise (Regular size)
open Optical.FixedFace (Dominated)

/-- The norms in `V_k` of an array by the time norm of a common bound for the leaf norms. -/
theorem Leaves.mixed_pair {J : Time.Interval} {P : J → Type*} [∀ s, MeasurableSpace (P s)]
    {M κ κ' : Type*} [Fintype κ] [Fintype κ'] (ℓ : Leaves J P M) {U : M → κ → ℝ} {V : M → κ' → ℝ}
    {B : J → ℝ≥0∞} (h : ∀ s, ℓ.slice 6 U s + (ℓ.slice 2 V s + ℓ.slice 3 V s) ≤ B s) (q : ℝ≥0∞) :
    ℓ.mixed q 6 U + ℓ.mixedMeet V q [2,3] ≤ 2 * eLpNorm B q (SliceMeasurable.timeMeasure J) := by
  have h₁ (s : J) : ℓ.slice 6 U s ≤ B s := le_self_add.trans (h s)
  have h₂ (s : J) : ℓ.meet V [2,3] s ≤ B s := by
    refine le_trans (le_of_eq ?_) (le_add_self.trans (h s))
    exact congrArg (ℓ.slice 2 V s + ·) (add_zero _)
  rw [two_mul]
  exact add_le_add (eLpNorm_mono_enorm h₁) (eLpNorm_mono_enorm h₂)

namespace TemporalUpgrade

open FamilyArray

variable {Λ : SpatialConstants} {m : ℕ} {ι : Type*} (u : ι → SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m)

/-- The sum of the leaf norms in `V_k(v)`. -/
def hat (k : ℕ) (i : ι) : ℝ≥0∞ :=
  (unknown u).row 6 (k - 1) i + ((unknown u).row 2 k i + (unknown u).row 3 k i)

/-- The bound of all products on one leaf. -/
def leafBound (i : ι) : ℝ≥0∞ := ENNReal.ofReal (u i).η * (u i).Q m +
  ∑ k ∈ Finset.Ico 1 m, (hat u k i + (u i).Q (m - k) * hat u k i)

theorem budget_row : (fun i => ENNReal.ofReal (u i).η * (u i).Q m) ≲ leafBound u :=
  .of_le fun _ => le_self_add

section Terms

variable {u} {k a : ℕ}

theorem term_le (h₁ : 1 ≤ k) (hk : k < m) (i : ι) :
    hat u k i + (u i).Q (m - k) * hat u k i ≤ leafBound u i :=
  (Finset.single_le_sum (f := fun k => hat u k i + (u i).Q (m - k) * hat u k i)
    (fun _ _ => zero_le) (Finset.mem_Ico.mpr ⟨h₁,hk⟩)).trans le_add_self

theorem hat_row (h₁ : 1 ≤ k) (hk : k < m) : hat u k ≲ leafBound u :=
  .of_le fun i => le_self_add.trans (term_le h₁ hk i)

theorem product_row (h₁ : 1 ≤ k) (hk : k < m) (h : a + k ≤ m) :
    (fun i => (u i).Q a * hat u k i) ≲ leafBound u :=
  (((SpatialLeaf.Q_row (by omega : a ≤ m - k)).comp u).mul (.refl (hat u k))).le_right
    fun i => le_add_self.trans (term_le h₁ hk i)

end Terms

/-- The array is bounded like `v`. -/
structure Below {κ : Type*} [Fintype κ] (w : FamilyArray u κ) : Prop where
  six : ∀ s, w.row 6 s ≲ hat u (s + 1)
  three : ∀ s, w.row 3 s ≲ hat u s

theorem unknown_below : Below u (unknown u) where
  six _ := .of_le fun _ => le_self_add
  three _ := .of_le fun _ => le_add_self.trans le_add_self

theorem vel_below : Below u (part u .vel) where
  six s := (vector_part u s 6).1 ▸ (unknown_below u).six s
  three s := (vector_part u s 3).1 ▸ (unknown_below u).three s

theorem boost_below : Below u (part u .boost) := by
  have h (p : ℝ≥0∞) (s : ℕ) : (part u .boost).row p s ≲ (unknown u).row p s := by
    rw [(vector_part u s p).2.2]
    exact image_row (LinearMap.funLeft ℝ ℝ Sum.inl) (unknown u) p s
  exact ⟨fun s => (h 6 s).trans ((unknown_below u).six s),
    fun s => (h 3 s).trans ((unknown_below u).three s)⟩

section Pairings

variable {u} {κ κ' : Type*} [Fintype κ] [Fintype κ'] {U : FamilyArray u κ} {w : FamilyArray u κ'}
  {r : ℝ≥0∞} {a s : ℕ}

/-- The rows `U_r d^s v` of the table. -/
theorem tagged_pairing (hU : Tagged U) (hw : Below u w) (hm : 2 ≤ m) (h : a + s + 1 = m)
    (hr : r = 2 ∨ r = 3) : Pairing U w r a s (leafBound u) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hs : s = m - 1 := by omega
    subst hs
    rcases hr with rfl | rfl
    · exact ⟨6,3,Exponent.six_three,_,_,hU.six 0 (by omega),hw.three _,
        product_row (by omega) (by omega) (by omega)⟩
    · exact ⟨⊤,3,Exponent.top_add _,_,_,hU.top 0 (by omega),hw.three _,
        product_row (by omega) (by omega) (by omega)⟩
  · rcases hr with rfl | rfl
    · exact ⟨3,6,Exponent.three_six,_,_,hU.three a (by omega),hw.six s,
        product_row (by omega) (by omega) (by omega)⟩
    · exact ⟨6,6,Exponent.six_six,_,_,hU.six a (by omega),hw.six s,
        product_row (by omega) (by omega) (by omega)⟩

/-- The rows `Z_r d^s v` of the table. -/
theorem high_pairing (hU : High U) (hw : Below u w) (h : a + s + 2 = m) (hr : r = 2 ∨ r = 3) :
    Pairing U w r a s (leafBound u) := by
  rcases hr with rfl | rfl
  · exact ⟨3,6,Exponent.three_six,_,_,hU.three a (by omega),hw.six s,
      product_row (by omega) (by omega) (by omega)⟩
  · exact ⟨6,6,Exponent.six_six,_,_,hU.six a (by omega),hw.six s,
      product_row (by omega) (by omega) (by omega)⟩

theorem high_vel {j : ℕ} (h : j + 2 = m) (hr : r = 2 ∨ r = 3) (hU : High U) (hw : Below u w) :
    (U.tensor w).row r j ≲ leafBound u :=
  tensor_row (by rcases hr with rfl | rfl <;> norm_num) fun a b hab =>
    high_pairing hU hw (by omega) hr

/-- The rows `H_r H_s d^t v` of the commutator. -/
theorem commutator_triple {b c : ℕ} (hU : Low U) (h : a + b + c + 2 = m) (hr : r = 2 ∨ r = 3) :
    Triple U U (unknown u) r a b c (leafBound u) := by
  have hw {a' : ℕ} (h' : a' + b + (c + 1) ≤ m) :
      (fun i => (u i).Q a' * (u i).Q b * hat u (c + 1) i) ≲ leafBound u :=
    (((SpatialLeaf.weight_product (by omega)).comp u).mul (.refl (hat u (c + 1)))).trans
      (product_row (by omega) (by omega) h')
  rcases hr with rfl | rfl
  · exact ⟨6,6,6,by rw [Exponent.six_six,Exponent.three_six],_,_,_,hU.six a (by omega),
      hU.six b (by omega),(unknown_below u).six c,hw (by omega)⟩
  · exact ⟨⊤,6,6,by rw [Exponent.top_add,Exponent.six_six],_,_,_,hU.top a (by omega),
      hU.six b (by omega),(unknown_below u).six c,hw (by omega)⟩

end Pairings

/-! ### The Laplacian on one leaf -/

section Leaf

variable {u} (hu : ∀ i, (u i).Temporal) {r : ℝ≥0∞} {j : ℕ}
include hu

theorem lapse_range (i : ι) (y : (u i).leaf) :
    lapse (u i).I (u i).g (u i).t ((u i).map y) ∈ Icc (1/2) (3/2) :=
  ⟨((hu i).lapse (u i).s y).1,((hu i).lapse (u i).s y).2.trans (by norm_num)⟩

variable {κ : Type*} [Fintype κ]

/-- The jets of the source `G` with `m - 2` letters. -/
theorem source_jets (h : j + 2 = m) (hr : r = 2 ∨ r = 3) (c : κ → Entry sourceRows → ℝ[T;T⁻¹]) :
    (evaluated u c).row r j ≲ leafBound u := by
  have hm : 1 ≤ m := by omega
  have hr' : 1 ≤ r := by rcases hr with rfl | rfl <;> norm_num
  have hN {W : List Factor} (c : κ → Choice W → ℝ[T;T⁻¹]) : Mult (coefs u c) :=
    laurent_mult u (lapse_range hu) hm _
  have hH := conn_class (u := u) hm
  have hZ := first_class (u := u) hm
  have hU := tag_class (u := u) hm
  have hb : (fun i => ENNReal.ofReal (u i).η * (u i).Q (j + 2)) ≲ leafBound u :=
    h ▸ budget_row u
  refine evaluated_jets hr' c fun W hW c => ?_
  simp only [sourceRows,List.mem_cons,List.not_mem_nil,or_false] at hW
  rcases hW with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hT : High ((coefs u c).tensor (part u .temporal)) := (hN c).high (temporal_class hm)
    exact rowArray_two c ((hT.high_row hZ h.le hr).trans hb)
  · have hT : High (((coefs u c).tensor (part u .conn)).tensor (part u .conn)) :=
      ((hN c).low hH).high hH
    exact rowArray_three c ((hT.high_row hZ h.le hr).trans hb)
  · have hT : High (((coefs u c).tensor (part u .conn)).tensor (part u .conn)) :=
      ((hN c).low hH).high hH
    have hT' : High ((part u .conn).tensor (part u .conn)) := hH.high hH
    exact rowArray_four c ((hT.high_row hT' h.le hr).trans hb)
  · have hT : Tagged ((coefs u c).tensor (part u .tag)) := (hN c).tagged hU
    exact rowArray_two c (tensor_row hr' fun a b hab =>
      (tagged_pairing hT (unknown_below u) (by omega) (by omega) hr).dvel)
  · have hT : High (((coefs u c).tensor (part u .tag)).tensor (part u .conn)) :=
      ((hN c).low hU.toLow).high hH
    exact rowArray_three c (high_vel h hr hT (vel_below u))
  · have hT : High ((coefs u c).tensor (part u .first)) := (hN c).high hZ
    exact rowArray_two c (high_vel h hr hT (boost_below u))
  · have hT : High (((coefs u c).tensor (part u .conn)).tensor (part u .conn)) :=
      ((hN c).low hH).high hH
    exact rowArray_three c (high_vel h hr hT (boost_below u))

/-- The jets of the fluxes `G_i` with `m - 1` letters. -/
theorem flux_jets (h : j + 2 = m) (hr : r = 2 ∨ r = 3) (c : κ → Entry fluxRows → ℝ[T;T⁻¹]) :
    (evaluated u c).row r (j + 1) ≲ leafBound u := by
  have hm : 1 ≤ m := by omega
  have hr' : 1 ≤ r := by rcases hr with rfl | rfl <;> norm_num
  have hN {W : List Factor} (c : κ → Choice W → ℝ[T;T⁻¹]) : Mult (coefs u c) :=
    laurent_mult u (lapse_range hu) hm _
  have hH := conn_class (u := u) hm
  have hb : (fun i => ENNReal.ofReal (u i).η * (u i).Q (j + 1 + 1)) ≲ leafBound u :=
    h ▸ budget_row u
  refine evaluated_jets hr' c fun W hW c => ?_
  simp only [fluxRows,List.mem_cons,List.not_mem_nil,or_false] at hW
  rcases hW with rfl | rfl | rfl
  · have hT : Low ((coefs u c).tensor (part u .conn)) := (hN c).low hH
    exact rowArray_two c ((hT.high_row (first_class hm) h.le hr).trans hb)
  · have hT : High (((coefs u c).tensor (part u .conn)).tensor (part u .conn)) :=
      ((hN c).low hH).high hH
    exact rowArray_three c ((hT.low_row hH h.le hr).trans hb)
  · have hT : Tagged ((coefs u c).tensor (part u .tag)) := (hN c).tagged (tag_class hm)
    exact rowArray_two c (tensor_row hr' fun a b hab =>
      tagged_pairing hT (vel_below u) (by omega) (by omega) hr)

/-- The Laplacian of the jets of order `m - 2`. -/
theorem commuted_row (h : j + 2 = m) (hr : r = 2 ∨ r = 3) :
    ((unknown u).jets j).lap.row r 0 ≲ leafBound u := by
  obtain ⟨c,c',hc⟩ := reduced_equation.{u₃,u₁,u₂}
  have hm : 1 ≤ m := by omega
  have hr' : 1 ≤ r := by rcases hr with rfl | rfl <;> norm_num
  have hA := connection_class (u := u) hm
  refine lap_row hr' ?_ (fun a b hab => ?_) fun a b c hab =>
    commutator_triple hA.toLow (by omega) hr
  · let Y := evaluated u fun a : Fin 3 × TemporalIndex => c' a.2 a.1
    have hq (i : ι) (b : TemporalIndex) : ReducedForm (u i).C
        (fun p => temporalVector (u i).C p b) (c b) (c' b) := (hc (u i).h).1 b
    have he : (unknown u).lap = ((evaluated u c).join Y.grad).image (LinearMap.pi fun b =>
        LinearMap.proj (Sum.inl b) + ∑ l : Fin 3, LinearMap.proj (Sum.inr (l,(l,b)))) := by
      refine ext_val fun i q b => ?_
      refine ((hq i b).equation q).trans ?_
      simp only [FamilyArray.image,LinearMap.pi_apply,LinearMap.add_apply,LinearMap.sum_apply,
        LinearMap.proj_apply,join_left,join_right,grad_val]
      refine congrArg₂ (· + ·) (evaluated_apply c i q b).symm (Finset.sum_congr rfl fun l _ => ?_)
      rw [evaluated_val u _ i (l,b)]
    rw [he]
    exact (image_row _ _ _ _).trans (join_row hr' (source_jets hu h hr c)
      (grad_row Y r j ▸ flux_jets hu h hr _))
  · exact (tagged_pairing hA (unknown_below u) (by omega) (by omega) hr).grad

/-- The highest derivatives on the leaves with a finite bound. -/
theorem leaf_rows (hm : 2 ≤ m) (hf : ∀ i, leafBound u i < ⊤) :
    (unknown u).row 6 (m - 1) ≲ leafBound u ∧ (unknown u).row 2 m ≲ leafBound u ∧
      (unknown u).row 3 m ≲ leafBound u := by
  obtain ⟨j,h⟩ : ∃ j, j + 2 = m := ⟨m - 2,by omega⟩
  have hv := hat_row (u := u) (k := j + 1) (by omega) (by omega)
  have h₆ : (unknown u).row 6 j ≲ leafBound u := .trans (.of_le fun _ => le_self_add) hv
  have h₂ : (unknown u).row 2 (j + 1) ≲ leafBound u :=
    .trans (.of_le fun _ => le_self_add.trans le_add_self) hv
  have h₃ : (unknown u).row 3 (j + 1) ≲ leafBound u :=
    .trans (.of_le fun _ => le_add_self.trans le_add_self) hv
  have l₂ := commuted_row hu h (.inl rfl)
  have l₃ := commuted_row hu h (.inr rfl)
  have hA := connection_class (u := u) (by omega : 1 ≤ m)
  have hp : ((connection u).tensor ((unknown u).jets j).grad).row 3 0 ≲ leafBound u := by
    refine tensor_row (by norm_num) fun a b hab => ?_
    obtain ⟨rfl,rfl⟩ : a = 0 ∧ b = 0 := by omega
    refine ⟨⊤,3,Exponent.top_add _,_,_,hA.top 0 (by omega),?_,
      product_row (u := u) (k := j + 1) (by omega) (by omega) (by omega)⟩
    rw [grad_row,jets_row,add_comm]
    exact (unknown_below u).three (j + 1)
  have t₂ : (unknown u).row 2 (j + 2) ≲ leafBound u := (second_row (unknown u)
    (fun i => h₆.lt_top (hf i)) (fun i => h₂.lt_top (hf i)) fun i => l₂.lt_top (hf i)).trans
      (l₂.add h₂)
  have t₃ : (unknown u).row 3 (j + 2) ≲ leafBound u := (hessian_row
    (fun i => (hu i).bounds (u i).s) (unknown u) (fun i => h₃.lt_top (hf i))
      fun i => l₃.lt_top (hf i)).trans ((l₃.add h₃).add hp)
  have t₆ : (unknown u).row 6 (j + 1) ≲ leafBound u := (sobolev_row (unknown u)
    (fun i => ⟨2,by norm_num,by simp,h₂.lt_top (hf i)⟩) fun i => t₂.lt_top (hf i)).trans t₂
  have he : m - 1 = j + 1 := by omega
  rw [he]
  rw [h] at t₂ t₃
  exact ⟨t₆,t₂,t₃⟩

end Leaf

/-! ### Integration in time -/

section Time

open SliceMeasurable (timeMeasure)

variable {Λ : SpatialConstants} {m k : ℕ}

/-- The spatial leaves of all data at one order. -/
abbrev leaves (x : TemporalLeaf.{u₁,u₂,u₃,u₄} Λ m) : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m :=
  x.toSpatialLeaf

set_option linter.checkUnivs false in
/-- A datum and one of its times. -/
abbrev Moment (Λ : SpatialConstants) (m : ℕ) : Type _ :=
  Σ D : TemporalModel.{u₁,u₂,u₃,u₄} Λ m, D.K.interval

/-- The time measure of a datum. -/
def clock (D : TemporalModel.{u₁,u₂,u₃,u₄} Λ m) : Measure D.K.interval := timeMeasure _

/-- The weights of a datum. -/
def weight (D : TemporalModel.{u₁,u₂,u₃,u₄} Λ m) (k : ℕ) : ℝ≥0∞ := D.h.sizeQ D.K D.B D.η m k

/-- The norms of the jets of `v` on the leaves of a datum. -/
def profile (p : ℝ≥0∞) (j : ℕ) (z : Moment.{u₁,u₂,u₃,u₄} Λ m) : ℝ≥0∞ :=
  (z.1.h.over z.1.K).slice p (jet z.1.C j (temporalVector z.1.C)) z.2

/-- The sum of the leaf norms in `V_k(v)` on the leaves of a datum. -/
def total (k : ℕ) (z : Moment.{u₁,u₂,u₃,u₄} Λ m) : ℝ≥0∞ :=
  profile 6 (k - 1) z + (profile 2 k z + profile 3 k z)

/-- The bound of the products on the leaves of a datum. -/
def timeBound (z : Moment.{u₁,u₂,u₃,u₄} Λ m) : ℝ≥0∞ := ENNReal.ofReal z.1.η * weight z.1 m +
  ∑ k ∈ Finset.Ico 1 m, (total k z + weight z.1 (m - k) * total k z)

theorem bound_eq (D : TemporalModel.{u₁,u₂,u₃,u₄} Λ m) (s : D.K.interval) :
    leafBound leaves (D.leafAt s) = timeBound ⟨D,s⟩ := rfl

theorem slice_measurable (D : TemporalModel.{u₁,u₂,u₃,u₄} Λ m) (p : ℝ≥0∞) (j : ℕ) :
    Measurable ((D.h.over D.K).slice p (jet D.C j (temporalVector D.C))) :=
  D.h.profile D.K D.chart (SmoothArray.jet (temporalVector_smooth D.C) j) p

theorem profile_regular (p : ℝ≥0∞) (j : ℕ) :
    Regular (profile.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m) p j) :=
  fun D => slice_measurable D p j

theorem total_regular (k : ℕ) : Regular (total.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m) k) :=
  (profile_regular 6 (k - 1)).add ((profile_regular 2 k).add (profile_regular 3 k))

theorem constant_regular (a : TemporalModel.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞) :
    Regular fun z : Moment.{u₁,u₂,u₃,u₄} Λ m => a z.1 :=
  fun D => (measurable_const : Measurable fun _ : D.K.interval => a D)

theorem constant_time (p : ℝ≥0∞) (a : TemporalModel.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞) :
    size clock p (fun z => a z.1) ≲ a := .of_le fun D => by
  refine (eLpNorm_le_of_ae_enorm_bound (C := a D) (.of_forall fun _ => le_rfl)).trans ?_
  rw [clock,Leaves.time_univ,smul_eq_mul]
  exact mul_le_of_le_one_right zero_le (ENNReal.rpow_le_one
    ((measure_mono D.K.subset).trans D.h.length) (inv_nonneg.mpr ENNReal.toReal_nonneg))

theorem weight_time {a b : ℕ} (h : a + b ≤ m) :
    (fun D : TemporalModel.{u₁,u₂,u₃,u₄} Λ m => weight D a * weight D b) ≲
      fun D => weight D (a + b) :=
  (SpatialLeaf.weight_product h).comp fun D : TemporalModel.{u₁,u₂,u₃,u₄} Λ m =>
    leaves (D.leafAt ⟨D.K.left,left_mem_Icc.mpr D.K.le⟩)

theorem weight_mono {a b : ℕ} (h : a ≤ b) (D : TemporalModel.{u₁,u₂,u₃,u₄} Λ m) :
    weight D a ≤ weight D b :=
  (leaves (D.leafAt ⟨D.K.left,left_mem_Icc.mpr D.K.le⟩)).Q_mono h

theorem profile_time (D : TemporalModel.{u₁,u₂,u₃,u₄} Λ m) (p : ℝ≥0∞) (j : ℕ) :
    size clock 2 (profile p j) D = (D.h.over D.K).mixed 2 p (jet D.C j (temporalVector D.C)) := rfl

/-- The square integral of the leaf norms by `V_k(v)`. -/
theorem total_sizeV (k : ℕ) : size clock 2 (total.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m) k) ≲
    fun D => D.h.sizeV D.K (temporalVector D.C) k := by
  have h₆ : size clock 2 (profile.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m) 6 (k - 1)) ≲
      fun D => D.h.sizeV D.K (temporalVector D.C) k := .of_le fun D => by
    rw [profile_time]
    exact le_self_add
  have hm {p : ℝ≥0∞} (hp : p ∈ [(2:ℝ≥0∞),3]) :
      size clock 2 (profile.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m) p k) ≲
        fun D => D.h.sizeV D.K (temporalVector D.C) k := .of_le fun D => by
    rw [profile_time]
    exact ((D.h.over D.K).mixed_le_meet 2 (ps := [2,3]) hp).trans le_add_self
  exact Leafwise.size_add (by norm_num) (profile_regular 6 (k - 1))
    ((profile_regular 2 k).add (profile_regular 3 k)) h₆
      (Leafwise.size_add (by norm_num) (profile_regular 2 k) (profile_regular 3 k)
        (hm (by simp)) (hm (by simp)))

/-- The square integrals of the lower derivatives. -/
theorem total_time (h₁ : 1 ≤ k) (hk : k < m) :
    size clock 2 (total.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m) k) ≲
      fun D => ENNReal.ofReal D.η * weight D k :=
  (total_sizeV k).trans (.of_real (Λ.step k) fun D => (D.temporal.vector k h₁ hk).trans_eq (by
    rw [ENNReal.ofReal_mul (zero_le_one.trans (Λ.one_le_step k)),mul_assoc,weight]))

/-- One term of the bound. -/
theorem term_time (h₁ : 1 ≤ k) (hk : k < m) :
    size clock 2 (fun z : Moment.{u₁,u₂,u₃,u₄} Λ m => weight z.1 (m - k) * total k z) ≲
      fun D => ENNReal.ofReal D.η * weight D m := by
  have hw := weight_time.{u₁,u₂,u₃,u₄} (Λ := Λ) (by omega : m - k + k ≤ m)
  rw [Nat.sub_add_cancel hk.le] at hw
  have h := Leafwise.size_mul (μ := clock.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m))
    (f := fun z => weight z.1 (m - k)) (g := total k) (F := fun D => weight D (m - k))
    (G := fun D => ENNReal.ofReal D.η * weight D k) (Exponent.top_add 2)
    (constant_regular fun D => weight D (m - k)) (total_regular k)
    (constant_time ⊤ fun D => weight D (m - k)) (total_time h₁ hk)
  exact h.trans (.le_of (fun D => (mul_left_comm _ _ _).le) ((Dominated.refl _).mul hw))

theorem terms_regular (k : ℕ) : Regular
    fun z : Moment.{u₁,u₂,u₃,u₄} Λ m => total k z + weight z.1 (m - k) * total k z :=
  (total_regular k).add ((constant_regular fun D => weight D (m - k)).mul (total_regular k))

theorem bound_regular : Regular (timeBound.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m)) :=
  (constant_regular fun D => ENNReal.ofReal D.η * weight D m).add
    (Regular.sum (Finset.Ico 1 m) fun k _ => terms_regular k)

/-- The square integral of the bound on the leaves. -/
theorem bound_time : size clock 2 (timeBound.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m)) ≲
    fun D => ENNReal.ofReal D.η * weight D m := by
  let f (z : Moment.{u₁,u₂,u₃,u₄} Λ m) : ℝ≥0∞ := ENNReal.ofReal z.1.η * weight z.1 m
  have hf : Regular f := constant_regular fun D => ENNReal.ofReal D.η * weight D m
  have ht : size clock 2 (fun z : Moment.{u₁,u₂,u₃,u₄} Λ m => ∑ k ∈ Finset.Ico 1 m,
      (total k z + weight z.1 (m - k) * total k z)) ≲ fun D => ENNReal.ofReal D.η * weight D m :=
    Leafwise.size_sum (by norm_num) _ (fun k _ => terms_regular k) fun k hk => by
      obtain ⟨h₁,hk⟩ := Finset.mem_Ico.mp hk
      exact Leafwise.size_add (by norm_num) (total_regular k)
        ((constant_regular fun D => weight D (m - k)).mul (total_regular k))
        ((total_time h₁ hk).le_right fun D => mul_le_mul_right (weight_mono hk.le D) _)
        (term_time h₁ hk)
  exact Leafwise.size_add (f := f) (by norm_num) hf (Regular.sum _ fun k _ => terms_regular k)
    (constant_time 2 fun D => ENNReal.ofReal D.η * weight D m) ht

/-- The norm `V_k` of an array by the square integral of a common bound for its leaf norms. -/
theorem sizeV_le (D : TemporalModel.{u₁,u₂,u₃,u₄} Λ m) {κ : Type*} [Fintype κ] {z : D.M → κ → ℝ}
    (k : ℕ) {B : D.K.interval → ℝ≥0∞} (h : ∀ s, (D.h.over D.K).slice 6 (jet D.C (k - 1) z) s +
      ((D.h.over D.K).slice 2 (jet D.C k z) s + (D.h.over D.K).slice 3 (jet D.C k z) s) ≤ B s) :
    D.h.sizeV D.K z k ≤ 2 * eLpNorm B 2 (clock D) :=
  (D.h.over D.K).mixed_pair h 2

theorem sizeV_total (D : TemporalModel.{u₁,u₂,u₃,u₄} Λ m) (k : ℕ) :
    D.h.sizeV D.K (temporalVector D.C) k ≤ 2 * size clock 2 (total k) D :=
  sizeV_le D k (B := fun s => total k ⟨D,s⟩) fun s => le_refl (total k ⟨D,s⟩)

end Time

end TemporalUpgrade

open TemporalUpgrade FamilyArray in
/-- **Lemma** `st:fd176-1:upgrade`. The constant depends only on the order and the constants of
the datum. -/
theorem temporal_upgrade (Λ : SpatialConstants) {m : ℕ} (hm : 2 ≤ m) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ D : TemporalModel.{u₁,u₂,u₃,u₄} Λ m, D.h.sizeV D.K (temporalVector D.C) m ≤
      ENNReal.ofReal (c * D.η) * D.h.sizeQ D.K D.B D.η m m := by
  let R (x : TemporalLeaf.{u₁,u₂,u₃,u₄} Λ m) : ℝ≥0∞ := (unknown leaves).row 6 (m - 1) x +
    ((unknown leaves).row 2 m x + (unknown leaves).row 3 m x)
  have hR : R ≲ leafBound leaves := by
    let V (x : {x : TemporalLeaf.{u₁,u₂,u₃,u₄} Λ m // leafBound leaves x < ⊤}) := leaves x.1
    obtain ⟨h₆,h₂,h₃⟩ := leaf_rows (u := V) (fun x => x.1.temporal) hm fun x => x.2
    obtain ⟨c,hc,h⟩ := (h₆.add (h₂.add h₃)).bound
    refine .of_real c fun x => ?_
    by_cases hx : leafBound leaves x < ⊤
    · exact h ⟨x,hx⟩
    · rw [not_lt_top_iff.mp hx,ENNReal.mul_top]
      · exact le_top
      · exact (ENNReal.ofReal_pos.mpr (one_pos.trans_le hc)).ne'
  have ht : TemporalUpgrade.total.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m) m ≲ timeBound :=
    hR.comp fun z : Moment.{u₁,u₂,u₃,u₄} Λ m => z.1.leafAt z.2
  obtain ⟨c,hc,h⟩ := ((Leafwise.size_mono (μ := clock) bound_regular ht 2).trans bound_time).bound
  refine ⟨2 * c,by linarith,fun D => (sizeV_total D m).trans ?_⟩
  rw [mul_assoc 2 c,ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat,mul_assoc,
    ENNReal.ofReal_mul (zero_le_one.trans hc),mul_assoc]
  exact mul_le_mul_right (h D) 2

end Curvature.Recovery
