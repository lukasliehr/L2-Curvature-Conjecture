import Curvature.Recovery.Order.TemporalEnergy
import Curvature.Recovery.Order.TemporalUpgrade

/-!
# The temporal connection at the common threshold

Theorem `st:a25-temporal-inverse:estimate`. The threshold is the one of the first-order estimate
and is chosen before the order. The bounds of the unknown `v = (dTn,Tq)` give those of
`TA₀ = M(n)v + P`. In the derivatives of `M(n)v` a differentiated coefficient `n⁻¹` occurs only
with the boost `v_b = dTn`, whose own `L² ∩ L³` norm is bounded by `C₀ η`. The remainder `P` is a
sum of products of `k + q` with the acceleration, and its jets are bounded by the weights.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology LaurentPolynomial Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery

open Leafwise (Regular size)
open Optical.FixedFace (Dominated)

namespace TemporalInverse

open FamilyArray TemporalUpgrade

variable {Λ : SpatialConstants} {m : ℕ} {ι : Type*} (u : ι → SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m)

/-- The array `TA₀`. -/
def rates : FamilyArray u (Unit × Fin 4 × Fin 4) :=
  ⟨fun i => time (u i).C (temporalField (u i).C),fun i => (u i).smooth_A₀.time⟩

/-- The sum `k + q` of the second form and the temporal rotation. -/
def brackets : FamilyArray u (Fin 3 × Fin 3) :=
  ⟨fun i => bracketField (u i).C,fun i => (notation_smooth (u i).C).2.2⟩

/-- The coefficient `n⁻¹`. -/
def inverse : FamilyArray u Unit :=
  laurent u fun _ => LaurentPolynomial.C 1 * LaurentPolynomial.T (-1)

/-- The terms of `TA₀`. -/
abbrev Terms : Type := ((Unit × Fin 3) ⊕ TemporalIndex) ⊕ (Fin 3 × Fin 3) × Fin 3

/-- The boost entry `n⁻¹ (v_b)_i + ∑_m (k_im + q^m_i) a_m`. -/
def boostForm (i : Fin 3) : (Terms → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj (.inl (.inl ((),i))) + ∑ m : Fin 3, LinearMap.proj (.inr ((i,m),m))

/-- The entries of `M(n)v + P` as linear forms. -/
def rateForm : Fin 4 → Fin 4 → (Terms → ℝ) →ₗ[ℝ] ℝ :=
  Fin.cases (Fin.cases 0 boostForm) fun j =>
    Fin.cases (boostForm j) fun i => LinearMap.proj (.inl (.inr (.inr (j,i))))

theorem rates_eq : rates u = ((((inverse u).tensor (boosts u)).join (unknown u)).join
    ((brackets u).tensor (accel u))).image (LinearMap.pi fun b => rateForm b.2.1 b.2.2) := by
  refine ext_val fun i q b => ?_
  obtain ⟨⟨⟩,α,β⟩ := b
  let J := (((inverse u).tensor (boosts u)).join (unknown u)).join ((brackets u).tensor (accel u))
  have hn : (inverse u).val i q () = (lapse (u i).I (u i).g (u i).t q)⁻¹ := by
    refine (Connection.evalAt_monomial 1 (-1) _).trans ?_
    rw [one_mul,zpow_neg_one]
  have hb (j : Fin 3) : boostForm j (J.val i q) =
      (lapse (u i).I (u i).g (u i).t q)⁻¹ * temporalVector (u i).C q (.inl j) +
        ∑ m, ((u i).C.k j m q + (u i).C.q q m j) * (u i).C.a m q := by
    simp only [boostForm,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.proj_apply]
    rw [← hn]
    rfl
  have h := congrFun (congrFun (temporal_matrix (u i).C q) α) β
  refine h.trans ?_
  change _ = rateForm α β (J.val i q)
  cases α using Fin.cases with
  | zero =>
    cases β using Fin.cases with
    | zero => exact add_zero _
    | succ j => exact (hb j).symm
  | succ j =>
    cases β using Fin.cases with
    | zero => exact (hb j).symm
    | succ l => exact add_zero _

variable {u}

section Rows

variable (hm : 1 ≤ m)
include hm

theorem brackets_class : Low (brackets u) := by
  let B : FamilyArray u _ := ⟨fun i => (u i).bothH,fun i => (u i).smooth_bothH⟩
  have he : brackets u = B.image SpatialLeaf.bracketMap := ext_val fun i q b =>
    congrFun (congrFun (u i).bracket_projection q) b
  rw [he]
  exact ⟨fun j hj => (image_row _ _ _ _).trans ((SpatialLeaf.bothH_six hm hj).comp u),
    fun j hj => (image_row _ _ _ _).trans ((SpatialLeaf.bothH_top hm hj).comp u)⟩

theorem accel_six {j : ℕ} (hj : j ≤ m) : (accel u).row 6 j ≲ fun i => (u i).Q j :=
  .trans (.of_le fun i => (u i).norm_mono 6 fun q =>
    ((u i).jet_joined (u i).a (Recovery.grad (u i).C (u i).B') j q).2.1.trans
      ((u i).jet_joined (u i).A (joined (u i).a (Recovery.grad (u i).C (u i).B')) j q).2.2)
    ((SpatialLeaf.firstX_six hm hj).comp u)

/-- The remainder `P`. In `L²` the exponents `(6,3)` with the indices `(r,s)` suffice for all
`r + s = m`. -/
theorem remainder_rows : ((brackets u).tensor (accel u)).row 6 (m - 1) ≲ leafBound u ∧
    ((brackets u).tensor (accel u)).row 2 m ≲ leafBound u ∧
    ((brackets u).tensor (accel u)).row 3 m ≲ leafBound u := by
  have hB := brackets_class (u := u) hm
  have hw {a b : ℕ} (h : a + b = m) : (fun i => (u i).Q a * (u i).Q b) ≲ leafBound u :=
    .trans (h ▸ (SpatialLeaf.weight_add h.le).comp u) (budget_row u)
  refine ⟨tensor_row (by norm_num) fun a b hab => ⟨6,⊤,by rw [ENNReal.inv_top,add_zero],_,_,
      hB.six a (by omega),accel_top u hm (by omega),hw (by omega)⟩,
    tensor_row (by norm_num) fun a b hab => ⟨6,3,Exponent.six_three,_,_,hB.six a (by omega),
      (SpatialLeaf.acceleration_three (by omega)).comp u,hw hab⟩,
    tensor_row (by norm_num) fun a b hab => ⟨6,6,Exponent.six_six,_,_,hB.six a (by omega),
      accel_six hm (by omega),hw hab⟩⟩

variable (hu : ∀ i, (u i).Temporal)
include hu

/-- The derivatives of `n⁻¹ v_b`. -/
theorem boost_rows : ((inverse u).tensor (boosts u)).row 6 (m - 1) ≲
      (fun i => leafBound u i + hat u m i) ∧
    ∀ p ∈ [(2:ℝ≥0∞),3], ((inverse u).tensor (boosts u)).row p m ≲
      fun i => leafBound u i + hat u m i := by
  have hN : Mult (inverse u) := laurent_mult u (lapse_range hu) hm _
  have hv (p : ℝ≥0∞) (s : ℕ) : (boosts u).row p s ≲ (unknown u).row p s :=
    image_row (LinearMap.funLeft ℝ ℝ Sum.inl) (unknown u) p s
  have hb {F : ι → ℝ≥0∞} (h : F ≲ leafBound u) : F ≲ fun i => leafBound u i + hat u m i :=
    h.le_right fun _ => le_self_add
  have h₁ : (fun i => 1 * hat u m i) ≲ fun i => leafBound u i + hat u m i :=
    .of_le fun i => (one_mul _).trans_le le_add_self
  constructor
  · refine tensor_row (by norm_num) fun a s hab => ?_
    have h₆ : (boosts u).row 6 s ≲ hat u (s + 1) := (hv 6 s).trans ((unknown_below u).six s)
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · obtain rfl : m = s + 1 := by omega
      exact ⟨⊤,6,Exponent.top_add _,_,_,hN.zero,h₆,h₁⟩
    · exact ⟨⊤,6,Exponent.top_add _,_,_,hN.succ a ha (by omega),h₆,
        hb (product_row (by omega) (by omega) (by omega))⟩
  · intro p hp
    have hh (s : ℕ) : (boosts u).row p s ≲ hat u s := (hv p s).trans (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl
      exacts [.of_le fun _ => le_self_add.trans le_add_self,(unknown_below u).three s])
    have hp' : 1 ≤ p := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl <;> norm_num
    refine tensor_row hp' fun a s hab => ?_
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · obtain rfl : m = s := by omega
      exact ⟨⊤,p,Exponent.top_add _,_,_,hN.zero,hh _,h₁⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · obtain rfl : m = a := by omega
      exact ⟨⊤,p,Exponent.top_add _,_,_,hN.succ _ ha le_rfl,boost_low u hu hp,
        hb (.le_of (fun i => (mul_comm _ _).le) (budget_row u))⟩
    · exact ⟨⊤,p,Exponent.top_add _,_,_,hN.succ a ha (by omega),hh s,
        hb (product_row (by omega) (by omega) (by omega))⟩

/-- The leaf norms of `TA₀` by those of `v`. -/
theorem rates_rows : (rates u).row 6 (m - 1) ≲ (fun i => leafBound u i + hat u m i) ∧
    (rates u).row 2 m ≲ (fun i => leafBound u i + hat u m i) ∧
    (rates u).row 3 m ≲ fun i => leafBound u i + hat u m i := by
  obtain ⟨b₆,b₂₃⟩ := boost_rows hm hu
  obtain ⟨r₆,r₂,r₃⟩ := remainder_rows (u := u) hm
  have hb {F : ι → ℝ≥0∞} (h : F ≲ leafBound u) : F ≲ fun i => leafBound u i + hat u m i :=
    h.le_right fun _ => le_self_add
  have hv {F : ι → ℝ≥0∞} (h : ∀ i, F i ≤ hat u m i) : F ≲ fun i => leafBound u i + hat u m i :=
    .of_le fun i => (h i).trans le_add_self
  rw [rates_eq]
  exact ⟨(image_row _ _ _ _).trans (join_row (by norm_num) (join_row (by norm_num) b₆
      (hv fun i => le_self_add)) (hb r₆)),
    (image_row _ _ _ _).trans (join_row (by norm_num) (join_row (by norm_num) (b₂₃ 2 (by simp))
      (hv fun i => le_self_add.trans le_add_self)) (hb r₂)),
    (image_row _ _ _ _).trans (join_row (by norm_num) (join_row (by norm_num) (b₂₃ 3 (by simp))
      (hv fun i => le_add_self.trans le_add_self)) (hb r₃))⟩

end Rows

/-- The bound of `V_m` by `V_m(v)`, without a condition on `η`. -/
theorem rates_time (hm : 1 ≤ m) : (fun D : TemporalModel.{u₁,u₂,u₃,u₄} Λ m => D.h.sizeV₀ D.K m) ≲
    fun D => ENNReal.ofReal D.η * weight D m + D.h.sizeV D.K (temporalVector D.C) m := by
  obtain ⟨h₆,h₂,h₃⟩ := rates_rows (u := leaves.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m)) hm
    fun x => x.temporal
  obtain ⟨c,hc,h⟩ := (h₆.add (h₂.add h₃)).bound
  let B (z : Moment.{u₁,u₂,u₃,u₄} Λ m) : ℝ≥0∞ := timeBound z + total m z
  have hB : Regular B := bound_regular.add (total_regular m)
  have ht : size clock 2 B ≲ fun D : TemporalModel.{u₁,u₂,u₃,u₄} Λ m =>
      ENNReal.ofReal D.η * weight D m + D.h.sizeV D.K (temporalVector D.C) m :=
    Leafwise.size_add (by norm_num) bound_regular (total_regular m)
      (bound_time.le_right fun _ => le_self_add) ((total_sizeV m).le_right fun _ => le_add_self)
  have hc' : (fun z => ENNReal.ofReal c * B z) ≲ B := .of_real c fun _ => le_rfl
  have hV (D : TemporalModel.{u₁,u₂,u₃,u₄} Λ m) :
      D.h.sizeV₀ D.K m ≤ 2 * size clock 2 (fun z => ENNReal.ofReal c * B z) D :=
    sizeV_le D m (B := fun s => ENNReal.ofReal c * B ⟨D,s⟩) fun s => h (D.leafAt s)
  exact .le_of hV (((Leafwise.size_mono (μ := clock) hB hc' 2).trans ht).natCast_mul 2)

end TemporalInverse

/-- **Theorem** `st:a25-temporal-inverse:estimate`. The threshold depends only on `C₀` and `C_sc`
and is chosen before the order `m`. The constant depends only on `m`, `C₀`, `C_sc` and the given
`C_j` with `1 ≤ j < m`. -/
theorem temporal_inverse {C₀ Cs : ℝ} (h₀ : 1 ≤ C₀) (hs : 1 ≤ Cs) : ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧
    ∀ {m : ℕ}, 1 ≤ m → ∀ Cj : ℕ → ℝ, (∀ i, 1 ≤ i → i < m → 1 ≤ Cj i) → ∃ c : ℝ, 1 ≤ c ∧
      ∀ {Λ : SpatialConstants} (D : TemporalModel.{u₁,u₂,u₃,u₄} Λ m), Λ.zero = C₀ →
        Λ.scalar = Cs → (∀ i, 1 ≤ i → i < m → Λ.step i = Cj i) → D.η ≤ η₀ →
          D.h.sizeV₀ D.K m + D.h.sizeV D.K (temporalVector D.C) m ≤
            ENNReal.ofReal (c * D.η) * (D.h.sizeN D.K D.B m + D.h.sizeD D.K D.η m) := by
  obtain ⟨η₀,hη,hη',c₁,hc₁,h₁⟩ := temporal_first.{u₁,u₂,u₃,u₄} h₀ hs
  refine ⟨η₀,hη,hη',fun {m} hm Cj hj => ?_⟩
  let Λ₁ : SpatialConstants :=
    ⟨C₀,C₀,Cs,fun i => max 1 (Cj i),h₀,h₀,hs,fun _ => le_max_left _ _⟩
  have hv : ∃ c : ℝ, 1 ≤ c ∧ ∀ D : TemporalModel.{u₁,u₂,u₃,u₄} Λ₁ m, D.η ≤ η₀ →
      D.h.sizeV D.K (temporalVector D.C) m ≤
        ENNReal.ofReal (c * D.η) * D.h.sizeQ D.K D.B D.η m m := by
    rcases hm.eq_or_lt with rfl | hm
    · exact ⟨c₁,hc₁,fun D => h₁ D rfl rfl⟩
    · obtain ⟨c,hc,h⟩ := temporal_upgrade.{u₁,u₂,u₃,u₄} Λ₁ hm
      exact ⟨c,hc,fun D _ => h D⟩
  obtain ⟨c,hc,hv⟩ := hv
  obtain ⟨c',hc',hr⟩ := (TemporalInverse.rates_time.{u₁,u₂,u₃,u₄} (Λ := Λ₁) hm).bound
  refine ⟨c' * (1 + c) + c,by nlinarith,fun {Λ} D hz hs' hi hD => ?_⟩
  have F : TemporalDatum D.h D.K D.chart D.B Λ₁ m D.η :=
    D.temporal.congr hz.symm rfl hs'.symm fun i hi₁ hi₂ =>
      (max_eq_right (hj i hi₁ hi₂)).trans (hi i hi₁ hi₂).symm
  let D' : TemporalModel.{u₁,u₂,u₃,u₄} Λ₁ m :=
    ⟨⟨D.C,D.h,D.K,D.chart,D.B,D.η,F.toSpatialDatum⟩,F⟩
  have hη₀ : 0 ≤ D.η := D.datum.positive.le
  have hc₀ : 0 ≤ c * D.η := mul_nonneg (zero_le_one.trans hc) hη₀
  rw [← D.h.sizeQ_top (η := D.η)]
  have h₂ : D.h.sizeV D.K (temporalVector D.C) m ≤
      ENNReal.ofReal (c * D.η) * D.h.sizeQ D.K D.B D.η m m := hv D' hD
  have h₃ : D.h.sizeV₀ D.K m ≤ ENNReal.ofReal c' * (ENNReal.ofReal D.η *
      D.h.sizeQ D.K D.B D.η m m + D.h.sizeV D.K (temporalVector D.C) m) := hr D'
  refine (add_le_add (h₃.trans (mul_le_mul_right (add_le_add_right h₂ _) _)) h₂).trans_eq ?_
  rw [show (c' * (1 + c) + c) * D.η = c' * (D.η + c * D.η) + c * D.η by ring,
    ENNReal.ofReal_add (mul_nonneg (zero_le_one.trans hc') (add_nonneg hη₀ hc₀)) hc₀,
    ENNReal.ofReal_mul (zero_le_one.trans hc'),ENNReal.ofReal_add hη₀ hc₀,add_mul,mul_assoc,add_mul]

end Curvature.Recovery
