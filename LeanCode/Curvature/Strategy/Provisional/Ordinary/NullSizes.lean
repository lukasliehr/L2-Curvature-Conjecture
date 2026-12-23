import Curvature.Bel.Null.Expand
import Curvature.DivCurl.Components.Norm
import Curvature.Optical.FixedFace.CurvatureSize

/-!
# The null components in terms of the contracted curvature

For `st:fd152-2:flux`. Let `Q = R(·,·,·,L)` with `L = T + V`. In a Lorentz frame with first
vectors `T` and `V` the five components `(α,β,ρ,ς,β̲)` are contractions of `Q` with vectors of
length `√2`. By the Cauchy–Schwarz inequality their sizes are at most `√2,1,√2/2,√2/2,1` times the
length of `Q`. The length of `Q` is the same in all Lorentz frames with the same time vector.
-/

open Module
noncomputable section

namespace Curvature.Strategy.Provisional

open Bel (IsWeyl value firstPair)
open Bel.Null (Index axis outgoing incoming squareSq vectorSq)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_sq)
open Optical.GoodRows (sizes sigma_screen)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {b c : Basis Slot ℝ V}

/-- The length of the array `R(·,·,·,v)` in a frame. -/
def slotLength (b : Basis Slot ℝ V) (F : Tensor V 0 4) (v : V) : ℝ :=
  arrayNorm fun a : Slot × Slot × Slot => value F (b a.1) (b a.2.1) (b a.2.2) v

theorem slotLength_nonneg (b : Basis Slot ℝ V) (F : Tensor V 0 4) (v : V) :
    0 ≤ slotLength b F v := arrayNorm_nonneg _

theorem slotLength_sq (b : Basis Slot ℝ V) (F : Tensor V 0 4) (v : V) :
    slotLength b F v ^ 2 = ∑ x, ∑ y, ∑ z, value F (b x) (b y) (b z) v ^ 2 := by
  rw [slotLength,arrayNorm_sq,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => Fintype.sum_prod_type _

section Frames

variable {g : LinearMap.BilinForm ℝ V} (hb : Observer.LorentzFrame g b 0)
    (hc : Observer.LorentzFrame g c 0) (h₀ : b 0 = c 0)
include hb hc h₀

omit [FiniteDimensional ℝ V] in
private theorem linear_sq (f : V →ₗ[ℝ] ℝ) : ∑ i, f (b i) ^ 2 = ∑ i, f (c i) ^ 2 := by
  have hc' := hc.ortho
  rw [← h₀] at hc'
  have h := Current.sum_diagonal hb.ortho hc' ((LinearMap.mul ℝ ℝ).compl₁₂ f f)
  simpa only [LinearMap.compl₁₂_apply,LinearMap.mul_apply',← sq] using h

/-- The length of `R(·,·,·,v)` does not depend on the frame with the given time vector. -/
theorem slotLength_congr {L : V ≃ₗ[ℝ] Dual ℝ V} {F : Tensor V 0 4} (h : IsWeyl L F) (v : V) :
    slotLength b F v = slotLength c F v := by
  have hl := linear_sq hb hc h₀
  have h₃ (x y : V) : ∑ z, value F x y (b z) v ^ 2 = ∑ z, value F x y (c z) v ^ 2 := by
    have e (z : V) : value F x y z v = (firstPair F x y).flip v z := h.exchange x y z v
    simp only [e]
    exact hl _
  have h₂ (x z : V) : ∑ y, value F x (b y) z v ^ 2 = ∑ y, value F x (c y) z v ^ 2 :=
    hl (firstPair F z v x)
  have h₁ (y z : V) : ∑ x, value F (b x) y z v ^ 2 = ∑ x, value F (c x) y z v ^ 2 :=
    hl ((firstPair F z v).flip y)
  refine (pow_left_inj₀ (slotLength_nonneg b F v) (slotLength_nonneg c F v) two_ne_zero).mp ?_
  rw [slotLength_sq,slotLength_sq]
  calc ∑ x, ∑ y, ∑ z, value F (b x) (b y) (b z) v ^ 2
      = ∑ x, ∑ y, ∑ z, value F (b x) (b y) (c z) v ^ 2 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => h₃ _ _
    _ = ∑ x, ∑ z, ∑ y, value F (b x) (b y) (c z) v ^ 2 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ z, ∑ y, value F (b x) (c y) (c z) v ^ 2 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => h₂ _ _
    _ = ∑ z, ∑ x, ∑ y, value F (b x) (c y) (c z) v ^ 2 := Finset.sum_comm
    _ = ∑ z, ∑ y, ∑ x, value F (b x) (c y) (c z) v ^ 2 :=
        Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = ∑ z, ∑ y, ∑ x, value F (c x) (c y) (c z) v ^ 2 :=
        Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => h₁ _ _
    _ = ∑ z, ∑ x, ∑ y, value F (c x) (c y) (c z) v ^ 2 :=
        Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = ∑ x, ∑ z, ∑ y, value F (c x) (c y) (c z) v ^ 2 := Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ z, value F (c x) (c y) (c z) v ^ 2 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm

end Frames

/-! ### Contractions with vectors of length `√2` -/

private theorem pair_add (f : Slot → ℝ) : (f 0 + f 3) ^ 2 ≤ 2 * ∑ i, f i ^ 2 := by
  rw [Fin.sum_univ_four]
  linarith only [sq_nonneg (f 0 - f 3),sq_nonneg (f 1),sq_nonneg (f 2),
    show (f 0 + f 3) ^ 2 + (f 0 - f 3) ^ 2 = 2 * f 0 ^ 2 + 2 * f 3 ^ 2 by ring]

private theorem pair_sub (f : Slot → ℝ) : (f 0 - f 3) ^ 2 ≤ 2 * ∑ i, f i ^ 2 := by
  rw [Fin.sum_univ_four]
  linarith only [sq_nonneg (f 0 + f 3),sq_nonneg (f 1),sq_nonneg (f 2),
    show (f 0 + f 3) ^ 2 + (f 0 - f 3) ^ 2 = 2 * f 0 ^ 2 + 2 * f 3 ^ 2 by ring]

private theorem screen_le {f : Slot → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ i : Index, f i.castSucc.succ ≤ ∑ i, f i := by
  rw [Fin.sum_univ_four,Fin.sum_univ_two]
  change f 1 + f 2 ≤ _
  linarith only [hf 0,hf 3]

private theorem one_le {f : Slot → ℝ} (hf : ∀ i, 0 ≤ f i) (i : Slot) : f i ≤ ∑ i, f i :=
  Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ i)

private theorem double_sub (f : Slot → Slot → ℝ) :
    ((f 0 0 + f 3 0) - (f 0 3 + f 3 3)) ^ 2 ≤ 4 * ∑ y, ∑ z, f y z ^ 2 := by
  have h := pair_sub fun z => f 0 z + f 3 z
  have h' := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => pair_add fun y => f y z
  rw [← Finset.mul_sum,Finset.sum_comm] at h'
  linarith only [h,h']

private theorem double_neg (f : Slot → Slot → ℝ) :
    ((f 0 0 - f 3 0) - (f 0 3 - f 3 3)) ^ 2 ≤ 4 * ∑ y, ∑ z, f y z ^ 2 := by
  have h := pair_sub fun z => f 0 z - f 3 z
  have h' := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => pair_sub fun y => f y z
  rw [← Finset.mul_sum,Finset.sum_comm] at h'
  linarith only [h,h']

variable {F : Tensor V 0 4} {L : V ≃ₗ[ℝ] Dual ℝ V}

/-- The constants of the five components. -/
def nullFactor : Fin 5 → ℝ := ![√2,1,√2/2,√2/2,1]

theorem nullFactor_nonneg (i : Fin 5) : 0 ≤ nullFactor i := by
  fin_cases i
  · exact Real.sqrt_nonneg 2
  · exact zero_le_one
  · exact div_nonneg (Real.sqrt_nonneg 2) zero_le_two
  · exact div_nonneg (Real.sqrt_nonneg 2) zero_le_two
  · exact zero_le_one

theorem nullFactor_sum : ∑ i, nullFactor i = 2 + 2 * √2 := by
  rw [Fin.sum_univ_five]
  change √2 + 1 + √2/2 + √2/2 + 1 = _
  ring

private theorem root_bound {a c w : ℝ} (hw : 0 ≤ w) (hc : 0 ≤ c) (h : a ≤ c ^ 2 * w ^ 2) :
    √a ≤ c * w := by
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [← mul_pow,Real.sqrt_sq (mul_nonneg hc hw)]

private theorem abs_bound {a c w : ℝ} (hw : 0 ≤ w) (hc : 0 ≤ c) (h : a ^ 2 ≤ c ^ 2 * w ^ 2) :
    |a| ≤ c * w := by
  rw [← Real.sqrt_sq_eq_abs]
  exact root_bound hw hc h

/-- Every component is bounded by the length of `R(·,·,·,L)`, with the constants
`√2,1,√2/2,√2/2,1`. -/
theorem sizes_le (h : IsWeyl L F)
    (hb : Observer.LorentzFrame L.toLinearMap b 0) (i : Fin 5) :
    sizes b L F i ≤ nullFactor i * slotLength b F (outgoing b) := by
  let q (x y z : Slot) : ℝ := value F (b x) (b y) (b z) (outgoing b)
  have hW : slotLength b F (outgoing b) ^ 2 = ∑ x, ∑ y, ∑ z, q x y z ^ 2 := slotLength_sq _ _ _
  have hw := slotLength_nonneg b F (outgoing b)
  have hs : (√2:ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hq₁ (x y : Slot) : 0 ≤ ∑ z, q x y z ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq₂ (x : Slot) : 0 ≤ ∑ y, ∑ z, q x y z ^ 2 := Finset.sum_nonneg fun _ _ => hq₁ _ _
  fin_cases i
  · change √(squareSq (Bel.Null.alpha b F)) ≤ √2 * slotLength b F (outgoing b)
    refine root_bound hw (Real.sqrt_nonneg 2) ?_
    rw [hs,hW]
    have ha (i j : Index) : Bel.Null.alpha b F i j =
        -(q 0 i.castSucc.succ j.castSucc.succ + q 3 i.castSucc.succ j.castSucc.succ) := by
      change value F (outgoing b) (axis b i) (outgoing b) (axis b j) = _
      rw [h.second,neg_inj]
      conv_lhs => rw [outgoing,Bel.Null.value_add0]
      rfl
    calc squareSq (Bel.Null.alpha b F)
        ≤ ∑ i : Index, ∑ j : Index, 2 * ∑ x, q x i.castSucc.succ j.castSucc.succ ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [ha,neg_sq]
            exact pair_add fun x => q x i.castSucc.succ j.castSucc.succ
      _ = 2 * ∑ x, ∑ i : Index, ∑ j : Index, q x i.castSucc.succ j.castSucc.succ ^ 2 := by
          simp only [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ ≤ 2 * ∑ x, ∑ y, ∑ z, q x y z ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) zero_le_two
          refine (Finset.sum_le_sum fun i _ => screen_le (f := fun z => q x i.castSucc.succ z ^ 2)
            fun _ => sq_nonneg _).trans ?_
          exact screen_le (f := fun y => ∑ z, q x y z ^ 2) fun y => hq₁ x y
  · change √(vectorSq (Bel.Null.beta b F)) ≤ 1 * slotLength b F (outgoing b)
    refine root_bound hw zero_le_one ?_
    rw [one_pow,one_mul,hW]
    have ha (i : Index) : Bel.Null.beta b F i = (1/2) * ((q i.castSucc.succ 0 0 +
        q i.castSucc.succ 3 0) - (q i.castSucc.succ 0 3 + q i.castSucc.succ 3 3)) := by
      change (1/2) * value F (axis b i) (outgoing b) (incoming b) (outgoing b) = _
      congr 1
      conv_lhs => rw [incoming,Bel.Null.value_sub2]
      have e (w : V) : value F (axis b i) (outgoing b) w (outgoing b) =
          value F (axis b i) (b 0) w (outgoing b) + value F (axis b i) (b 3) w (outgoing b) := by
        conv_lhs => rw [show value F (axis b i) (outgoing b) w (outgoing b) =
          value F (axis b i) (b 0 + b 3) w (outgoing b) from rfl,Bel.Null.value_add1]
      rw [e,e]
      rfl
    calc vectorSq (Bel.Null.beta b F)
        ≤ ∑ i : Index, ∑ y, ∑ z, q i.castSucc.succ y z ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            rw [ha,mul_pow]
            have := double_sub fun y z => q i.castSucc.succ y z
            linarith only [this]
      _ ≤ ∑ x, ∑ y, ∑ z, q x y z ^ 2 := screen_le hq₂
  · change |Bel.Null.rho b F| ≤ √2/2 * slotLength b F (outgoing b)
    refine abs_bound hw (div_nonneg (Real.sqrt_nonneg 2) zero_le_two) ?_
    rw [div_pow,hs,hW]
    have ha : Bel.Null.rho b F = (1/2) * (q 0 3 0 - q 0 3 3) := by
      change (1/4) * value F (incoming b) (outgoing b) (incoming b) (outgoing b) = _
      have e (w : V) : value F (incoming b) (outgoing b) w (outgoing b) =
          2 * value F (b 0) (b 3) w (outgoing b) := by
        have e₀ (y : V) : value F (incoming b) y w (outgoing b) =
            value F (b 0) y w (outgoing b) - value F (b 3) y w (outgoing b) :=
          Bel.Null.value_sub0 F (b 0) y w (outgoing b) (b 3)
        have e₁ (x : V) : value F x (outgoing b) w (outgoing b) =
            value F x (b 0) w (outgoing b) + value F x (b 3) w (outgoing b) :=
          Bel.Null.value_add1 F x (b 0) w (outgoing b) (b 3)
        have z (x : V) : value F x x w (outgoing b) = 0 := by
          linarith only [h.first x x w (outgoing b)]
        rw [e₀,e₁,e₁,z,z,h.first (b 3) (b 0)]
        ring
      have e₂ : value F (b 0) (b 3) (incoming b) (outgoing b) = q 0 3 0 - q 0 3 3 :=
        Bel.Null.value_sub2 F (b 0) (b 3) (b 0) (outgoing b) (b 3)
      rw [e,e₂]
      ring
    rw [ha,mul_pow]
    have h₁ := pair_sub fun z => q 0 3 z
    have h₂ := one_le (hq₁ 0) 3
    have h₃ := one_le hq₂ 0
    linarith only [h₁,h₂,h₃]
  · change |Bel.Null.sigma b F L b.orientation| ≤ √2/2 * slotLength b F (outgoing b)
    refine abs_bound hw (div_nonneg (Real.sqrt_nonneg 2) zero_le_two) ?_
    rw [div_pow,hs,hW]
    have ha : Bel.Null.sigma b F L b.orientation = (1/2) * (q 1 2 0 - q 1 2 3) := by
      rw [sigma_screen h hb]
      congr 1
      exact Bel.Null.value_sub2 F (b 1) (b 2) (b 0) (outgoing b) (b 3)
    rw [ha,mul_pow]
    have h₁ := pair_sub fun z => q 1 2 z
    have h₂ := one_le (hq₁ 1) 2
    have h₃ := one_le hq₂ 1
    linarith only [h₁,h₂,h₃]
  · change √(vectorSq (Bel.Null.betaBar b F)) ≤ 1 * slotLength b F (outgoing b)
    refine root_bound hw zero_le_one ?_
    rw [one_pow,one_mul,hW]
    have ha (i : Index) : Bel.Null.betaBar b F i = (1/2) * ((q i.castSucc.succ 0 0 -
        q i.castSucc.succ 3 0) - (q i.castSucc.succ 0 3 - q i.castSucc.succ 3 3)) := by
      change (1/2) * value F (axis b i) (incoming b) (incoming b) (outgoing b) = _
      have e₂ (y : V) : value F (axis b i) y (incoming b) (outgoing b) =
          value F (axis b i) y (b 0) (outgoing b) - value F (axis b i) y (b 3) (outgoing b) :=
        Bel.Null.value_sub2 F (axis b i) y (b 0) (outgoing b) (b 3)
      have e₁ (w : V) : value F (axis b i) (incoming b) w (outgoing b) =
          value F (axis b i) (b 0) w (outgoing b) - value F (axis b i) (b 3) w (outgoing b) :=
        Bel.Null.value_sub1 F (axis b i) (b 0) w (outgoing b) (b 3)
      rw [e₂,e₁,e₁]
      rfl
    calc vectorSq (Bel.Null.betaBar b F)
        ≤ ∑ i : Index, ∑ y, ∑ z, q i.castSucc.succ y z ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            rw [ha,mul_pow]
            have := double_neg fun y z => q i.castSucc.succ y z
            linarith only [this]
      _ ≤ ∑ x, ∑ y, ∑ z, q x y z ^ 2 := screen_le hq₂

end Curvature.Strategy.Provisional
