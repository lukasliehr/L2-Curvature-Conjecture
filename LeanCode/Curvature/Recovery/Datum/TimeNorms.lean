import Curvature.Connection.Equations.First
import Curvature.Recovery.Datum.CapProduct
import Curvature.Recovery.Datum.TimeRows
import Curvature.Recovery.MixedProduct
import Curvature.Recovery.Order.Scalar
import Curvature.Recovery.Order.SpatialColumns

/-!
# The factors that are integrated in time

Lemma `st:fd178-1:time-norms`. On the maximal slab the scalar splitting of the wave operator and
`-ΔB = curl A` give `T²B = -curl A + a·dB - G` at every point, so that the derivatives of `T²B` are
bounded by those of `dA`, of the product `a ⊗ dB` and of `G`. The product is estimated on the leaves
with the exponents `(∞,2)` or `(3,6)`, and `d^h G` by the budgets of the order `h-1`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery

open Connection (Setting)
open DivCurl (arrayNorm)
open Optical.FixedFace (Dominated)

/-! ### The splitting -/

section Splitting

/-- The indices of the entries of `(dA, a ⊗ dB, G)`. -/
abbrev SplittingIndex : Type := (Fin 3 × Fin 3 × Fin 4 × Fin 4) ⊕
  (Fin 3 × Fin 3 × Fin 3 × Fin 4 × Fin 4) ⊕ (Fin 3 × Fin 4 × Fin 4)

/-- `∑ᵢ v(i,i)` -/
def contractionMap {κ : Type*} : (Fin 3 × Fin 3 × κ → ℝ) →ₗ[ℝ] κ → ℝ where
  toFun v b := ∑ i, v (i,i,b)
  map_add' v w := funext fun b => by simp only [Pi.add_apply,Finset.sum_add_distrib]
  map_smul' c v := funext fun b => by
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]

/-- `(u,v,w) ↦ -curl u + ∑ᵢ v(i,i) - w` -/
def splittingMap : (SplittingIndex → ℝ) →ₗ[ℝ] Fin 3 × Fin 4 × Fin 4 → ℝ :=
  -(curlMap ∘ₗ LinearMap.funLeft ℝ ℝ Sum.inl) +
    contractionMap ∘ₗ LinearMap.funLeft ℝ ℝ (Sum.inr ∘ Sum.inl) -
    LinearMap.funLeft ℝ ℝ (Sum.inr ∘ Sum.inr)

end Splitting

namespace ForcingModel

variable {κ : ForcingConstants} {m : ℕ}

section Single

variable (x : ForcingModel.{u₁,u₂,u₃} κ m)

/-- `T A₀` -/
abbrev TA₀ : x.M → Unit × Fin 4 × Fin 4 → ℝ := time x.C x.A₀

/-- `T² B` -/
abbrev TTB : x.M → Fin 3 × Fin 4 × Fin 4 → ℝ := time x.C x.TB

/-- `(dA, a ⊗ dB, G)` -/
abbrev summands : x.M → SplittingIndex → ℝ :=
  joined (grad x.C x.A) (joined (tensorField x.a (grad x.C x.B')) x.G)

/-- Every point of the slab lies on a leaf. -/
theorem exists_leaf (q : x.M) : ∃ (s : x.P.J) (y : Harmonic.X), x.P.leaf s y = q := by
  have h : q ∈ range (x.P.leaf ⟨x.t q,x.P.slab.values x.P.long q⟩) :=
    (x.P.slab.level ⟨x.t q,x.P.slab.values x.P.long q⟩).full.ge rfl
  exact ⟨_,h⟩

/-- `T²B = -curl A + a·dB - G` at every point of the slab. -/
theorem second_time : x.TTB = fun q => splittingMap (x.summands q) := by
  funext q b
  obtain ⟨l,α,β⟩ := b
  have h₁ := x.C.wave_splitting (x.B.smooth l α β) q
  have h₂ : -x.C.lap (fun p => x.B.B l p α β) q = curlA x.C l q α β := by
    obtain ⟨s,y,rfl⟩ := x.exists_leaf q
    exact (FramedSlab.normalized_iff.mp x.datum.potential l α β s).2.2 y
  have h₃ : splittingMap (x.summands q) (l,α,β) = -curlA x.C l q α β +
      x.C.dotA (fun p => x.B.B l p α β) q - x.C.box (fun p => x.B.B l p α β) q := by
    have h : curlMap (grad x.C x.A q) (l,α,β) = curlA x.C l q α β :=
      (congrFun (congrFun (matrices_curlA x.C) q) (l,α,β)).symm
    rw [← h]
    rfl
  rw [h₃,← h₂,h₁]
  change x.C.T (x.C.T fun p => x.B.B l p α β) q = _
  ring

theorem mixed_zero {ι : Type*} [Fintype ι] (q p : ℝ≥0∞) (U : x.M → ι → ℝ) :
    x.leaves.mixed q p (jet x.C 0 U) = x.leaves.mixed q p U :=
  congrArg (eLpNorm · q _) (funext (x.jets_zero p U))

theorem smooth_TA₀ : SmoothArray x.I x.TA₀ := x.smooth_A₀.time

theorem smooth_TTB : SmoothArray x.I x.TTB := x.smooth_TB.time

theorem smooth_tensor : SmoothArray x.I (tensorField x.a (grad x.C x.B')) :=
  x.smooth_a.tensor x.smooth_B'.grad

/-- The lapse is at least `1/2`, so that `‖V‖_{L²_t L²} ≤ √2 ‖V‖_{L²(dV)}`. -/
theorem mixed_le_bulk {ι : Type*} [Fintype ι] (V : x.M → ι → ℝ) :
    x.leaves.mixed 2 2 V ≤ ENNReal.ofReal √2 * x.leaves.bulk V := by
  have h := (x.leaves.bulk_bounds (fun s y => x.P.lapse_range _) V).1
  have h₂ : ENNReal.ofReal √2 * ENNReal.ofReal √(1/2) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← Real.sqrt_mul zero_le_two]
    norm_num
  calc x.leaves.mixed 2 2 V = ENNReal.ofReal √2 * (ENNReal.ofReal √(1/2) * x.leaves.mixed 2 2 V) :=
        by rw [← mul_assoc,h₂,one_mul]
    _ ≤ _ := mul_le_mul_right h _

end Single

/-! ### The summands of `T²B` -/

section Rows

variable {h r : ℕ}

local notation "𝓜" => ForcingModel κ m

/-- The four terms of the third line of (ii) that enter here. -/
theorem acceleration_terms (x : 𝓜) :
    x.leaves.total x.a ≤ ENNReal.ofReal κ.low * x.eta ∧
    x.leaves.mixed ⊤ 3 (time x.C x.a) ≤ ENNReal.ofReal κ.low * x.eta ∧
    x.leaves.mixed 2 ⊤ x.A₀ ≤ ENNReal.ofReal κ.low * x.eta ∧
    x.leaves.mixed 2 (42/13) x.TA₀ ≤ ENNReal.ofReal κ.low * x.eta := by
  have h := x.datum.acceleration
  rw [x.P.slab.essTotal_eq x.K x.P.long x.P.chart x.datum.long x.smooth_a.continuous,
    x.eta_scale _ low_nonneg] at h
  exact ⟨(le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans h,
    (le_add_self.trans (le_self_add.trans le_self_add)).trans h,
    (le_add_self.trans le_self_add).trans h,le_add_self.trans h⟩

theorem a_top : LeafBound ⊤ 0 (fun x : 𝓜 => x.a) fun x => x.eta := by
  refine .of_real κ.low fun x s => ?_
  rw [jets_zero]
  haveI (s : x.K.interval) : (x.leaves.measure s).IsOpenPosMeasure :=
    inferInstanceAs (x.P.slab.leaves.measure (x.K.interval.inclusion x.K.subset s)).IsOpenPosMeasure
  refine (x.leaves.slice_le_sup ⊤ x.a s).trans ((le_of_eq ?_).trans x.acceleration_terms.1)
  exact x.leaves.sup_top fun s => x.smooth_a.continuous.comp (x.P.slab.level _).smooth.continuous

theorem a_three (hr : r ≤ m) : LeafBound 3 (r + 1) (fun x : 𝓜 => x.a) fun x => x.H' r := by
  have e : (fun x : 𝓜 => x.a) = fun x q => accelerationMap (x.A₀ q) :=
    funext fun x => acceleration_projection x.C
  rw [e]
  exact (A₀_two (by simp) hr).linear (fun x => x.smooth_A₀) accelerationMap

/-- `a ⊗ dB` in `L²`, with the exponents `(∞,2)` at the order `(0,h)` and `(3,6)` otherwise. -/
theorem product_two_row (hm : h ≤ m) :
    LeafBound 2 h (fun x : 𝓜 => tensorField x.a (grad x.C x.B')) fun x => x.eta * x.H' h := by
  refine .tensor one_le_two (fun x => x.smooth_a) (fun x => x.smooth_B'.grad) fun a b hab => ?_
  cases a with
  | zero =>
    obtain rfl : b = h := by omega
    exact ⟨⊤,2,by simp,_,_,a_top,(B_two_H b).grad,.of_le fun x => le_rfl⟩
  | succ k =>
    refine ⟨3,6,Leafwise.exponent_two (by simp) (by simp) (by simp) (by norm_num),_,_,
      a_three (by omega),(B_six (by omega)).grad,?_⟩
    have h := H_product (κ := κ) (m := m) (π := fun x : 𝓜 => x) (j := h) (b := 2) (i := ![k,b]) hm
      one_le_two (by simp; omega) (a := ![fun x => x.H' k,fun x => x.H' b])
      (fun i => by fin_cases i <;> exact .of_le fun x => le_rfl)
    simpa [Fin.prod_univ_two] using h

theorem product_six_row :
    LeafBound 6 0 (fun x : 𝓜 => tensorField x.a (grad x.C x.B')) fun x => x.eta * x.eta := by
  refine .tensor (by norm_num) (fun x => x.smooth_a) (fun x => x.smooth_B'.grad) fun a b hab => ?_
  obtain ⟨rfl,rfl⟩ : a = 0 ∧ b = 0 := by omega
  exact ⟨⊤,6,by simp,_,_,a_top,(B_low (by simp)).grad,.of_le fun x => le_rfl⟩

/-- The derivatives of the forcing, from the bound (iii) of the order `h-1`. -/
theorem G_row (h₁ : 1 ≤ h) (hm : h ≤ m) :
    TimeBound 2 2 h (fun x : 𝓜 => x.G) fun x => x.eta * x.D (h - 1) := by
  obtain ⟨j,rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1,by omega⟩
  have key : ∃ c : ℝ, 0 ≤ c ∧ ∀ x : 𝓜, x.P.slab.sizeG x.K x.B j ≤
      ENNReal.ofReal c * (x.eta * x.D j) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine ⟨κ.low,low_nonneg,fun x => ?_⟩
      refine ((le_add_self.trans le_self_add).trans x.datum.remainder).trans ?_
      rw [ENNReal.ofReal_mul low_nonneg,pow_two,ENNReal.ofReal_mul x.datum.positive.le]
      exact mul_le_mul_right (mul_le_mul_right (x.eta_le_D 0) _) _
    · refine ⟨κ.step j,zero_le_one.trans (κ.one_le_step j),fun x => ?_⟩
      refine (le_add_self.trans (x.datum.lower_forcing j hj (by omega))).trans_eq ?_
      rw [x.eta_scale _ (zero_le_one.trans (κ.one_le_step j)),mul_assoc]
      rfl
  obtain ⟨c,hc,hG⟩ := key
  refine .of_real (√2 * c) fun x => (x.mixed_le_bulk _).trans ?_
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),mul_assoc]
  exact mul_le_mul_right (hG x) _

theorem G_six : TimeBound 2 6 0 (fun x : 𝓜 => x.G) fun x => x.eta * x.eta := by
  refine .of_real κ.low fun x => ?_
  rw [mixed_zero]
  refine (le_add_self.trans x.datum.remainder).trans_eq ?_
  rw [ENNReal.ofReal_mul low_nonneg,pow_two,ENNReal.ofReal_mul x.datum.positive.le]

/-! ### The second time derivative -/

/-- A bound of the three summands is a bound of `T²B`. -/
theorem second_time_row {p : ℝ≥0∞} (hp : 1 ≤ p) {f : 𝓜 → ℝ≥0∞}
    (h₁ : TimeBound 2 p h (fun x : 𝓜 => grad x.C x.A) f)
    (h₂ : TimeBound 2 p h (fun x : 𝓜 => tensorField x.a (grad x.C x.B')) f)
    (h₃ : TimeBound 2 p h (fun x : 𝓜 => x.G) f) : TimeBound 2 p h (fun x : 𝓜 => x.TTB) f := by
  have e : (fun x : 𝓜 => x.TTB) = fun x q => splittingMap (x.summands q) :=
    funext fun x => x.second_time
  rw [e]
  have h₄ := h₂.join one_le_two hp (fun x => x.smooth_tensor) (fun x => x.smooth_G) h₃
  exact (h₁.join one_le_two hp (fun x => x.smooth_A.grad)
    (fun x => x.smooth_tensor.joined x.smooth_G) h₄).linear
      (fun x => x.smooth_A.grad.joined (x.smooth_tensor.joined x.smooth_G)) splittingMap

theorem TTB_two (h₁ : 1 ≤ h) (hm : h ≤ m) :
    TimeBound 2 2 h (fun x : 𝓜 => x.TTB) fun x => x.H' h :=
  second_time_row one_le_two (((A_two h).grad.weaken fun x => x.N_le_H h).time 2)
    (((product_two_row hm).weaken fun x => mul_le_of_le_one_left' x.eta_le_one).time 2)
    ((G_row h₁ hm).weaken fun x => (mul_le_of_le_one_left' x.eta_le_one).trans
      ((x.D_mono (Nat.sub_le h 1)).trans (x.D_le_H h)))

theorem TTB_six (hm : h + 1 ≤ m) :
    TimeBound 2 6 h (fun x : 𝓜 => x.TTB) fun x => x.H' (h + 1) := by
  rcases Nat.eq_zero_or_pos h with rfl | h₁
  · have he (x : 𝓜) : x.eta * x.eta ≤ x.H' (0 + 1) :=
      (mul_le_of_le_one_left' x.eta_le_one).trans (x.eta_le_H 1)
    exact second_time_row (by norm_num) ((A_six hm).grad.time 2)
      ((product_six_row.weaken he).time 2) (G_six.weaken he)
  · exact .six (fun x => x.smooth_TTB) (TTB_two h₁ (by omega))
      (fun x => (x.budgets_lt_top (by omega)).1) (TTB_two (by omega) hm)

/-! ### The table -/

/-- The table of `st:fd178-1:time-norms` with the bounds of `d^h G`. Every row has one constant for
all data and holds for all the entries at the same time. -/
structure TimeTable (κ : ForcingConstants) (m : ℕ) : Prop where
  TA₀_six : ∀ h, h + 1 ≤ m →
    TimeBound 2 6 h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.TA₀) fun x => x.X' (h + 1)
  TA₀_two : ∀ h, 1 ≤ h → h ≤ m →
    TimeBound 2 2 h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.TA₀) fun x => x.X' h
  TA₀_three : ∀ h, 1 ≤ h → h ≤ m →
    TimeBound 2 3 h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.TA₀) fun x => x.X' h
  TTB_six : ∀ h, h + 1 ≤ m →
    TimeBound 2 6 h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.TTB) fun x => x.X' (h + 1)
  TTB_two : ∀ h, 1 ≤ h → h ≤ m →
    TimeBound 2 2 h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.TTB) fun x => x.X' h
  A₀_top : (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.leaves.mixed 2 ⊤ x.A₀) ≲ fun x => x.X' 0
  q_top : (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.leaves.mixed 2 ⊤ (rotationField x.C)) ≲
    fun x => x.X' 0
  TA₀_low : (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.leaves.mixed 2 (42/13) x.TA₀) ≲
    fun x => x.X' 0
  a_top : (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.leaves.mixed ⊤ ⊤ x.a) ≲ fun x => x.X' 0
  Ta_three : (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.leaves.mixed ⊤ 3 (time x.C x.a)) ≲
    fun x => x.X' 0
  G_two : ∀ h, 1 ≤ h → h ≤ m →
    TimeBound 2 2 h (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.G) fun x => x.eta * x.D (h - 1)

theorem V_meet (h₁ : 1 ≤ h) {p : ℝ≥0∞} (hp : p ∈ [(2:ℝ≥0∞),3]) :
    TimeBound 2 p h (fun x : 𝓜 => x.TA₀) fun x => x.X' h :=
  .of_le fun x => ((x.leaves.mixed_le_meet 2 hp).trans le_add_self).trans (x.V_le_X h₁)

theorem low_row {F : 𝓜 → ℝ≥0∞} (h : ∀ x, F x ≤ ENNReal.ofReal κ.low * x.eta) :
    F ≲ fun x => x.X' 0 :=
  (Dominated.of_real κ.low h).le_right fun x => (x.eta_le_H 0).trans (x.H_le_X 0)

theorem TA₀_row (h : ℕ) :
    TimeBound 2 6 h (fun x : 𝓜 => x.TA₀) fun x => x.X' (h + 1) := by
  refine .of_le fun x => le_trans ?_ (x.V_le_X (Nat.succ_pos h))
  rw [V,FramedSlab.sizeV₀,FramedSlab.sizeV,Nat.add_sub_cancel]
  exact le_self_add

theorem A₀_time : TimeBound 2 ⊤ 0 (fun x : 𝓜 => x.A₀) fun x => x.X' 0 :=
  low_row fun x => (x.mixed_zero 2 ⊤ x.A₀).trans_le x.acceleration_terms.2.2.1

theorem q_time : TimeBound 2 ⊤ 0 (fun x : 𝓜 => rotationField x.C) fun x => x.X' 0 :=
  A₀_time.linear (fun x => x.smooth_A₀) rotationMap

theorem a_time : TimeBound ⊤ ⊤ 0 (fun x : 𝓜 => x.a) fun x => x.X' 0 :=
  (a_top.weaken fun x => (x.eta_le_H 0).trans (x.H_le_X 0)).time ⊤

/-- **Lemma** `st:fd178-1:time-norms`. -/
theorem time_norms (κ : ForcingConstants) (m : ℕ) : TimeTable.{u₁,u₂,u₃} κ m where
  TA₀_six h _ := TA₀_row h
  TA₀_two _ h₁ _ := V_meet h₁ (by simp)
  TA₀_three _ h₁ _ := V_meet h₁ (by simp)
  TTB_six _ hm := (TTB_six hm).weaken fun x => x.H_le_X _
  TTB_two _ h₁ hm := (TTB_two h₁ hm).weaken fun x => x.H_le_X _
  A₀_top := low_row fun x => x.acceleration_terms.2.2.1
  q_top := q_time.le_of fun x => (x.mixed_zero 2 ⊤ (rotationField x.C)).ge
  TA₀_low := low_row fun x => x.acceleration_terms.2.2.2
  a_top := a_time.le_of fun x => (x.mixed_zero ⊤ ⊤ x.a).ge
  Ta_three := low_row fun x => x.acceleration_terms.2.1
  G_two _ h₁ hm := G_row h₁ hm

end Rows

end ForcingModel

end Curvature.Recovery
