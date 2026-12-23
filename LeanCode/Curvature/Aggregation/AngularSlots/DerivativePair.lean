import Curvature.Aggregation.AngularSlots.DerivativeSlots

/-!
# A coefficient and a scalar derivative

Lemma `st:fd144-1:derivative-pair`. The product of Definition `st:fd144-1:slots` with one derivative
`d_P f` or `Nf` and one coefficient has the norm at most `C η W_ν(m) W_ν'(n)` times `Λ^(1/2)` for
`τ, χ, d, 𝔞` and times `Λ^(5/6)` for `ζ, α, k`. If `χ` or `d` shares the slot of the derivative, the
derivative is `d_P`. The placement of the coefficient and of the derivative is arbitrary.
-/

open Filter Set MeasureTheory Metric Module
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere σ)
open Background (holder_nonnegative)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open TransportCap (SliceFrame)

variable {S Kg : ℝ}

/-- The constant of Lemma `st:fd144-1:derivative-pair`. -/
def GeometryConstants.derivative (κ : GeometryConstants) (Kg : ℝ) : ℝ :=
  κ.slot Kg ^ 2 * (1 + κ.K₁) + κ.slot Kg * κ.K₁ +
    512 * √(1 + |κ.ℓ|) * (√Kg + 1) * κ.K₁ ^ 2 * (1 + κ.slot Kg)

namespace ScalarPair

variable {κ : PairConstants} {G : ChartedSlab S Kg} (P : ScalarPair κ G) (T : SlotProduct)
    (e : SliceFrame G.slab)

/-- Hölder's inequality for a product. -/
theorem productNorm_holder (m : Fin 2) {a b : ℝ≥0∞} (h : a⁻¹ + b⁻¹ = 1⁻¹) : P.productNorm e T ≤
    eLpNorm (fun q => ‖P.slotCap e m (T.slot m) q‖ₑ * ‖G.outsideProduct e q T.outside‖ₑ) a G.dV *
      eLpNorm (P.slotCap e m.rev (T.slot m.rev)) b G.dV := by
  rw [P.productNorm_rev T e m,← eLpNorm_enorm (P.slotCap e m.rev (T.slot m.rev))]
  refine Eq.trans_le ?_ (holder_nonnegative h ((P.slotCap_measurable e m _).mul
    (outside_measurable e _)) (P.slotCap_measurable e m.rev _))
  rw [eLpNorm_one_eq_lintegral_enorm]
  rfl

/-- Without outside coefficients only the caps remain. -/
theorem outside_nil (hO : T.outside = []) (m : Fin 2) (p : ℝ≥0∞) :
    eLpNorm (fun q => ‖P.slotCap e m (T.slot m) q‖ₑ * ‖G.outsideProduct e q T.outside‖ₑ) p G.dV =
      eLpNorm (P.slotCap e m (T.slot m)) p G.dV := by
  refine eLpNorm_congr_enorm_ae (G.dV_mem.mono fun q hq => ?_)
  have h : ‖G.outsideProduct e q T.outside‖ = 1 := by
    rw [G.outsideProduct_norm e hq,hO,List.map_nil,List.prod_nil]
  rw [enorm_eq_self,← ofReal_norm (G.outsideProduct e q T.outside),h,ENNReal.ofReal_one,mul_one]

end ScalarPair

namespace GeometryPair

variable {κ : GeometryConstants} {G : ChartedSlab S Kg} (P : GeometryPair κ G)
    (e : SliceFrame G.slab)

include P in
theorem derivative_constant : κ.slot Kg ^ 2 ≤ κ.derivative Kg ∧
    κ.slot Kg ^ 2 * κ.K₁ ≤ κ.derivative Kg ∧ κ.slot Kg * κ.K₁ ≤ κ.derivative Kg ∧
    512 * √(1 + |κ.ℓ|) * √Kg * κ.K₁ ^ 2 ≤ κ.derivative Kg ∧
    512 * √(1 + |κ.ℓ|) * 1 * κ.K₁ ^ 2 ≤ κ.derivative Kg ∧
    512 * √(1 + |κ.ℓ|) * 1 * κ.K₁ ^ 2 * κ.slot Kg ≤ κ.derivative Kg := by
  have hK₁ := P.K₁_pos.le
  have hs := P.slot_nonneg.1
  have h₁ : 0 ≤ κ.slot Kg ^ 2 := sq_nonneg _
  have h₂ : 0 ≤ κ.slot Kg ^ 2 * κ.K₁ := by positivity
  have h₃ : 0 ≤ κ.slot Kg * κ.K₁ := by positivity
  have h₄ : 0 ≤ 512 * √(1 + |κ.ℓ|) * √Kg * κ.K₁ ^ 2 := by positivity
  have h₅ : 0 ≤ 512 * √(1 + |κ.ℓ|) * 1 * κ.K₁ ^ 2 := by positivity
  have h₆ : 0 ≤ 512 * √(1 + |κ.ℓ|) * 1 * κ.K₁ ^ 2 * κ.slot Kg := by positivity
  have h₇ : 0 ≤ 512 * √(1 + |κ.ℓ|) * √Kg * κ.K₁ ^ 2 * κ.slot Kg := by positivity
  have h₈ : κ.derivative Kg = κ.slot Kg ^ 2 + κ.slot Kg ^ 2 * κ.K₁ + κ.slot Kg * κ.K₁ +
      512 * √(1 + |κ.ℓ|) * √Kg * κ.K₁ ^ 2 + 512 * √(1 + |κ.ℓ|) * 1 * κ.K₁ ^ 2 +
      512 * √(1 + |κ.ℓ|) * 1 * κ.K₁ ^ 2 * κ.slot Kg +
      512 * √(1 + |κ.ℓ|) * √Kg * κ.K₁ ^ 2 * κ.slot Kg := by
    rw [GeometryConstants.derivative]
    ring
  rw [h₈]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- The powers of `Λ` for the second case. -/
theorem derivative_powers : √P.spectral.Λ * P.spectral.Λ ^ (1 / 4 : ℝ) ≤
      P.spectral.Λ ^ (5 / 6 : ℝ) ∧
    √P.spectral.Λ * P.spectral.Λ ^ (1 / 3 : ℝ) = P.spectral.Λ ^ (5 / 6 : ℝ) := by
  have hΛ := ScalarPair.Λ_pos P.spectral
  rw [Real.sqrt_eq_rpow,← Real.rpow_add hΛ,← Real.rpow_add hΛ]
  exact ⟨Real.rpow_le_rpow_of_exponent_le (ScalarPair.one_le_Λ P.spectral) (by norm_num),
    by norm_num⟩

/-- The scalar cap in `L³`. -/
theorem slotCap_cubic (m : Fin 2) (s : CapSlot) (hs : s.scalar = .f) (hf : s.fields = []) :
    eLpNorm (P.slotCap e m s) 3 G.dV ≤
      ENNReal.ofReal (κ.slot Kg * (P.spectral.Λ ^ (1 / 3 : ℝ) * P.W m s.rank)) := by
  refine (eLpNorm_congr_norm_ae (.of_forall fun q => P.slotCap_nil m e s hs q hf)).trans_le ?_
  refine ((P.single_slots m s.power_mem e e s.index_mem s.rank).1 3 (by norm_num)).trans_eq ?_
  rw [ENNReal.toReal_ofNat]
  norm_num

variable (T : SlotProduct) (m : Fin 2)
    (hs : (T.slot m).scalar ∈ ({.dP,.N} : Set ScalarSlot)) (hs' : (T.slot m.rev).scalar = .f)
include hs hs'

/-- The coefficient on the cap of the undifferentiated scalar. -/
theorem derivative_distinct (hf : (T.slot m).fields = []) {C : CapField}
    (hf' : (T.slot m.rev).fields = [C]) (hO : T.outside = []) :
    (C ∈ ({.tau,.chi,.d} : Set CapField) → P.productNorm e T ≤ ENNReal.ofReal
      (κ.derivative Kg * (P.symbol.η * P.weight T * √P.spectral.Λ))) ∧
    P.productNorm e T ≤ ENNReal.ofReal
      (κ.derivative Kg * (P.symbol.η * P.weight T * P.spectral.Λ ^ (5 / 6 : ℝ))) := by
  have hη := P.symbol.η_mem.1.le
  have hw := P.weight_nonneg T
  have hc := P.slot_nonneg.1
  have hW := P.W_nonneg m (T.slot m).rank
  have h₁ := P.productNorm_le T e m
  rw [P.outside_nil T e hO] at h₁
  have h₂ := P.slotCap_derivative m e (T.slot m) hs hf
  have h₃ := P.slotCap_single e m.rev (T.slot m.rev) hs' hf'
  have hD := P.derivative_constant.1
  have hΛ := ScalarPair.Λ_pos P.spectral
  refine ⟨fun hC => (h₁.trans (mul_le_mul' h₂ (h₃.1 hC))).trans ?_,
    (h₁.trans (mul_le_mul' h₂ h₃.2)).trans ?_⟩
  · rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = κ.slot Kg ^ 2 * (P.symbol.η * (P.W m (T.slot m).rank *
          P.W m.rev (T.slot m.rev).rank) * √P.spectral.Λ) := by ring
      _ ≤ _ := by
        rw [P.weight_rev]
        exact mul_le_mul_of_nonneg_right hD (by positivity)
  · rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = κ.slot Kg ^ 2 * (P.symbol.η * (P.W m (T.slot m).rank *
          P.W m.rev (T.slot m.rev).rank) *
            (√P.spectral.Λ * P.spectral.Λ ^ (1 / 4 : ℝ))) := by ring
      _ ≤ _ := by
        rw [P.weight_rev]
        exact mul_le_mul hD (mul_le_mul_of_nonneg_left P.derivative_powers.1 (by positivity))
          (by positivity) ((sq_nonneg _).trans hD)

/-- One of `τ, χ, d` on the slot of the derivative. -/
theorem derivative_smooth {C : CapField} (hf : (T.slot m).fields = [C])
    (hf' : (T.slot m.rev).fields = []) (hO : T.outside = [])
    (hC : C ∈ ({.tau,.chi,.d} : Set CapField)) (hC' : C ≠ .tau → (T.slot m).scalar = .dP) :
    P.productNorm e T ≤ ENNReal.ofReal
      (κ.derivative Kg * (P.symbol.η * P.weight T * √P.spectral.Λ)) := by
  have hη := P.symbol.η_mem.1.le
  have hw := P.weight_nonneg T
  have hW := P.W_nonneg m (T.slot m).rank
  have h₁ := P.productNorm_le T e m
  rw [P.outside_nil T e hO] at h₁
  have h₂ := P.slotCap_scalar e m.rev _ hs' hf'
  have key {a : ℝ} (ha : 0 ≤ a) (h : G.own (P.B m) 2 ((T.slot m).symbol P.symbol e) ≤
      ENNReal.ofReal (8 * a * ((κ.K₁ * P.symbol.η) * (κ.K₁ * P.symbol.e))))
      (hD : 512 * √(1 + |κ.ℓ|) * a * κ.K₁ ^ 2 ≤ κ.derivative Kg) : P.productNorm e T ≤
        ENNReal.ofReal (κ.derivative Kg * (P.symbol.η * P.weight T * √P.spectral.Λ)) := by
    refine (h₁.trans (mul_le_mul' (P.derivative_lift m e _ one_le_two le_rfl h) h₂)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = 512 * √(1 + |κ.ℓ|) * a * κ.K₁ ^ 2 * (P.symbol.η * (P.W m (T.slot m).rank *
          P.W m.rev (T.slot m.rev).rank) * √P.spectral.Λ) := by ring
      _ ≤ _ := by
        rw [P.weight_rev]
        exact mul_le_mul_of_nonneg_right hD (by positivity)
  obtain ⟨-,-,-,h₃,h₄,-⟩ := P.derivative_constant
  by_cases h : C = .tau
  · subst h
    exact key zero_le_one (P.own_trace m e _ hs hf) h₄
  · exact key (Real.sqrt_nonneg _) (P.own_screen m e _ (hC' h) hf hC) h₃

/-- One of `ζ, α` on the slot of the derivative. -/
theorem derivative_rough {C : CapField} (hf : (T.slot m).fields = [C])
    (hf' : (T.slot m.rev).fields = []) (hO : T.outside = [])
    (hC : C ∈ ({.zeta,.alpha} : Set CapField)) : P.productNorm e T ≤ ENNReal.ofReal
      (κ.derivative Kg * (P.symbol.η * P.weight T * P.spectral.Λ ^ (5 / 6 : ℝ))) := by
  have hη := P.symbol.η_mem.1.le
  have hw := P.weight_nonneg T
  have hc := P.slot_nonneg.1
  have hW := P.W_nonneg m (T.slot m).rank
  have hΛ := ScalarPair.Λ_pos P.spectral
  have h₁ := P.productNorm_holder T e m holder_three_halves
  rw [P.outside_nil T e hO] at h₁
  refine (h₁.trans (mul_le_mul' (P.derivative_lift m e _ three_halves.1 three_halves.2
    (P.own_rough m e _ hs hf hC)) (P.slotCap_cubic e m.rev _ hs' hf'))).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ = 512 * √(1 + |κ.ℓ|) * 1 * κ.K₁ ^ 2 * κ.slot Kg * (P.symbol.η *
        (P.W m (T.slot m).rank * P.W m.rev (T.slot m.rev).rank) *
          (√P.spectral.Λ * P.spectral.Λ ^ (1 / 3 : ℝ))) := by ring
    _ ≤ _ := by
      rw [P.weight_rev,P.derivative_powers.2]
      exact mul_le_mul_of_nonneg_right P.derivative_constant.2.2.2.2.2 (by positivity)

/-- The coefficients outside. -/
theorem derivative_outside (hf : (T.slot m).fields = []) (hf' : (T.slot m.rev).fields = []) :
    (T.outside = [.acc] → P.productNorm e T ≤ ENNReal.ofReal
      (κ.derivative Kg * (P.symbol.η * P.weight T * √P.spectral.Λ))) ∧
    (T.outside = [.k] → P.productNorm e T ≤ ENNReal.ofReal
      (κ.derivative Kg * (P.symbol.η * P.weight T * P.spectral.Λ ^ (5 / 6 : ℝ)))) := by
  have hη := P.symbol.η_mem.1.le
  have hK₁ := P.K₁_pos.le
  have hw := P.weight_nonneg T
  have hc := P.slot_nonneg.1
  have hW := P.W_nonneg m (T.slot m).rank
  have hΛ := ScalarPair.Λ_pos P.spectral
  have h₂ := P.slotCap_derivative m e (T.slot m) hs hf
  have h₀ {O : OutsideField} (hO : T.outside = [O]) {q : Event} (hq : q.1 ∈ Icc 0 S) :
      ‖G.outsideProduct e q T.outside‖ = G.outsideSize O q := by
    rw [G.outsideProduct_norm e hq,hO,List.map_singleton,List.prod_singleton]
  constructor
  · intro hO
    have h₃ : eLpNorm (fun q => ‖P.slotCap e m (T.slot m) q‖ₑ *
        ‖G.outsideProduct e q T.outside‖ₑ) 2 G.dV ≤ ENNReal.ofReal (κ.K₁ * P.symbol.η) *
          eLpNorm (P.slotCap e m (T.slot m)) 2 G.dV := by
      refine norm_scale (G.dV_mem.mono fun q hq => ?_) 2
      rw [enorm_eq_self,mul_comm,← ofReal_norm (G.outsideProduct e q T.outside),h₀ hO hq]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (P.lapse_slope_le hq)) le_rfl
    refine ((P.productNorm_le T e m).trans (mul_le_mul' (h₃.trans (mul_le_mul' le_rfl h₂))
      (P.slotCap_scalar e m.rev _ hs' hf'))).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = κ.slot Kg * κ.K₁ * (P.symbol.η * (P.W m (T.slot m).rank *
          P.W m.rev (T.slot m.rev).rank) * √P.spectral.Λ) := by ring
      _ ≤ _ := by
        rw [P.weight_rev]
        exact mul_le_mul_of_nonneg_right P.derivative_constant.2.2.1 (by positivity)
  · intro hO
    have h₃ : eLpNorm (fun q => ‖G.outsideProduct e q T.outside‖ₑ) 6 G.dV ≤
        ENNReal.ofReal (κ.K₁ * P.symbol.η) := by
      refine (eLpNorm_enorm _).trans_le ((eLpNorm_congr_norm_ae (g := G.outsideSize .k)
        (G.dV_mem.mono fun q hq => ?_)).trans_le (le_self_add.trans (P.geometry 0).bulk))
      rw [h₀ hO hq,Real.norm_of_nonneg (G.outsideSize_nonneg _ _)]
    have h₄ := holder_nonnegative ((add_comm _ _).trans holder_six_two)
      (P.slotCap_measurable e m (T.slot m)) (ScalarPair.outside_measurable e T.outside)
    rw [eLpNorm_enorm (P.slotCap e m (T.slot m))] at h₄
    refine ((P.productNorm_holder T e m holder_three_halves).trans (mul_le_mul'
      (h₄.trans (mul_le_mul' h₂ h₃)) (P.slotCap_cubic e m.rev _ hs' hf'))).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = κ.slot Kg ^ 2 * κ.K₁ * (P.symbol.η * (P.W m (T.slot m).rank *
          P.W m.rev (T.slot m.rev).rank) *
            (√P.spectral.Λ * P.spectral.Λ ^ (1 / 3 : ℝ))) := by ring
      _ ≤ _ := by
        rw [P.weight_rev,P.derivative_powers.2]
        exact mul_le_mul_of_nonneg_right P.derivative_constant.2.1 (by positivity)

/-- Lemma `st:fd144-1:derivative-pair`. The derivative is on the slot `m`. -/
theorem derivative_pair (hn : T.count = 1) (hT : ∀ C ∈ (T.slot m).fields,
      C ∈ ({.chi,.d} : Set CapField) → (T.slot m).scalar = .dP) :
    (T.Only {.tau,.chi,.d} {.acc} → P.productNorm e T ≤ ENNReal.ofReal
      (κ.derivative Kg * (P.symbol.η * P.weight T * √P.spectral.Λ))) ∧
    (T.Only {.zeta,.alpha} {.k} → P.productNorm e T ≤ ENNReal.ofReal
      (κ.derivative Kg * (P.symbol.η * P.weight T * P.spectral.Λ ^ (5 / 6 : ℝ)))) := by
  have h₀ : (T.slot m).fields.length + (T.slot m.rev).fields.length + T.outside.length = 1 := by
    have h := hn
    rw [SlotProduct.count] at h
    fin_cases m
    · exact h
    · change (T.slot 1).fields.length + (T.slot 0).fields.length + T.outside.length = 1
      omega
  by_cases h₁ : T.outside = []
  · rw [h₁,List.length_nil,add_zero] at h₀
    by_cases h₂ : (T.slot m).fields = []
    · rw [h₂,List.length_nil,zero_add] at h₀
      obtain ⟨C,hC⟩ := List.length_eq_one_iff.mp h₀
      have h₃ := P.derivative_distinct e T m hs hs' h₂ hC h₁
      have h₄ : C ∈ (T.slot m.rev).fields := by
        rw [hC]
        exact List.mem_singleton_self C
      exact ⟨fun hS => h₃.1 (hS.1 _ C h₄),fun _ => h₃.2⟩
    · have h₃ := List.length_pos_iff.mpr h₂
      obtain ⟨C,hC⟩ := List.length_eq_one_iff.mp (show (T.slot m).fields.length = 1 by omega)
      have h₄ : (T.slot m.rev).fields = [] := List.length_eq_zero_iff.mp (by omega)
      have h₅ : C ∈ (T.slot m).fields := by
        rw [hC]
        exact List.mem_singleton_self C
      refine ⟨fun hS => P.derivative_smooth e T m hs hs' hC h₄ h₁ (hS.1 _ C h₅) fun h => ?_,
        fun hS => P.derivative_rough e T m hs hs' hC h₄ h₁ (hS.1 _ C h₅)⟩
      exact hT C h₅ ((hS.1 _ C h₅).resolve_left h)
  · have h₂ := List.length_pos_iff.mpr h₁
    obtain ⟨O,hO⟩ := List.length_eq_one_iff.mp (show T.outside.length = 1 by omega)
    have h₃ : (T.slot m).fields = [] := List.length_eq_zero_iff.mp (by omega)
    have h₄ : (T.slot m.rev).fields = [] := List.length_eq_zero_iff.mp (by omega)
    have h₅ : O ∈ T.outside := by
      rw [hO]
      exact List.mem_singleton_self O
    have h₆ := P.derivative_outside e T m hs hs' h₃ h₄
    exact ⟨fun hS => h₆.1 (hO.trans (congrArg (fun O => [O]) (hS.2 O h₅))),
      fun hS => h₆.2 (hO.trans (congrArg (fun O => [O]) (hS.2 O h₅)))⟩

end GeometryPair

end Curvature.Aggregation.CapInputs
