import Curvature.Aggregation.AngularSlots.SharedCap

/-!
# Two coefficients on the scalar caps

Lemma `st:fd144-1:sharp-pair`. The product of Definition `st:fd144-1:slots` with the
undifferentiated scalars and two coefficients from `τ, χ, ζ, α, k, 𝔞` has the norm at most
`C η² W_ν(m) W_ν'(n) (1 + r)` if both coefficients belong to `{τ, χ}`, and at most
`C η² W_ν(m) W_ν'(n) √Λ` otherwise. Coefficients on distinct caps are estimated by the single slots.
Otherwise both coefficients are put on one cap, also those outside.
-/

open Filter Set MeasureTheory Metric Module
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere σ)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open TransportCap (SliceFrame)

variable {S Kg : ℝ}

namespace SlotProduct

variable (T : SlotProduct)

/-- The number of coefficients. -/
def count : ℕ := (T.slot 0).fields.length + (T.slot 1).fields.length + T.outside.length

/-- All attached coefficients belong to `A` and all outside coefficients belong to `B`. -/
def Only (A : Set CapField) (B : Set OutsideField) : Prop :=
  (∀ m, ∀ C ∈ (T.slot m).fields, C ∈ A) ∧ ∀ O ∈ T.outside, O ∈ B

end SlotProduct

/-- The constant of Lemma `st:fd144-1:sharp-pair`. -/
def GeometryConstants.pair (κ : GeometryConstants) (Kg : ℝ) : ℝ :=
  (κ.slot Kg + κ.centre Kg) ^ 2 + 4608 * √(1 + |κ.ℓ|) * κ.single.C * κ.K₁ ^ 2

namespace ScalarPair

variable {κ : PairConstants} {G : ChartedSlab S Kg} (P : ScalarPair κ G) (T : SlotProduct)

/-- The weight `W_ν(m) W_ν'(n)` of a product. -/
def weight : ℝ := P.W 0 (T.slot 0).rank * P.W 1 (T.slot 1).rank

theorem weight_rev (m : Fin 2) :
    P.W m (T.slot m).rank * P.W m.rev (T.slot m.rev).rank = P.weight T := by
  fin_cases m
  · rfl
  · exact mul_comm _ _

theorem weight_nonneg : 0 ≤ P.weight T := mul_nonneg (P.W_nonneg _ _) (P.W_nonneg _ _)

theorem productNorm_rev (e : SliceFrame G.slab) (m : Fin 2) :
    P.productNorm e T = ∫⁻ q, ‖P.slotCap e m (T.slot m) q‖ₑ * ‖G.outsideProduct e q T.outside‖ₑ *
      ‖P.slotCap e m.rev (T.slot m.rev) q‖ₑ ∂G.dV := by
  rw [P.productNorm_eq]
  refine lintegral_congr fun q => ?_
  fin_cases m
  · exact mul_right_comm _ _ _
  · refine Eq.trans ?_ (mul_right_comm _ _ _)
    exact congrArg (· * _) (mul_comm _ _)

/-- The inequality of Cauchy and Schwarz for a product. -/
theorem productNorm_le (e : SliceFrame G.slab) (m : Fin 2) : P.productNorm e T ≤
    eLpNorm (fun q => ‖P.slotCap e m (T.slot m) q‖ₑ * ‖G.outsideProduct e q T.outside‖ₑ) 2 G.dV *
      eLpNorm (P.slotCap e m.rev (T.slot m.rev)) 2 G.dV := by
  rw [P.productNorm_rev T e m,← eLpNorm_enorm (P.slotCap e m.rev (T.slot m.rev))]
  exact G.cauchy ((P.slotCap_measurable e m _).mul (outside_measurable e _))
    (P.slotCap_measurable e m.rev _)

/-- The `L²` norm of a slot without coefficients. -/
theorem slotCap_scalar (e : SliceFrame G.slab) (m : Fin 2) (s : CapSlot) (hs : s.scalar = .f)
    (hf : s.fields = []) :
    eLpNorm (P.slotCap e m s) 2 G.dV ≤ ENNReal.ofReal (P.W m s.rank) := by
  refine (eLpNorm_congr_norm_ae (.of_forall fun q => P.slotCap_nil m e s hs q hf)).trans_le ?_
  exact (P.bounds m).bulk e s.index s.index_mem s.rank s.power s.power_mem

end ScalarPair

namespace GeometryPair

variable {κ : GeometryConstants} {G : ChartedSlab S Kg} (P : GeometryPair κ G)
    (e : SliceFrame G.slab)

include P in
theorem pair_constant : 0 ≤ κ.pair Kg ∧ κ.slot Kg ^ 2 ≤ κ.pair Kg ∧
    512 * √(1 + |κ.ℓ|) * κ.single.C * κ.K₁ ^ 2 ≤ κ.pair Kg := by
  have hC₀ := zero_lt_one.trans_le κ.single.one_le_C
  obtain ⟨hs,hc⟩ := P.slot_nonneg
  have h₁ : 0 ≤ √(1 + |κ.ℓ|) * κ.single.C * κ.K₁ ^ 2 := by positivity
  have h₂ := mul_nonneg hs hc
  rw [GeometryConstants.pair]
  refine ⟨by positivity,?_,?_⟩
  · nlinarith [sq_nonneg (κ.centre Kg)]
  · nlinarith [sq_nonneg (κ.slot Kg + κ.centre Kg)]

/-- One coefficient in a slot. -/
theorem slotCap_single (m : Fin 2) (s : CapSlot) (hs : s.scalar = .f) {C : CapField}
    (hf : s.fields = [C]) :
    (C ∈ ({.tau,.chi,.d} : Set CapField) → eLpNorm (P.slotCap e m s) 2 G.dV ≤
      ENNReal.ofReal (κ.slot Kg * (P.symbol.η * P.W m s.rank))) ∧
    eLpNorm (P.slotCap e m s) 2 G.dV ≤ ENNReal.ofReal
      (κ.slot Kg * (P.symbol.η * P.spectral.Λ ^ (1 / 4 : ℝ) * P.W m s.rank)) := by
  have h₁ : eLpNorm (P.slotCap e m s) 2 G.dV = eLpNorm (P.A m e s.index s.rank fun q θ =>
      P.symbol.weighted s.power q θ • G.array e C q θ) 2 G.dV :=
    eLpNorm_congr_norm_ae (.of_forall fun q => P.slotCap_one m e s hs q hf)
  have h₂ (h : C ∈ ({.tau,.chi,.d} : Set CapField)) :=
    h₁.trans_le (P.row_smooth m s.power_mem e e s.index_mem s.rank h)
  refine ⟨h₂,?_⟩
  by_cases h : C ∈ ({.tau,.chi,.d} : Set CapField)
  · refine (h₂ h).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ?_ (P.W_nonneg m _)) P.slot_nonneg.1))
    exact le_mul_of_one_le_right P.symbol.η_mem.1.le P.residual_powers.2.2.2.2
  · refine h₁.trans_le (P.row_rough m s.power_mem e e s.index_mem s.rank ?_)
    have h₃ := s.fields_mem C (by rw [hf]; exact List.mem_singleton_self C)
    rcases h₃ with rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp) h
    · exact absurd (by simp) h
    · exact absurd (by simp) h
    · exact .inl rfl
    · exact .inr rfl

/-- Both coefficients on one cap or outside, with the factor `√Λ`. -/
theorem pair_shared (T : SlotProduct) (hf : ∀ m, (T.slot m).scalar = .f) (hn : T.count = 2)
    (hd : ∀ m, CapField.d ∉ (T.slot m).fields) (m : Fin 2) (h : (T.slot m.rev).fields = []) :
    P.productNorm e T ≤ ENNReal.ofReal
      (κ.pair Kg * (P.symbol.η ^ 2 * P.weight T * √P.spectral.Λ)) := by
  have hC₀ := zero_lt_one.trans_le κ.single.one_le_C
  have hw := P.weight_nonneg T
  have h₁ : (T.slot m).fields.length + T.outside.length = 2 := by
    rw [← hn,SlotProduct.count]
    fin_cases m
    · have h' : (T.slot 1).fields = [] := h
      simp [h']
    · have h' : (T.slot 0).fields = [] := h
      simp [h']
  refine (P.productNorm_le T e m).trans ((mul_le_mul' (P.shared m e (T.slot m) (hf m) T.outside h₁
    (hd m)) (P.slotCap_scalar e m.rev _ (hf _) h)).trans ?_)
  have h₂ := P.W_nonneg m (T.slot m).rank
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ = 512 * √(1 + |κ.ℓ|) * κ.single.C * κ.K₁ ^ 2 * (P.symbol.η ^ 2 *
        (P.W m (T.slot m).rank * P.W m.rev (T.slot m.rev).rank) * √P.spectral.Λ) := by ring
    _ ≤ _ := by
      rw [P.weight_rev]
      exact mul_le_mul_of_nonneg_right P.pair_constant.2.2 (by positivity)

/-- One coefficient on each cap. -/
theorem pair_distinct (T : SlotProduct) (hf : ∀ m, (T.slot m).scalar = .f) {C : Fin 2 → CapField}
    (h : ∀ m, (T.slot m).fields = [C m]) (hO : T.outside = []) :
    ((∀ m, C m ∈ ({.tau,.chi,.d} : Set CapField)) → P.productNorm e T ≤ ENNReal.ofReal
      (κ.pair Kg * (P.symbol.η ^ 2 * P.weight T))) ∧
    P.productNorm e T ≤ ENNReal.ofReal
      (κ.pair Kg * (P.symbol.η ^ 2 * P.weight T * √P.spectral.Λ)) := by
  have hη := P.symbol.η_mem.1.le
  have hw := P.weight_nonneg T
  have hs := P.slot_nonneg.1
  have h₁ : P.productNorm e T ≤ eLpNorm (P.slotCap e 0 (T.slot 0)) 2 G.dV *
      eLpNorm (P.slotCap e 1 (T.slot 1)) 2 G.dV := by
    refine (P.productNorm_le T e 0).trans_eq (congrArg (· * _) ?_)
    refine eLpNorm_congr_enorm_ae (G.dV_mem.mono fun q hq => ?_)
    have h₂ : ‖G.outsideProduct e q T.outside‖ = 1 := by
      rw [G.outsideProduct_norm e hq,hO,List.map_nil,List.prod_nil]
    rw [enorm_eq_self,← ofReal_norm (G.outsideProduct e q T.outside),h₂,ENNReal.ofReal_one,mul_one]
  have hW (m : Fin 2) := P.W_nonneg m (T.slot m).rank
  have hW₀ := hW 0
  have hW₁ := hW 1
  have key {x : ℝ} (hx : 0 ≤ x) (h₃ : ∀ m, eLpNorm (P.slotCap e m (T.slot m)) 2 G.dV ≤
      ENNReal.ofReal (κ.slot Kg * (P.symbol.η * x * P.W m (T.slot m).rank))) :
      P.productNorm e T ≤ ENNReal.ofReal
        (κ.pair Kg * (P.symbol.η ^ 2 * P.weight T * (x * x))) := by
    refine (h₁.trans (mul_le_mul' (h₃ 0) (h₃ 1))).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = κ.slot Kg ^ 2 * (P.symbol.η ^ 2 * P.weight T * (x * x)) := by
          rw [ScalarPair.weight]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right P.pair_constant.2.1 (by positivity)
  have hΛ := ScalarPair.Λ_pos P.spectral
  refine ⟨fun hC => ?_,?_⟩
  · have h₄ := key zero_le_one fun m => by
      rw [mul_one]
      exact (P.slotCap_single e m _ (hf m) (h m)).1 (hC m)
    rwa [mul_one,mul_one] at h₄
  · have h₄ := key (Real.rpow_nonneg hΛ.le (1 / 4)) fun m =>
      (P.slotCap_single e m _ (hf m) (h m)).2
    rwa [← Real.rpow_add hΛ,show (1 / 4 + 1 / 4 : ℝ) = 1 / 2 by norm_num,← Real.sqrt_eq_rpow] at h₄

/-- Two coefficients from `τ, χ` on one cap. -/
theorem pair_smooth (T : SlotProduct) (hf : ∀ m, (T.slot m).scalar = .f) (m : Fin 2)
    {C₁ C₂ : CapField} (h₁ : C₁ ∈ ({.tau,.chi} : Set CapField))
    (h₂ : C₂ ∈ ({.tau,.chi} : Set CapField)) (h : (T.slot m).fields = [C₁,C₂])
    (h₀ : (T.slot m.rev).fields = []) (hO : T.outside = []) :
    P.productNorm e T ≤ ENNReal.ofReal
      (κ.pair Kg * (P.symbol.η ^ 2 * P.weight T * (1 + P.r))) := by
  have h₃ := P.shared_smooth m e e (T.slot m).index_mem (T.slot m).rank (T.slot m).power_mem h₁ h₂
    m.rev (T.slot m.rev).index_mem (T.slot m.rev).rank (T.slot m.rev).power_mem
  rw [P.weight_rev] at h₃
  refine Eq.trans_le ?_ h₃
  rw [P.productNorm_rev T e m]
  refine lintegral_congr_ae (G.dV_mem.mono fun q hq => ?_)
  have h₄ : ‖G.outsideProduct e q T.outside‖ = 1 := by
    rw [G.outsideProduct_norm e hq,hO,List.map_nil,List.prod_nil]
  change _ * _ * _ = _
  rw [← ofReal_norm (G.outsideProduct e q T.outside),h₄,ENNReal.ofReal_one,mul_one,
    ← ofReal_norm (P.slotCap e m (T.slot m) q),P.slotCap_two m e _ (hf m) q h,
    ← ofReal_norm (P.slotCap e m.rev (T.slot m.rev) q),P.slotCap_nil m.rev e _ (hf _) q h₀,
    ofReal_norm,ofReal_norm]

/-- Lemma `st:fd144-1:sharp-pair`. -/
theorem sharp_pair (T : SlotProduct) (hf : ∀ m, (T.slot m).scalar = .f) (hn : T.count = 2)
    (hT : T.Only {.tau,.chi,.zeta,.alpha} univ) :
    (T.Only {.tau,.chi} ∅ → P.productNorm e T ≤ ENNReal.ofReal
      (κ.pair Kg * (P.symbol.η ^ 2 * P.weight T * (1 + P.r)))) ∧
    (¬ T.Only {.tau,.chi} ∅ → P.productNorm e T ≤ ENNReal.ofReal
      (κ.pair Kg * (P.symbol.η ^ 2 * P.weight T * √P.spectral.Λ))) := by
  have hd (m : Fin 2) : CapField.d ∉ (T.slot m).fields := fun h => by
    have h' := hT.1 m _ h
    simp at h'
  have hO (h : T.Only {.tau,.chi} ∅) : T.outside = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun O hO => h.2 O hO
  have key (m : Fin 2) (h : (T.slot m.rev).fields = []) (h' : (T.slot 0).fields.length +
      (T.slot 1).fields.length = (T.slot m).fields.length) :
      (T.Only {.tau,.chi} ∅ → P.productNorm e T ≤ ENNReal.ofReal
        (κ.pair Kg * (P.symbol.η ^ 2 * P.weight T * (1 + P.r)))) ∧
      (¬ T.Only {.tau,.chi} ∅ → P.productNorm e T ≤ ENNReal.ofReal
        (κ.pair Kg * (P.symbol.η ^ 2 * P.weight T * √P.spectral.Λ))) := by
    refine ⟨fun hS => ?_,fun _ => P.pair_shared e T hf hn hd m h⟩
    have h₁ : (T.slot m).fields.length = 2 := by
      have h₂ := hn
      rw [SlotProduct.count,hO hS,List.length_nil,add_zero] at h₂
      exact h'.symm.trans h₂
    obtain ⟨C₁,C₂,h₂⟩ := List.length_eq_two.mp h₁
    exact P.pair_smooth e T hf m (hS.1 m C₁ (by rw [h₂]; simp)) (hS.1 m C₂ (by rw [h₂]; simp)) h₂ h
      (hO hS)
  by_cases h₁ : (T.slot 1).fields = []
  · exact key 0 h₁ (by rw [h₁,List.length_nil,add_zero])
  by_cases h₀ : (T.slot 0).fields = []
  · exact key 1 h₀ (by rw [h₀,List.length_nil,zero_add])
  have h₂ := List.length_pos_iff.mpr h₁
  have h₃ := List.length_pos_iff.mpr h₀
  have h₄ := hn
  rw [SlotProduct.count] at h₄
  obtain ⟨C₀,hC₀⟩ := List.length_eq_one_iff.mp (show (T.slot 0).fields.length = 1 by omega)
  obtain ⟨C₁,hC₁⟩ := List.length_eq_one_iff.mp (show (T.slot 1).fields.length = 1 by omega)
  have h₅ : T.outside = [] := List.length_eq_zero_iff.mp (by omega)
  have h₆ : ∀ m, (T.slot m).fields = [![C₀,C₁] m] := fun m => by
    fin_cases m
    · exact hC₀
    · exact hC₁
  have h₇ := P.pair_distinct e T hf h₆ h₅
  refine ⟨fun hS => (h₇.1 fun m => ?_).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ?_ ?_) P.pair_constant.1)),fun _ => h₇.2⟩
  · have h₈ := hS.1 m (![C₀,C₁] m) (by rw [h₆ m]; exact List.mem_singleton_self _)
    rcases h₈ with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact mul_nonneg (sq_nonneg _) (P.weight_nonneg T)
  · linarith [P.one_le_r]

end GeometryPair

end Curvature.Aggregation.CapInputs
