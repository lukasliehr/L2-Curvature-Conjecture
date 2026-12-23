import Curvature.Aggregation.CoefficientBounds.ScalarRows
import Curvature.Aggregation.CompactNormal.Rows

/-!
# The rows with tabulated products

For Lemma `st:fm144-3:compact-normal`. Seven of the nine rows have a finite expansion in the entries
of `d_P f`, `Nf`, `f` and of one coefficient. The products `(Vf)G/q` and `(Nf)G` have the inverse
degrees `1, 0` and the size `Λ`, with both derivatives in `L²`. The rows with `τ'/q`, `d/q` and
`-χ(V,V)/q²` have the inverse degree `2` and the size `η Λ^(1/2)`, the rows with `(ζ+k₁)(V)/q` and
`k(N,N)` have the inverse degrees `1, 0` and the size `η Λ^(5/6)`. All costs are at most
`Λ^(-1/2) r⁻¹ + Λ⁻¹ + Λ^(-1/2) r⁻²`.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation.CompactNormal

open Angular (Space Sphere)
open CapInputs
open GeometricRows
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical (nonaffinity)
open Optical.NormalData (Event)
open Optical.PhaseSlab (tau)
open TransportCap (SliceFrame)

/-! ### Expansions -/

/-- The indices of the seven rows. -/
def mildIndex : Fin 7 → Fin 9 := ![1,2,4,5,6,7,8]

/-- The coefficients in these rows. -/
def mildClass : Fin 7 → List (Set Entry) :=
  ![[],[],[fieldClass 1 .tau],[fieldClass 0 .d],[fieldClass 0 .chi],
    [fieldClass 0 .zeta ∪ fieldClass 0 .alpha],[outsideClass .k]]

/-- The scalars at the two angles. -/
def mildScalars : Fin 7 → Fin 2 → ScalarSlot :=
  ![![.dP,.N],![.N,.N],![.f,.N],![.f,.N],![.f,.N],![.f,.N],![.f,.N]]

/-- The inverse degrees. -/
def mildDegree : Fin 7 → ℤ := ![1,0,2,2,2,1,0]

/-- The exponents of `Λ` in the sizes of the products. -/
def mildPower : Fin 7 → ℝ := ![1,1,1/2,1/2,1/2,5/6,5/6]

theorem ex_tau' : Ex [fieldClass 1 .tau] 0 fun x => tau x.G.phase x.q x.θ' :=
  (Expands.entry (Entry.field 1 .tau ![]) (mem_range_self _)).congr fun _ => rfl

theorem ex_d : Ex [fieldClass 0 .d] 0 fun x => nonaffinity x.G.phase x.q x.θ :=
  (Expands.entry (Entry.field 0 .d ![]) (mem_range_self _)).congr fun _ => rfl

theorem mild_expansion (i : Fin 7) :
    Ex (mildClass i ++ [scalarEntries 0 (mildScalars i 0),scalarEntries 1 (mildScalars i 1)])
      (mildDegree i) fun x => normalRow x.G.phase (fun r => x.symbol.f r x.θ)
        (fun r => x.symbol.f r x.θ') x.q x.θ x.θ' (mildIndex i) := by
  have fg := (ex_scalar 0).mul (ex_normalD 1)
  fin_cases i
  · have h := (ex_q_inv.mul ((lin_screenD 0).value vec_V)).mul (ex_normalD 1)
    refine (h.le (by norm_num [mildDegree])).congr fun x => ?_
    have h₁ : Canonical.screenD x.G.phase x.q x.θ (fun q => x.symbol.f q x.θ) x.Vv =
        diff (E := Space) (Time.Domain.closedInterval x.G.pos) (fun q => x.symbol.f q x.θ) x.q
          (0,x.Vv) :=
      congrArg (fun v => diff (E := Space) (Time.Domain.closedInterval x.G.pos)
        (fun q => x.symbol.f q x.θ) x.q (0,v))
          (Canonical.angle_projections x.G.phase x.mem (mem_univ x.θ) (mem_univ x.θ')).2.1
    change diff (E := Space) (Time.Domain.closedInterval x.G.pos) (fun q => x.symbol.f q x.θ) x.q
      (0,x.Vv) * x.G.normalD x.θ' (fun q => x.symbol.f q x.θ') x.q / x.qv =
        x.qv⁻¹ * Canonical.screenD x.G.phase x.q x.θ (fun q => x.symbol.f q x.θ) x.Vv *
          x.G.normalD x.θ' (fun q => x.symbol.f q x.θ') x.q
    rw [h₁,div_eq_mul_inv]
    ring
  · exact ((ex_normalD 0).mul (ex_normalD 1)).congr fun _ => rfl
  · refine (((ex_q_inv.mul ex_tau').mul fg).le (by norm_num [mildDegree])).congr fun x => ?_
    exact (div_eq_mul_inv _ _).trans ((mul_comm _ _).trans (mul_assoc _ _ _).symm)
  · refine (((ex_q_inv.mul ex_d).mul fg).le (by norm_num [mildDegree])).congr fun x => ?_
    exact (div_eq_mul_inv _ _).trans ((mul_comm _ _).trans (mul_assoc _ _ _).symm)
  · have h := (ex_q_inv.mul ex_q_inv).mul ((form_chi 0).value vec_V vec_V)
    refine (((h.neg).mul fg).le (by norm_num [mildDegree])).congr fun x => ?_
    let g := x.G.normalD x.θ' (fun q => x.symbol.f q x.θ') x.q
    change -(x.chiv 0 x.Vv x.Vv * (x.symbol.f x.q x.θ * g) / x.qv ^ 2) =
      -(x.qv⁻¹ * x.qv⁻¹ * x.chiv 0 x.Vv x.Vv) * (x.symbol.f x.q x.θ * g)
    rw [div_eq_mul_inv,pow_two,mul_inv]
    ring
  · have h₁ := ((lin_zeta 0).value vec_V).mono
      (c' := [fieldClass 0 .zeta ∪ fieldClass 0 .alpha]) (d' := -1)
        (.cons subset_union_left .nil) (by norm_num)
    have h₂ := ((vec_alpha 0).product vec_V).mono
      (c' := [fieldClass 0 .zeta ∪ fieldClass 0 .alpha]) (d' := -1)
        (.cons subset_union_right .nil) (by norm_num)
    refine (((ex_q_inv.mul ((h₁.smul 2).add h₂)).mul fg).le
      (by norm_num [mildDegree])).congr fun x => ?_
    have h₃ : Canonical.k₁ x.G.phase x.q x.θ x.Vv = Canonical.zeta x.G.phase x.q x.θ x.Vv +
        x.G.slab.slice x.q (x.alphav 0) x.Vv :=
      eq_add_of_sub_eq' (Canonical.alpha_pair x.G.phase x.θ x.mem x.Vv).symm
    let g := x.G.normalD x.θ' (fun q => x.symbol.f q x.θ') x.q
    change (Canonical.zeta x.G.phase x.q x.θ x.Vv + Canonical.k₁ x.G.phase x.q x.θ x.Vv) *
      (x.symbol.f x.q x.θ * g) / x.qv = x.qv⁻¹ * (2 * Canonical.zeta x.G.phase x.q x.θ x.Vv +
        x.G.slab.slice x.q (x.alphav 0) x.Vv) * (x.symbol.f x.q x.θ * g)
    rw [h₃,div_eq_mul_inv]
    ring
  · exact (((form_k.value (vec_N 0) (vec_N 0)).mul fg).le (by norm_num [mildDegree])).congr
      fun _ => rfl

/-! ### The products of the caps -/

theorem mildClass_coefficient (i : Fin 7) : ∀ A ∈ mildClass i, A ⊆ coefficientEntries := by
  have h₁ {m : Fin 2} {C : CapField} (hC : C ∈ attachedFields) :
      fieldClass m C ⊆ coefficientEntries := by
    rintro _ ⟨I,rfl⟩
    exact .inl ⟨m,C,I,hC,rfl⟩
  have h₂ {A B : Set Entry} (h : B ⊆ coefficientEntries) (hA : A ∈ [B]) :
      A ⊆ coefficientEntries := by rwa [List.mem_singleton.mp hA]
  intro A hA
  fin_cases i
  · exact absurd hA List.not_mem_nil
  · exact absurd hA List.not_mem_nil
  · exact h₂ (h₁ (by simp [attachedFields])) hA
  · exact h₂ (h₁ (by simp [attachedFields])) hA
  · exact h₂ (h₁ (by simp [attachedFields])) hA
  · exact h₂ (union_subset (h₁ (by simp [attachedFields])) (h₁ (by simp [attachedFields]))) hA
  · refine h₂ ?_ hA
    rintro _ ⟨I,rfl⟩
    exact .inr ⟨.k,I,rfl⟩

section Products

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : GeometryConstants} (P : GeometryPair κ G)
    (e : SliceFrame G.slab)

/-- Two derivatives without coefficients. -/
theorem derivatives_norm (T : SlotProduct)
    (hs : ∀ m, (T.slot m).scalar ∈ ({.dP,.N} : Set ScalarSlot)) (hf : ∀ m, (T.slot m).fields = [])
    (hO : T.outside = []) : P.productNorm e T ≤
      ENNReal.ofReal (P.weight T * (κ.derivative Kg * P.spectral.Λ ^ (1:ℝ))) := by
  have hΛ := (ScalarPair.Λ_pos P.spectral).le
  have h₀ : 0 ≤ κ.slot Kg * (√P.spectral.Λ * P.W 0 (T.slot 0).rank) :=
    mul_nonneg P.slot_nonneg.1 (mul_nonneg (Real.sqrt_nonneg _) (P.W_nonneg _ _))
  have h₁ := P.productNorm_le T e 0
  rw [P.outside_nil T e hO] at h₁
  refine h₁.trans ((mul_le_mul' (P.slotCap_derivative 0 e _ (hs 0) (hf 0))
    (P.slotCap_derivative 1 e _ (hs 1) (hf 1))).trans ?_)
  rw [← ENNReal.ofReal_mul h₀]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_one]
  calc _ = κ.slot Kg ^ 2 * (P.weight T * (√P.spectral.Λ * √P.spectral.Λ)) := by
        rw [ScalarPair.weight]
        ring
    _ ≤ κ.derivative Kg * (P.weight T * P.spectral.Λ) := by
        rw [Real.mul_self_sqrt hΛ]
        exact mul_le_mul_of_nonneg_right P.derivative_constant.1
          (mul_nonneg (P.weight_nonneg T) hΛ)
    _ = _ := by ring

/-- The sizes of the products in the seven rows. -/
theorem mild_norm (i : Fin 7) {L : List Entry} (hL : ∀ l ∈ L, l ∈ coefficientEntries)
    (h : List.Forall₂ (· ∈ ·) L (mildClass i)) (n : Fin 2 → ℕ) :
    P.productNorm e (entrySlots hL (mildScalars i) n) ≤
      ENNReal.ofReal (P.weight (entrySlots hL (mildScalars i) n) *
        (κ.derivative Kg * P.spectral.Λ ^ mildPower i)) := by
  have hη := P.symbol.η_mem
  have hC : 0 ≤ κ.derivative Kg := (sq_nonneg _).trans P.derivative_constant.1
  have hΛ := (ScalarPair.Λ_pos P.spectral).le
  have h₁ (T : SlotProduct) (hs : (T.slot 1).scalar = .N) (hs' : (T.slot 0).scalar = .f)
      (hn : T.count = 1) (hC' : ∀ C ∈ (T.slot 1).fields, C = .tau)
      (hT : T.Only {.tau,.chi,.d} {.acc}) : P.productNorm e T ≤
        ENNReal.ofReal (P.weight T * (κ.derivative Kg * P.spectral.Λ ^ (1/2 : ℝ))) := by
    refine ((P.derivative_pair e T 1 (.inr hs) hs' hn fun C h₂ h₃ => ?_).1 hT).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · rw [hC' C h₂] at h₃
      simp at h₃
    · rw [Real.sqrt_eq_rpow]
      have h₃ : 0 ≤ κ.derivative Kg * (P.weight T * P.spectral.Λ ^ (1/2 : ℝ)) :=
        mul_nonneg hC (mul_nonneg (P.weight_nonneg T) (Real.rpow_nonneg hΛ _))
      nlinarith [mul_le_mul_of_nonneg_right (hη.2.trans (by norm_num : (1/64:ℝ) ≤ 1)) h₃]
  have h₂ (T : SlotProduct) (hs : (T.slot 1).scalar = .N) (hs' : (T.slot 0).scalar = .f)
      (hn : T.count = 1) (hC' : (T.slot 1).fields = [])
      (hT : T.Only {.zeta,.alpha} {.k}) : P.productNorm e T ≤
        ENNReal.ofReal (P.weight T * (κ.derivative Kg * P.spectral.Λ ^ (5/6 : ℝ))) := by
    refine ((P.derivative_pair e T 1 (.inr hs) hs' hn fun C h₂ h₃ => ?_).2 hT).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · rw [hC'] at h₂
      exact absurd h₂ List.not_mem_nil
    · have h₃ : 0 ≤ κ.derivative Kg * (P.weight T * P.spectral.Λ ^ (5/6 : ℝ)) :=
        mul_nonneg hC (mul_nonneg (P.weight_nonneg T) (Real.rpow_nonneg hΛ _))
      nlinarith [mul_le_mul_of_nonneg_right (hη.2.trans (by norm_num : (1/64:ℝ) ≤ 1)) h₃]
  fin_cases i
  · obtain rfl := List.forall₂_nil_right_iff.mp h
    refine derivatives_norm P e _ (fun m => ?_) (fun m => ?_) rfl
    · fin_cases m
      exacts [.inl rfl,.inr rfl]
    · fin_cases m <;> rfl
  · obtain rfl := List.forall₂_nil_right_iff.mp h
    refine derivatives_norm P e _ (fun m => ?_) (fun m => ?_) rfl
    · fin_cases m
      exacts [.inr rfl,.inr rfl]
    · fin_cases m <;> rfl
  all_goals
    obtain ⟨l,L',hl,hL',rfl⟩ := List.forall₂_cons_right_iff.mp h
    obtain rfl := List.forall₂_nil_right_iff.mp hL'
  · obtain ⟨I,rfl⟩ := hl
    exact h₁ _ rfl rfl rfl (fun C hC => List.mem_singleton.mp hC) ⟨fun m C hC => by
      fin_cases m
      · exact absurd hC List.not_mem_nil
      · exact .inl (List.mem_singleton.mp hC),fun O hO => absurd hO List.not_mem_nil⟩
  · obtain ⟨I,rfl⟩ := hl
    exact h₁ _ rfl rfl rfl (fun C hC => absurd hC List.not_mem_nil) ⟨fun m C hC => by
      fin_cases m
      · exact .inr (.inr (List.mem_singleton.mp hC))
      · exact absurd hC List.not_mem_nil,fun O hO => absurd hO List.not_mem_nil⟩
  · obtain ⟨I,rfl⟩ := hl
    exact h₁ _ rfl rfl rfl (fun C hC => absurd hC List.not_mem_nil) ⟨fun m C hC => by
      fin_cases m
      · exact .inr (.inl (List.mem_singleton.mp hC))
      · exact absurd hC List.not_mem_nil,fun O hO => absurd hO List.not_mem_nil⟩
  · rcases hl with ⟨I,rfl⟩ | ⟨I,rfl⟩
    · exact h₂ _ rfl rfl rfl rfl ⟨fun m C hC => by
        fin_cases m
        · exact .inl (List.mem_singleton.mp hC)
        · exact absurd hC List.not_mem_nil,fun O hO => absurd hO List.not_mem_nil⟩
    · exact h₂ _ rfl rfl rfl rfl ⟨fun m C hC => by
        fin_cases m
        · exact .inr (List.mem_singleton.mp hC)
        · exact absurd hC List.not_mem_nil,fun O hO => absurd hO List.not_mem_nil⟩
  · obtain ⟨I,rfl⟩ := hl
    exact h₂ _ rfl rfl rfl rfl ⟨fun m C hC => by fin_cases m <;> exact absurd hC List.not_mem_nil,
      fun O hO => List.mem_singleton.mp hO⟩

end Products

/-! ### The bounds of the rows -/

section Cost

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : PairConstants} (P : ScalarPair κ G)

/-- The bound `Λ^(-1/12) r⁻² + Λ^(-1/2) r⁻¹ + Λ⁻¹ + Λ^(-1/2) r⁻²` of the normal row, without the
factor `CE`. -/
def normalCost : ℝ :=
  P.spectral.Λ ^ (-1/12 : ℝ) * P.r ^ (-2:ℤ) + P.spectral.Λ ^ (-1/2 : ℝ) * P.r ^ (-1:ℤ) +
    P.spectral.Λ⁻¹ + P.spectral.Λ ^ (-1/2 : ℝ) * P.r ^ (-2:ℤ)

theorem cost_parts : 0 ≤ normalCost P ∧
    P.spectral.Λ ^ (-1/12 : ℝ) * P.r ^ (-2:ℤ) ≤ normalCost P ∧
    P.spectral.Λ ^ (-1/2 : ℝ) * P.r ^ (-1:ℤ) ≤ normalCost P ∧ P.spectral.Λ⁻¹ ≤ normalCost P ∧
    P.spectral.Λ ^ (-1/2 : ℝ) * P.r ^ (-2:ℤ) ≤ normalCost P := by
  have hΛ := ScalarPair.Λ_pos P.spectral
  have hr := zero_lt_one.trans_le P.one_le_r
  have h₁ : 0 ≤ P.spectral.Λ ^ (-1/12 : ℝ) * P.r ^ (-2:ℤ) := by positivity
  have h₂ : 0 ≤ P.spectral.Λ ^ (-1/2 : ℝ) * P.r ^ (-1:ℤ) := by positivity
  have h₃ : 0 ≤ P.spectral.Λ⁻¹ := by positivity
  have h₄ : 0 ≤ P.spectral.Λ ^ (-1/2 : ℝ) * P.r ^ (-2:ℤ) := by positivity
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rw [normalCost] <;> linarith

theorem mild_cost (i : Fin 7) :
    P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-mildDegree i) * P.spectral.Λ ^ mildPower i ≤
      normalCost P := by
  have hΛ := ScalarPair.one_le_Λ P.spectral
  have hr := zero_lt_one.trans_le P.one_le_r
  obtain ⟨-,-,h₂,h₃,h₄⟩ := cost_parts P
  have k₁ : P.spectral.Λ ^ (1/2 - 2 + ((2:ℤ) : ℝ) / 2 : ℝ) = P.spectral.Λ ^ (-1/2 : ℝ) := by
    norm_num
  have k₂ : P.spectral.Λ ^ (1 - 2 + ((1:ℤ) : ℝ) / 2 : ℝ) = P.spectral.Λ ^ (-1/2 : ℝ) := by
    norm_num
  have k₃ : P.spectral.Λ ^ (5/6 - 2 + ((1:ℤ) : ℝ) / 2 : ℝ) ≤ P.spectral.Λ ^ (-1/2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hΛ (by norm_num)
  have k₄ (a : ℝ) (ha : a ≤ 1) :
      P.spectral.Λ ^ (a - 2 + ((0:ℤ) : ℝ) / 2 : ℝ) * P.r ^ (-0:ℤ) ≤ P.spectral.Λ⁻¹ := by
    rw [neg_zero,zpow_zero,mul_one,← Real.rpow_neg_one]
    refine Real.rpow_le_rpow_of_exponent_le hΛ ?_
    push_cast
    linarith
  rw [P.degree_cost]
  fin_cases i
  · exact (congrArg (· * P.r ^ (-1:ℤ)) k₂).trans_le h₂
  · exact (k₄ 1 le_rfl).trans h₃
  · exact (congrArg (· * P.r ^ (-2:ℤ)) k₁).trans_le h₄
  · exact (congrArg (· * P.r ^ (-2:ℤ)) k₁).trans_le h₄
  · exact (congrArg (· * P.r ^ (-2:ℤ)) k₁).trans_le h₄
  · exact (mul_le_mul_of_nonneg_right k₃ (zpow_nonneg hr.le _)).trans h₂
  · exact (k₄ (5/6) (by norm_num)).trans h₃

end Cost

/-- The pairings of the seven rows. The constant is fixed before the slab and the cap pair. -/
theorem mild_rows (κ : GeometryConstants) (Kg : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {S : ℝ} {G : ChartedSlab S Kg} (P : GeometryPair κ G) (i : Fin 7),
      ‖P.pairing G.dV (bulkSymbol G.phase P.symbol.f P.symbol.f (mildIndex i))‖ ≤
        C * (P.E * normalCost P.toScalarPair) := by
  choose C hC h using fun i => expansion_pairing κ (mildClass_coefficient i) (s := mildScalars i)
    (mild_expansion i)
  refine ⟨(∑ i, C i) * |κ.derivative Kg|,mul_nonneg (Finset.sum_nonneg fun i _ => hC i)
    (abs_nonneg _),fun {S G} P i => ?_⟩
  have hΛ : 0 ≤ P.spectral.Λ ^ mildPower i := Real.rpow_nonneg (ScalarPair.Λ_pos _).le _
  have h₁ : C i ≤ ∑ i, C i := Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ i)
  have h₂ := (h i P P.frame (R := |κ.derivative Kg| * P.spectral.Λ ^ mildPower i)
    (mul_nonneg (abs_nonneg _) hΛ) (fun L hL hL' n =>
      (mild_norm P P.frame i hL hL' n).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) hΛ)
          (P.weight_nonneg _)))) (B := fun q θ θ' => normalRow G.phase (fun r => P.symbol.f r θ)
            (fun r => P.symbol.f r θ') q θ θ' (mildIndex i)) fun q hq θ hθ θ' hθ' => rfl).2
  refine h₂.trans ?_
  calc _ = C i * |κ.derivative Kg| * (P.E * (P.spectral.Λ ^ (-2:ℤ) *
        P.gap ^ (-mildDegree i) * P.spectral.Λ ^ mildPower i)) := by ring
    _ ≤ (∑ i, C i) * |κ.derivative Kg| * (P.E * normalCost P.toScalarPair) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (mild_cost P.toScalarPair i) P.E_nonneg)
            (mul_nonneg P.E_nonneg (mul_nonneg (mul_nonneg (zpow_nonneg (ScalarPair.Λ_pos _).le _)
              (zpow_nonneg P.gap_pos.le _)) hΛ))
              (mul_nonneg ((hC i).trans h₁) (abs_nonneg _))

end Curvature.Aggregation.CompactNormal
