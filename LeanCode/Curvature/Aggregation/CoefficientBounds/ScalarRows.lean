import Curvature.Aggregation.AngularSlots.DerivativePair
import Curvature.Aggregation.CoefficientBounds.EntrySlots
import Curvature.Aggregation.GeometricRows.Columns

/-!
# Terms with a derivative of a compact scalar

Lemma `st:fd144-1:scalar-rows`. The parts `τ/q`, `-Z/q²`, `2z/q` and `k(N',N')` of the canonical
coefficient have the inverse degrees `2, 2, 1, 0` and one coefficient each. The rows `(Nf)f'`,
`-s(Vf)f'/h`, `f(Uf')/h` have the degrees `0, 1, 1`, since `Vf = d_P f(V)` and `Uf' = d_P'f'(U)`.
The products of the caps are bounded by the lemma on pairs with one derivative. At the inverse
degree `d` the pairing costs `Λ^(a-2) θ₀^(-d) = Λ^(a-2+d/2) r^(-d)`, where `a = 1/2` for `τ, χ'`
and `a = 5/6` for `ζ', α', k`.
-/

open Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere)
open GeometricRows
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open TransportCap (SliceFrame)

/-! ### Powers of the frequency -/

/-- The cost of the inverse degree `d` at the size `Λ^a` of the products. -/
theorem ScalarPair.degree_cost {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : PairConstants}
    (P : ScalarPair κ G) (d : ℤ) (a : ℝ) :
    P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-d) * P.spectral.Λ ^ a =
      P.spectral.Λ ^ (a - 2 + d / 2 : ℝ) * P.r ^ (-d) := by
  have hΛ := ScalarPair.Λ_pos P.spectral
  have h₁ : √P.spectral.Λ ^ (-d) = P.spectral.Λ ^ (-(d / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_intCast,← Real.rpow_mul hΛ.le]
    congr 1
    push_cast
    ring
  have h₂ : P.spectral.Λ ^ (-2:ℤ) = P.spectral.Λ ^ (-2:ℝ) := by
    rw [← Real.rpow_intCast]
    norm_num
  rw [ScalarPair.r,mul_zpow,h₁,h₂,mul_right_comm,← Real.rpow_add hΛ,← mul_assoc,
    ← Real.rpow_add hΛ]
  congr 2
  ring

/-! ### The parts of the coefficient -/

/-- The coefficients in the parts `τ/q`, `-Z/q²`, `2z/q` and `k(N',N')`. -/
def partClass : Fin 4 → Set Entry :=
  ![fieldClass 0 .tau,fieldClass 1 .chi,fieldClass 1 .zeta ∪ fieldClass 1 .alpha,outsideClass .k]

/-- The inverse degrees of the parts. -/
def partDegree : Fin 4 → ℤ := ![2,2,1,0]

theorem part_expansion (i : Fin 4) : Ex [partClass i] (partDegree i) fun x =>
    part x.G.phase x.q x.θ x.θ' i := by
  fin_cases i
  · exact ((ex_q_inv.mul ex_tau).le (by norm_num [partDegree])).congr fun x =>
      (div_eq_mul_inv _ _).trans (mul_comm _ _)
  · have h := (form_chi 1).value vec_U vec_U
    refine (((ex_q_inv.mul ex_q_inv).mul h).neg.le (by norm_num [partDegree])).congr fun x => ?_
    change -(Canonical.Z x.G.phase x.q x.θ x.θ' / x.qv ^ 2) =
      -(x.qv⁻¹ * x.qv⁻¹ * Canonical.Z x.G.phase x.q x.θ x.θ')
    rw [div_eq_mul_inv,pow_two,mul_inv]
    ring
  · have h₁ := ((lin_zeta 1).value vec_U).mono (c' := [partClass 2]) (d' := -1)
      (.cons subset_union_left .nil) (by norm_num)
    have h₂ := ((vec_alpha 1).product (vec_U.proj 1)).mono (c' := [partClass 2]) (d' := -1)
      (.cons subset_union_right .nil) (by norm_num)
    refine ((ex_q_inv.mul ((h₁.add (h₂.smul (1/2))).smul 2)).le
      (by norm_num [partDegree])).congr fun x => ?_
    change 2 * Canonical.z x.G.phase x.q x.θ x.θ' / x.qv =
      x.qv⁻¹ * (2 * Canonical.z x.G.phase x.q x.θ x.θ')
    rw [div_eq_mul_inv]
    ring
  · exact ((form_k.value (vec_N 1) (vec_N 1)).le (by norm_num [partDegree])).congr fun x => rfl

/-! ### The derivatives of the scalars -/

/-- The scalars at the two angles in the rows `(Nf)f'`, `-s(Vf)f'/h` and `f(Uf')/h`. -/
def scalarSlots : Fin 3 → Fin 2 → ScalarSlot := ![![.N,.f],![.dP,.f],![.f,.dP]]

/-- The inverse degrees of these rows. -/
def scalarDegree : Fin 3 → ℤ := ![0,1,1]

theorem lin_screenD (m : Fin 2) : LinEx [scalarEntries m .dP] 0 fun x =>
    Canonical.screenD x.G.phase x.q (x.angle m) fun q => x.symbol.f q (x.angle m) := fun i =>
  (Expands.entry (Entry.scalar m .dP ![i]) (mem_range_self _)).congr fun _ => rfl

theorem ex_scalar (m : Fin 2) :
    Ex [scalarEntries m .f] 0 fun x => x.symbol.f x.q (x.angle m) :=
  (Expands.entry (Entry.scalar m .f ![]) (mem_range_self _)).congr fun _ => rfl

theorem ex_normalD (m : Fin 2) : Ex [scalarEntries m .N] 0 fun x =>
    x.G.normalD (x.angle m) (fun q => x.symbol.f q (x.angle m)) x.q :=
  (Expands.entry (Entry.scalar m .N ![]) (mem_range_self _)).congr fun _ => rfl

theorem scalarRow_expansion (j : Fin 3) :
    Ex [scalarEntries 0 (scalarSlots j 0),scalarEntries 1 (scalarSlots j 1)] (scalarDegree j)
      fun x => scalarRow x.G.phase x.q x.θ x.θ' (fun r => x.symbol.f r x.θ)
        (fun r => x.symbol.f r x.θ') j := by
  fin_cases j
  · exact ((ex_normalD 0).mul (ex_scalar 1)).congr fun x => rfl
  · have h := ((ex_s.mul ex_h_inv).mul ((lin_screenD 0).value vec_V)).mul (ex_scalar 1)
    refine (h.neg.le (by norm_num [scalarDegree])).congr fun x => ?_
    have h₁ : Canonical.screenD x.G.phase x.q x.θ (fun q => x.symbol.f q x.θ) x.Vv =
        diff (E := Space) (Time.Domain.closedInterval x.G.pos) (fun q => x.symbol.f q x.θ) x.q
          (0,x.Vv) :=
      congrArg (fun v => diff (E := Space) (Time.Domain.closedInterval x.G.pos)
        (fun q => x.symbol.f q x.θ) x.q (0,v))
          (Canonical.angle_projections x.G.phase x.mem (mem_univ x.θ) (mem_univ x.θ')).2.1
    change -(x.sv * diff (E := Space) (Time.Domain.closedInterval x.G.pos)
      (fun q => x.symbol.f q x.θ) x.q (0,x.Vv) * x.symbol.f x.q x.θ' / x.hv) =
        -(x.sv * x.hv⁻¹ * Canonical.screenD x.G.phase x.q x.θ (fun q => x.symbol.f q x.θ) x.Vv *
          x.symbol.f x.q x.θ')
    rw [h₁,div_eq_mul_inv]
    ring
  · have h := (ex_scalar 0).mul (ex_h_inv.mul ((lin_screenD 1).value vec_U))
    refine (h.le (by norm_num [scalarDegree])).congr fun x => ?_
    have h₁ : Canonical.screenD x.G.phase x.q x.θ' (fun q => x.symbol.f q x.θ') x.Uv =
        diff (E := Space) (Time.Domain.closedInterval x.G.pos) (fun q => x.symbol.f q x.θ') x.q
          (0,x.Uv) :=
      congrArg (fun v => diff (E := Space) (Time.Domain.closedInterval x.G.pos)
        (fun q => x.symbol.f q x.θ') x.q (0,v))
          (Canonical.angle_projections x.G.phase x.mem (mem_univ x.θ) (mem_univ x.θ')).2.2.1
    change x.symbol.f x.q x.θ * diff (E := Space) (Time.Domain.closedInterval x.G.pos)
      (fun q => x.symbol.f q x.θ') x.q (0,x.Uv) / x.hv = x.symbol.f x.q x.θ *
        (x.hv⁻¹ * Canonical.screenD x.G.phase x.q x.θ' (fun q => x.symbol.f q x.θ') x.Uv)
    rw [h₁,div_eq_mul_inv]
    ring

/-! ### The products of the caps -/

theorem partClass_coefficient (i : Fin 4) : partClass i ⊆ coefficientEntries := by
  intro l hl
  fin_cases i
  · obtain ⟨I,rfl⟩ := hl
    exact .inl ⟨0,.tau,I,by simp [attachedFields],rfl⟩
  · obtain ⟨I,rfl⟩ := hl
    exact .inl ⟨1,.chi,I,by simp [attachedFields],rfl⟩
  · rcases hl with ⟨I,rfl⟩ | ⟨I,rfl⟩
    · exact .inl ⟨1,.zeta,I,by simp [attachedFields],rfl⟩
    · exact .inl ⟨1,.alpha,I,by simp [attachedFields],rfl⟩
  · obtain ⟨I,rfl⟩ := hl
    exact .inr ⟨.k,I,rfl⟩

/-- The exponent of `Λ` in the bounds of the products. -/
def partPower : Fin 4 → ℝ := ![1/2,1/2,5/6,5/6]

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : GeometryConstants}

/-- One coefficient and one derivative of a scalar. -/
theorem GeometryPair.part_norm (P : GeometryPair κ G) (e : SliceFrame G.slab) (i : Fin 4)
    (j : Fin 3) {L : List Entry} (hL : ∀ l ∈ L, l ∈ coefficientEntries)
    (h : List.Forall₂ (· ∈ ·) L [partClass i]) (n : Fin 2 → ℕ) :
    P.productNorm e (entrySlots hL (scalarSlots j) n) ≤
      ENNReal.ofReal (P.weight (entrySlots hL (scalarSlots j) n) *
        (κ.derivative Kg * (P.symbol.η * P.spectral.Λ ^ partPower i))) := by
  obtain ⟨l,L',hl,hL',rfl⟩ := List.forall₂_cons_right_iff.mp h
  obtain rfl := List.forall₂_nil_right_iff.mp hL'
  let T := entrySlots hL (scalarSlots j) n
  have hm : ∃ m : Fin 2, (T.slot m).scalar ∈ ({.dP,.N} : Set ScalarSlot) ∧
      (T.slot m.rev).scalar = .f ∧ ∀ C ∈ (T.slot m).fields,
        C ∈ ({.chi,.d} : Set CapField) → (T.slot m).scalar = .dP := by
    fin_cases j
    · refine ⟨0,.inr rfl,rfl,fun C hC hC' => ?_⟩
      fin_cases i
      · obtain ⟨I,rfl⟩ := hl
        rw [show C = .tau from List.mem_singleton.mp hC] at hC'
        simp at hC'
      · obtain ⟨I,rfl⟩ := hl
        exact absurd hC List.not_mem_nil
      · rcases hl with ⟨I,rfl⟩ | ⟨I,rfl⟩ <;> exact absurd hC List.not_mem_nil
      · obtain ⟨I,rfl⟩ := hl
        exact absurd hC List.not_mem_nil
    · exact ⟨0,.inl rfl,rfl,fun _ _ _ => rfl⟩
    · exact ⟨1,.inl rfl,rfl,fun _ _ _ => rfl⟩
  obtain ⟨m,hs,hs',hC⟩ := hm
  have hn : T.count = 1 := by
    fin_cases i
    · obtain ⟨I,rfl⟩ := hl
      rfl
    · obtain ⟨I,rfl⟩ := hl
      rfl
    · rcases hl with ⟨I,rfl⟩ | ⟨I,rfl⟩ <;> rfl
    · obtain ⟨I,rfl⟩ := hl
      rfl
  have key := P.derivative_pair e T m hs hs' hn hC
  have h₁ (hT : T.Only {.tau,.chi,.d} {.acc}) : P.productNorm e T ≤ ENNReal.ofReal
      (P.weight T * (κ.derivative Kg * (P.symbol.η * P.spectral.Λ ^ (1/2 : ℝ)))) := by
    refine (key.1 hT).trans_eq (congrArg _ ?_)
    rw [Real.sqrt_eq_rpow]
    ring
  have h₂ (hT : T.Only {.zeta,.alpha} {.k}) : P.productNorm e T ≤ ENNReal.ofReal
      (P.weight T * (κ.derivative Kg * (P.symbol.η * P.spectral.Λ ^ (5/6 : ℝ)))) :=
    (key.2 hT).trans_eq (congrArg _ (by ring))
  fin_cases i
  · obtain ⟨I,rfl⟩ := hl
    exact h₁ ⟨fun m C hC => by
      fin_cases m
      · exact .inl (List.mem_singleton.mp hC)
      · exact absurd hC List.not_mem_nil,fun O hO => absurd hO List.not_mem_nil⟩
  · obtain ⟨I,rfl⟩ := hl
    exact h₁ ⟨fun m C hC => by
      fin_cases m
      · exact absurd hC List.not_mem_nil
      · exact .inr (.inl (List.mem_singleton.mp hC)),fun O hO => absurd hO List.not_mem_nil⟩
  · rcases hl with ⟨I,rfl⟩ | ⟨I,rfl⟩
    · exact h₂ ⟨fun m C hC => by
        fin_cases m
        · exact absurd hC List.not_mem_nil
        · exact .inl (List.mem_singleton.mp hC),fun O hO => absurd hO List.not_mem_nil⟩
    · exact h₂ ⟨fun m C hC => by
        fin_cases m
        · exact absurd hC List.not_mem_nil
        · exact .inr (List.mem_singleton.mp hC),fun O hO => absurd hO List.not_mem_nil⟩
  · obtain ⟨I,rfl⟩ := hl
    exact h₂ ⟨fun m C hC => by fin_cases m <;> exact absurd hC List.not_mem_nil,
      fun O hO => List.mem_singleton.mp hO⟩

/-! ### The bounds of the rows -/

/-- The bounds of the rows with one of the four parts, without the factor `CE`. -/
def ScalarPair.partCost {κ : PairConstants} (P : ScalarPair κ G) : Fin 4 → ℝ :=
  ![P.spectral.Λ ^ (-1/2 : ℝ) * P.r ^ (-2:ℤ) + P.r ^ (-3:ℤ),
    P.spectral.Λ ^ (-1/2 : ℝ) * P.r ^ (-2:ℤ) + P.r ^ (-3:ℤ),
    P.spectral.Λ ^ (-1/6 : ℝ) * P.r ^ (-2:ℤ),P.spectral.Λ ^ (-2/3 : ℝ) * P.r ^ (-1:ℤ)]

/-- The inverse degrees of the products. For `2z/q` and `k(N',N')` the row with `Nf` is estimated
with the degree of the two other rows. -/
def productDegree : Fin 4 → Fin 3 → ℤ := ![![2,3,3],![2,3,3],![2,2,2],![1,1,1]]

theorem ScalarPair.part_cost {κ : PairConstants} (P : ScalarPair κ G) (i : Fin 4) (j : Fin 3) :
    P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-productDegree i j) * P.spectral.Λ ^ partPower i ≤
      P.partCost i := by
  have hΛ := ScalarPair.Λ_pos P.spectral
  have hr := zero_lt_one.trans_le P.one_le_r
  have h₁ : 0 ≤ P.spectral.Λ ^ (-1/2 : ℝ) * P.r ^ (-2:ℤ) := by positivity
  have h₂ : 0 ≤ P.r ^ (-3:ℤ) := by positivity
  have h₃ : P.spectral.Λ ^ (1/2 - 2 + ((3:ℤ) : ℝ) / 2 : ℝ) = 1 := by
    rw [show (1/2 - 2 + ((3:ℤ) : ℝ) / 2 : ℝ) = 0 by norm_num,Real.rpow_zero]
  have h₄ : P.spectral.Λ ^ (1/2 - 2 + ((2:ℤ) : ℝ) / 2 : ℝ) = P.spectral.Λ ^ (-1/2 : ℝ) := by
    norm_num
  have h₅ : P.spectral.Λ ^ (5/6 - 2 + ((2:ℤ) : ℝ) / 2 : ℝ) = P.spectral.Λ ^ (-1/6 : ℝ) := by
    norm_num
  have h₆ : P.spectral.Λ ^ (5/6 - 2 + ((1:ℤ) : ℝ) / 2 : ℝ) = P.spectral.Λ ^ (-2/3 : ℝ) := by
    norm_num
  have k₂ : P.spectral.Λ ^ (1/2 - 2 + ((2:ℤ) : ℝ) / 2 : ℝ) * P.r ^ (-2:ℤ) ≤
      P.spectral.Λ ^ (-1/2 : ℝ) * P.r ^ (-2:ℤ) + P.r ^ (-3:ℤ) := by
    rw [h₄]
    exact le_add_of_nonneg_right h₂
  have k₃ : P.spectral.Λ ^ (1/2 - 2 + ((3:ℤ) : ℝ) / 2 : ℝ) * P.r ^ (-3:ℤ) ≤
      P.spectral.Λ ^ (-1/2 : ℝ) * P.r ^ (-2:ℤ) + P.r ^ (-3:ℤ) := by
    rw [h₃,one_mul]
    exact le_add_of_nonneg_left h₁
  rw [P.degree_cost]
  fin_cases i
  · fin_cases j
    exacts [k₂,k₃,k₃]
  · fin_cases j
    exacts [k₂,k₃,k₃]
  · fin_cases j
    all_goals exact (congrArg (· * P.r ^ (-2:ℤ)) h₅).le
  · fin_cases j
    all_goals exact (congrArg (· * P.r ^ (-1:ℤ)) h₆).le

/-- **Lemma `st:fd144-1:scalar-rows`.** The pairings of the products of the four parts
`τ/q, -Z/q², 2z/q, k(N',N')` of the canonical coefficient with the three rows
`(Nf)f', -s(Vf)f'/h, f(Uf')/h`, divided by `λλ'`. The constant is fixed before the slab and the cap
pair. -/
theorem scalar_rows (κ : GeometryConstants) (Kg : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {S : ℝ} {G : ChartedSlab S Kg} (P : GeometryPair κ G) (i : Fin 4) (j : Fin 3),
      ‖P.pairing G.dV (scalarSymbol G.phase P.symbol.f P.symbol.f i j)‖ ≤
        C * P.E * P.partCost i := by
  have h₁ (i : Fin 4) (j : Fin 3) := expansion_pairing κ (c := [partClass i])
    (fun A hA => by rw [List.mem_singleton.mp hA]; exact partClass_coefficient i)
    (s := scalarSlots j) (d := productDegree i j)
    (((part_expansion i).mul (scalarRow_expansion j)).le (by
      fin_cases i <;> fin_cases j <;> norm_num [partDegree,scalarDegree,productDegree]))
  choose C hC h using h₁
  refine ⟨(∑ i, ∑ j, C i j) * |κ.derivative Kg|,mul_nonneg
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC i j) (abs_nonneg _),
    fun {S G} P i j => ?_⟩
  have hη := P.symbol.η_mem
  have hΛ : 0 ≤ P.spectral.Λ ^ partPower i := Real.rpow_nonneg (ScalarPair.Λ_pos _).le _
  have hE := P.E_nonneg
  have h₂ : C i j ≤ ∑ i, ∑ j, C i j :=
    (Finset.single_le_sum (f := C i) (fun j _ => hC i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, C i j)
        (fun i _ => Finset.sum_nonneg fun j _ => hC i j) (Finset.mem_univ i))
  have h₃ := (h i j P P.frame (R := |κ.derivative Kg| * (P.symbol.η * P.spectral.Λ ^ partPower i))
    (mul_nonneg (abs_nonneg _) (mul_nonneg hη.1.le hΛ)) (fun L hL hL' n =>
      (P.part_norm P.frame i j hL hL' n).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _)
          (mul_nonneg hη.1.le hΛ)) (P.weight_nonneg _)))) (B := fun q θ θ' =>
            part G.phase q θ θ' i * scalarRow G.phase q θ θ' (fun r => P.symbol.f r θ)
              (fun r => P.symbol.f r θ') j) fun q hq θ hθ θ' hθ' => rfl).2
  have h₄ := P.toScalarPair.part_cost i j
  have h₅ : 0 ≤ P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-productDegree i j) *
      P.spectral.Λ ^ partPower i := mul_nonneg (mul_nonneg (zpow_nonneg (ScalarPair.Λ_pos _).le _)
        (zpow_nonneg P.gap_pos.le _)) hΛ
  refine h₃.trans ?_
  calc _ = C i j * |κ.derivative Kg| * P.E * (P.symbol.η * (P.spectral.Λ ^ (-2:ℤ) *
        P.gap ^ (-productDegree i j) * P.spectral.Λ ^ partPower i)) := by ring
    _ ≤ (∑ i, ∑ j, C i j) * |κ.derivative Kg| * P.E * (1 * P.partCost i) := by
        have h₆ := mul_le_mul (hη.2.trans (by norm_num)) h₄ h₅ zero_le_one
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂
          (abs_nonneg _)) hE) h₆ (mul_nonneg hη.1.le h₅)
            (mul_nonneg (mul_nonneg ((hC i j).trans h₂) (abs_nonneg _)) hE)
    _ = _ := by rw [one_mul]

end Curvature.Aggregation.CapInputs
