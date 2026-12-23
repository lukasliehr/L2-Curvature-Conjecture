import Curvature.Aggregation.CoefficientBounds.ScalarRows

/-!
# Products of two undifferentiated coefficients

For Lemma `st:fd144-1:geometry-rows`. A function of the point has a finite expansion with the
entries of two undifferentiated coefficients from `τ, χ, ζ, α, k, 𝔞` and the inverse degree
`d ≤ 3`, or with two coefficients from `τ, χ` and the inverse degree `d ≤ 4`. It is multiplied by
`ff'/(λλ')`. Then its pairing converges absolutely and is at most `CEr⁻³`, because the two caps are
bounded by the lemma on the sharp pair and `Λ⁻²θ₀⁻⁴(1+r) = (1+r)r⁻⁴ ≤ 2r⁻³`, `Λ⁻²θ₀⁻³√Λ = r⁻³`.
These bounds are closed under finite sums.
-/

open Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere)
open GeometricRows
open Optical
open Optical.NormalData (Event)
open TransportCap (SliceFrame)

/-! ### Classes of entries -/

/-- The entries of the coefficients in `A` at the two angles and of the outside coefficients in
`B`. -/
def pairEntries (A : Set CapField) (B : Set OutsideField) : Set Entry :=
  {l | (∃ m C I, C ∈ A ∧ l = .field m C I) ∨ ∃ O I, O ∈ B ∧ l = .outside O I}

/-- The entries of `τ, χ` at the two angles. -/
abbrev smoothEntries : Set Entry := pairEntries {.tau,.chi} ∅

/-- The entries of the undifferentiated coefficients in the quadratic rows. -/
abbrev quadraticEntries : Set Entry := pairEntries {.tau,.chi,.zeta,.alpha} univ

section Classes

variable {A : Set CapField} {B : Set OutsideField}

theorem pairEntries_coefficient (hA : A ⊆ attachedFields) :
    pairEntries A B ⊆ coefficientEntries := by
  rintro l (⟨m,C,I,hC,rfl⟩ | ⟨O,I,-,rfl⟩)
  · exact .inl ⟨m,C,I,hA hC,rfl⟩
  · exact .inr ⟨O,I,rfl⟩

theorem fieldClass_pair (m : Fin 2) {C : CapField} (hC : C ∈ A) :
    fieldClass m C ⊆ pairEntries A B := by
  rintro l ⟨I,rfl⟩
  exact .inl ⟨m,C,I,hC,rfl⟩

theorem outsideClass_pair {O : OutsideField} (hO : O ∈ B) : outsideClass O ⊆ pairEntries A B := by
  rintro l ⟨I,rfl⟩
  exact .inr ⟨O,I,hO,rfl⟩

variable {L : List Entry}

/-- The number of coefficients in the product of a list of entries. -/
theorem entrySlots_count (hL : ∀ l ∈ L, l ∈ coefficientEntries) (s : Fin 2 → ScalarSlot)
    (n : Fin 2 → ℕ) : (entrySlots hL s n).count = L.length := by
  change (entryFields 0 L).length + (entryFields 1 L).length + (entryOutside L).length = L.length
  clear s n
  induction L with
  | nil => rfl
  | cons l L ih =>
    have h := ih fun l' hl' => hL l' (List.mem_cons_of_mem _ hl')
    rcases hL l List.mem_cons_self with ⟨m,C,I,-,rfl⟩ | ⟨O,I,rfl⟩
    · fin_cases m <;> simp [entryFields,entryOutside] <;> omega
    · simp only [entryFields,entryOutside,List.length_cons]
      omega

theorem entryFields_only (h : ∀ l ∈ L, l ∈ pairEntries A B) (m : Fin 2) :
    ∀ C ∈ entryFields m L, C ∈ A := by
  induction L with
  | nil => exact fun C h => absurd h List.not_mem_nil
  | cons l L ih =>
    have h₁ := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    rcases h l List.mem_cons_self with ⟨m',C',I,hC,rfl⟩ | ⟨O,I,-,rfl⟩
    · intro C hC'
      rw [entryFields] at hC'
      split_ifs at hC' with hm
      · rcases List.mem_cons.mp hC' with rfl | h'
        · exact hC
        · exact h₁ C h'
      · exact h₁ C hC'
    · exact h₁

theorem entryOutside_only (h : ∀ l ∈ L, l ∈ pairEntries A B) : ∀ O ∈ entryOutside L, O ∈ B := by
  induction L with
  | nil => exact fun C h => absurd h List.not_mem_nil
  | cons l L ih =>
    have h₁ := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    rcases h l List.mem_cons_self with ⟨m',C',I,-,rfl⟩ | ⟨O,I,hO,rfl⟩
    · exact h₁
    · intro O' hO'
      rcases List.mem_cons.mp hO' with rfl | h'
      · exact hO
      · exact h₁ O' h'

theorem entrySlots_only (hL : ∀ l ∈ L, l ∈ coefficientEntries) (s : Fin 2 → ScalarSlot)
    (n : Fin 2 → ℕ) (h : ∀ l ∈ L, l ∈ pairEntries A B) : (entrySlots hL s n).Only A B :=
  ⟨entryFields_only h,entryOutside_only h⟩

end Classes

/-! ### The products of the caps -/

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : GeometryConstants}

namespace GeometryPair

/-- `1 + r ≤ 3√Λ`. -/
theorem r_scale (P : GeometryPair κ G) : 1 + P.r ≤ 3 * √P.spectral.Λ := by
  have h₁ := P.r_le.2
  have h₂ : 1 ≤ √P.spectral.Λ := Real.one_le_sqrt.mpr (ScalarPair.one_le_Λ _)
  linarith

/-- The products of the caps with two coefficients. -/
theorem two_norm (P : GeometryPair κ G) (e : SliceFrame G.slab) {L : List Entry}
    (hL : ∀ l ∈ L, l ∈ coefficientEntries) (h₂ : L.length = 2)
    (h : ∀ l ∈ L, l ∈ quadraticEntries) (n : Fin 2 → ℕ) :
    ((∀ l ∈ L, l ∈ smoothEntries) → P.productNorm e (entrySlots hL (fun _ => .f) n) ≤
      ENNReal.ofReal (P.weight (entrySlots hL (fun _ => .f) n) *
        (|κ.pair Kg| * (P.symbol.η ^ 2 * (1 + P.r))))) ∧
    P.productNorm e (entrySlots hL (fun _ => .f) n) ≤
      ENNReal.ofReal (P.weight (entrySlots hL (fun _ => .f) n) *
        (|κ.pair Kg| * (P.symbol.η ^ 2 * (3 * √P.spectral.Λ)))) := by
  let T := entrySlots hL (fun _ => .f) n
  obtain ⟨a,b⟩ := P.sharp_pair e T (fun _ => rfl) ((entrySlots_count hL _ n).trans h₂)
    (entrySlots_only hL _ n h)
  have hw := P.weight_nonneg T
  have hκ := le_abs_self (κ.pair Kg)
  have hκ' := abs_nonneg (κ.pair Kg)
  have hr := zero_le_one.trans P.one_le_r
  have hs := Real.sqrt_nonneg P.spectral.Λ
  have h₃ {x : ℝ} {y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      ENNReal.ofReal (κ.pair Kg * (P.symbol.η ^ 2 * P.weight T * x)) ≤
        ENNReal.ofReal (P.weight T * (|κ.pair Kg| * (P.symbol.η ^ 2 * y))) := by
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ |κ.pair Kg| * (P.symbol.η ^ 2 * P.weight T * y) := by gcongr
      _ = _ := by ring
  refine ⟨fun h' => (a (entrySlots_only hL _ n h')).trans (h₃ (by linarith) le_rfl),?_⟩
  by_cases h' : T.Only {.tau,.chi} ∅
  · exact (a h').trans (h₃ (by linarith) P.r_scale)
  · exact (b h').trans (h₃ hs (by linarith))

/-! ### Bounds of the summands -/

variable (P : GeometryPair κ G)

open Classical in
/-- `ff'` times a function of the point, on the closed slab and the two closed caps, and zero
elsewhere. -/
def capValue (e : SliceFrame G.slab) (f : PairPoint → ℝ) (q : Event) (θ θ' : Sphere) : ℝ :=
  if h : q.1 ∈ Icc 0 S ∧ θ ∈ P.B 0 ∧ θ' ∈ P.B 1 then
    P.symbol.f q θ * P.symbol.f q θ' * f (P.point e h.1 h.2.1 h.2.2) else 0

theorem capValue_eq (e : SliceFrame G.slab) (f : PairPoint → ℝ) {q : Event} (hq : q.1 ∈ Icc 0 S)
    {θ θ' : Sphere} (hθ : θ ∈ P.B 0) (hθ' : θ' ∈ P.B 1) :
    P.capValue e f q θ θ' = P.symbol.f q θ * P.symbol.f q θ' * f (P.point e hq hθ hθ') :=
  dif_pos (⟨hq,hθ,hθ'⟩ : q.1 ∈ Icc 0 S ∧ θ ∈ P.B 0 ∧ θ' ∈ P.B 1)

/-- The symbol `ff'/(λλ')` times a function of the point. -/
def summand (e : SliceFrame G.slab) (f : PairPoint → ℝ) : Event → Space × Space → ℂ :=
  rowSymbol (P.capValue e f)

/-- In every Borel frame of the slices the pairing of `ff'/(λλ')` times a function of the point
converges absolutely and is at most `CEr⁻³`. -/
def RowBound (C : ℝ) (f : PairPoint → ℝ) : Prop := ∀ e : SliceFrame G.slab,
  Integrable (fun p : Event × (Space × Space) =>
    pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 * P.summand e f p.1 p.2) (G.dV.prod volume) ∧
  ‖P.pairing G.dV (P.summand e f)‖ ≤ C * P.E * P.r ^ (-3:ℤ)

theorem size_nonneg : 0 ≤ P.E * P.r ^ (-3:ℤ) :=
  mul_nonneg P.E_nonneg (zpow_nonneg (zero_le_one.trans P.one_le_r) _)

variable {P} {C C' : ℝ} {f g : PairPoint → ℝ}

theorem RowBound.mono (h : P.RowBound C f) (hC : C ≤ C') : P.RowBound C' f := fun e =>
  ⟨(h e).1,(h e).2.trans (by
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_right hC P.size_nonneg)⟩

theorem RowBound.zero : P.RowBound 0 fun _ => 0 := fun e => by
  have h (q : Event) (z : Space × Space) : P.summand e (fun _ => 0) q z = 0 := by
    rw [summand,rowSymbol,capValue]
    split_ifs
    · rw [mul_zero,zero_div,Complex.ofReal_zero]
    · rw [zero_div,Complex.ofReal_zero]
  constructor
  · refine (integrable_zero _ _ _).congr (.of_forall fun p => ?_)
    change (0:ℂ) = _ * _
    rw [h,mul_zero]
  · have h₁ : P.pairing G.dV (P.summand e fun _ => 0) = 0 := by
      refine integral_eq_zero_of_ae (.of_forall fun q => integral_eq_zero_of_ae
        (.of_forall fun z => ?_))
      change _ * (_ * P.summand e (fun _ => 0) q z) = 0
      rw [h,mul_zero,mul_zero]
    rw [h₁,norm_zero,zero_mul,zero_mul]

theorem RowBound.add (hf : P.RowBound C f) (hg : P.RowBound C' g) :
    P.RowBound (C + C') fun x => f x + g x := fun e => by
  haveI := G.physical_measures.1
  obtain ⟨f₁,f₂⟩ := hf e
  obtain ⟨g₁,g₂⟩ := hg e
  have h (q : Event) (z : Space × Space) : P.summand e (fun x => f x + g x) q z =
      P.summand e f q z + P.summand e g q z := by
    simp only [summand,rowSymbol,capValue]
    rw [← Complex.ofReal_add,← add_div]
    refine congrArg (fun r : ℝ => ((r / (‖z.1‖ * ‖z.2‖) : ℝ) : ℂ)) ?_
    split_ifs with h
    · ring
    · rw [add_zero]
  have h₂ : P.pairing G.dV (P.summand e fun x => f x + g x) =
      P.pairing G.dV (P.summand e f) + P.pairing G.dV (P.summand e g) :=
    (congrArg (P.pairing G.dV) (funext fun q => funext fun z => h q z)).trans
      (pairing_add G.dV_mem f₁ g₁)
  refine ⟨(f₁.add g₁).congr (.of_forall fun p =>
    (mul_add _ _ _).symm.trans (congrArg _ (h p.1 p.2).symm)),?_⟩
  rw [h₂,add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add f₂ g₂)

theorem RowBound.sum {ι : Type*} (I : Finset ι) {c : ι → ℝ} {F : ι → PairPoint → ℝ}
    (h : ∀ i ∈ I, P.RowBound (c i) (F i)) :
    P.RowBound (∑ i ∈ I, c i) fun x => ∑ i ∈ I, F i x := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact RowBound.zero
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i I)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end GeometryPair

/-! ### The bound for two coefficients -/

/-- `Λ⁻²θ₀⁻³√Λ = r⁻³` and `Λ⁻²θ₀⁻⁴(1+r) ≤ 2r⁻³`. -/
theorem ScalarPair.pair_cost {κ : PairConstants} (P : ScalarPair κ G) :
    P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-3:ℤ) * √P.spectral.Λ = P.r ^ (-3:ℤ) ∧
      P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-4:ℤ) * (1 + P.r) ≤ 2 * P.r ^ (-3:ℤ) := by
  have hr := P.one_le_r
  have h₃ := P.degree_cost 3 (1/2)
  have h₄ := P.degree_cost 4 0
  rw [show (1/2 - 2 + ((3:ℤ) : ℝ) / 2 : ℝ) = 0 by norm_num,Real.rpow_zero,one_mul,
    ← Real.sqrt_eq_rpow] at h₃
  rw [show (0 - 2 + ((4:ℤ) : ℝ) / 2 : ℝ) = 0 by norm_num,Real.rpow_zero,one_mul,mul_one] at h₄
  refine ⟨h₃,?_⟩
  have h₅ : P.r ^ (-4:ℤ) ≤ P.r ^ (-3:ℤ) := zpow_le_zpow_right₀ hr (by norm_num)
  have h₆ : P.r ^ (-4:ℤ) * P.r = P.r ^ (-3:ℤ) := by
    rw [← zpow_add_one₀ (zero_lt_one.trans_le hr).ne']
    norm_num
  rw [h₄,mul_add,mul_one,h₆]
  linarith

/-- A function with a finite expansion in two undifferentiated coefficients, of the inverse degree
at most three, or at most four if both coefficients belong to `τ, χ`. The constant is fixed before
the slab and the cap pair. -/
theorem expansion_bound (κ : GeometryConstants) (Kg : ℝ) {A B : Set Entry}
    (hA : A ⊆ quadraticEntries) (hB : B ⊆ quadraticEntries) {d : ℤ}
    (hd : d ≤ 3 ∨ d ≤ 4 ∧ A ⊆ smoothEntries ∧ B ⊆ smoothEntries) {f : PairPoint → ℝ}
    (hf : Ex [A,B] d f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ} {G : ChartedSlab S Kg} (P : GeometryPair κ G),
      P.RowBound C f := by
  have hA₀ : ({.tau,.chi,.zeta,.alpha} : Set CapField) ⊆ attachedFields := by
    rintro C (rfl | rfl | rfl | rfl) <;> simp [attachedFields]
  have hc : ∀ D ∈ [A,B], D ⊆ coefficientEntries := by
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD
    · exact hA.trans (pairEntries_coefficient hA₀)
    · rw [List.mem_singleton.mp hD]
      exact hB.trans (pairEntries_coefficient hA₀)
  have hl {A' : Set Entry} {L : List Entry} (h : List.Forall₂ (· ∈ ·) L [A,B]) (hA' : A ⊆ A')
      (hB' : B ⊆ A') : ∀ l ∈ L, l ∈ A' := by
    obtain ⟨a,L₁,ha,h₁,rfl⟩ := List.forall₂_cons_right_iff.mp h
    obtain ⟨b,L₂,hb,h₂,rfl⟩ := List.forall₂_cons_right_iff.mp h₁
    rw [List.forall₂_nil_right_iff.mp h₂]
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact hA' ha
    · rw [List.mem_singleton.mp hl]
      exact hB' hb
  have key (d' : ℤ) (h : d ≤ d') := expansion_pairing κ (c := [A,B]) hc (s := fun _ => .f) (d := d')
    (f := fun x => f x * (x.symbol.f x.q (x.angle 0) * x.symbol.f x.q (x.angle 1)))
      ((hf.mul ((ex_scalar 0).mul (ex_scalar 1))).le (by linarith))
  have hv {S : ℝ} {G : ChartedSlab S Kg} (P : GeometryPair κ G) (e : SliceFrame G.slab) (q : Event)
      (hq : q.1 ∈ Icc 0 S) (θ : Sphere) (hθ : θ ∈ P.B 0) (θ' : Sphere) (hθ' : θ' ∈ P.B 1) :
      P.capValue e f q θ θ' = f (P.point e hq hθ hθ') *
        ((P.point e hq hθ hθ').symbol.f (P.point e hq hθ hθ').q ((P.point e hq hθ hθ').angle 0) *
          (P.point e hq hθ hθ').symbol.f (P.point e hq hθ hθ').q
            ((P.point e hq hθ hθ').angle 1)) :=
    (P.capValue_eq e f hq hθ hθ').trans (mul_comm _ _)
  rcases hd with hd | ⟨hd,hA',hB'⟩
  · obtain ⟨C,hC,h⟩ := key 3 hd
    refine ⟨C * (3 * |κ.pair Kg|),by positivity,fun {S G} P e => ?_⟩
    have hη := P.symbol.η_mem
    have hE := P.E_nonneg
    have hr := zpow_nonneg (zero_le_one.trans P.one_le_r) (-3:ℤ)
    have h₁ := h P e (R := |κ.pair Kg| * (P.symbol.η ^ 2 * (3 * √P.spectral.Λ))) (by positivity)
      (fun L hL hL' n => (P.two_norm e hL hL'.length_eq (hl hL' hA hB) n).2)
        (B := P.capValue e f) (hv P e)
    refine ⟨h₁.1,h₁.2.trans ?_⟩
    have h₂ : P.symbol.η ^ 2 ≤ 1 := pow_le_one₀ hη.1.le (hη.2.trans (by norm_num))
    calc _ = C * (3 * |κ.pair Kg|) * P.E * (P.symbol.η ^ 2 *
          (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-3:ℤ) * √P.spectral.Λ)) := by ring
      _ = C * (3 * |κ.pair Kg|) * P.E * (P.symbol.η ^ 2 * P.r ^ (-3:ℤ)) := by
          rw [P.toScalarPair.pair_cost.1]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hr h₂) (by positivity)
  · obtain ⟨C,hC,h⟩ := key 4 hd
    refine ⟨C * (2 * |κ.pair Kg|),by positivity,fun {S G} P e => ?_⟩
    have hη := P.symbol.η_mem
    have hE := P.E_nonneg
    have hr₁ := zero_le_one.trans P.one_le_r
    have hr := zpow_nonneg hr₁ (-3:ℤ)
    have h₁ := h P e (R := |κ.pair Kg| * (P.symbol.η ^ 2 * (1 + P.r))) (by positivity)
      (fun L hL hL' n => (P.two_norm e hL hL'.length_eq (hl hL' hA hB) n).1 (hl hL' hA' hB'))
        (B := P.capValue e f) (hv P e)
    refine ⟨h₁.1,h₁.2.trans ?_⟩
    have h₂ : P.symbol.η ^ 2 ≤ 1 := pow_le_one₀ hη.1.le (hη.2.trans (by norm_num))
    calc _ = C * |κ.pair Kg| * P.E * (P.symbol.η ^ 2 *
          (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-4:ℤ) * (1 + P.r))) := by ring
      _ ≤ C * |κ.pair Kg| * P.E * (P.symbol.η ^ 2 * (2 * P.r ^ (-3:ℤ))) := by
          have := P.toScalarPair.pair_cost.2
          gcongr
      _ ≤ C * |κ.pair Kg| * P.E * (2 * P.r ^ (-3:ℤ)) :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) h₂) (by positivity)
      _ = _ := by ring

end Curvature.Aggregation.CapInputs
