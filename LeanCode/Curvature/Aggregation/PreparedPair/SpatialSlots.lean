import Curvature.Aggregation.AngularSlots.DerivativePair
import Curvature.Aggregation.CoefficientBounds.EntrySlots
import Curvature.Aggregation.CoefficientBounds.ScalarRows
import Curvature.Aggregation.PreparedPair.SpatialAngles

/-!
# The contractions of the spatial symbol on two caps

For Lemma `st:fd137-2:spatial-rows`. For each of the eleven terms of `SpatialTerm` the scalar `f`
with the coefficient of the first angle, the derivative `d_{P'} f'` with the coefficient of the
second angle and the outside coefficient form a product of Definition `st:fd144-1:slots` with the
lapse power zero and the radial index one. By Lemma `st:fd144-1:derivative-pair` its norm is at most
`C D_m D_n E η Λ^(1/2)` in the first two rows of the table and `C D_m D_n E η Λ^(5/6)` in the last
three rows. By Lemma `st:fd144-1:separate` the pairing of the term, divided by `λλ'`, converges
absolutely and is at most `C E η Λ⁻² θ^ρ Λ^a` with the degree `ρ` of the monomial.
-/

open Filter Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section

namespace Curvature.Aggregation.PreparedPair

open Angular (Space Sphere)
open CapInputs
open CapTransfer (separatedSymbol transferConstant)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open TransportCap (SliceFrame)

namespace SpatialTerm

/-! ### The slots -/

theorem first_attached (t : SpatialTerm) : ∀ C ∈ t.first, C ∈ attachedFields := by
  cases t <;> simp [first,attachedFields]

theorem second_attached (t : SpatialTerm) : ∀ C ∈ t.second, C ∈ attachedFields := by
  cases t <;> simp [second,attachedFields]

/-- The product of two caps for a term. The first slot contains the scalar `f` and the coefficient
of the first angle, the second one contains `d_{P'} f'` and the coefficient of the second angle. The
ranks of the caps are arbitrary. -/
def slotProduct (t : SpatialTerm) (n : Fin 2 → ℕ) : SlotProduct where
  slot := ![⟨0,⟨by norm_num,by norm_num⟩,1,⟨by norm_num,by norm_num⟩,n 0,.f,t.first,
      t.first_attached⟩,
    ⟨0,⟨by norm_num,by norm_num⟩,1,⟨by norm_num,by norm_num⟩,n 1,.dP,t.second,
      t.second_attached⟩]
  outside := t.outside

/-- The power of `Λ` in the bound of the product, `1/2` in the first two rows of the table and `5/6`
in the three others. -/
def exponent : SpatialTerm → ℝ
  | .tau' | .d | .d' | .chi | .chi' | .chiVV => 1/2
  | .zetaV | .zeta | .kD | .kN' | .lapse => 5/6

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : GeometryConstants} (P : GeometryPair κ G)
    (e : SliceFrame G.slab) (t : SpatialTerm)

/-- The norm of the product, by Lemma `st:fd144-1:derivative-pair` with the derivative on the second
cap. -/
theorem product_bound (n : Fin 2 → ℕ) : P.productNorm e (t.slotProduct n) ≤
    ENNReal.ofReal (P.weight (t.slotProduct n) *
      (|κ.derivative Kg| * (P.symbol.η * P.spectral.Λ ^ t.exponent))) := by
  have hη := P.symbol.η_mem.1.le
  have hw := P.weight_nonneg (t.slotProduct n)
  have hΛ := ScalarPair.Λ_pos P.spectral
  have h := P.derivative_pair e (t.slotProduct n) 1 (.inl rfl) rfl (by cases t <;> rfl)
    fun _ _ _ => rfl
  have key {a b : ℝ} (hb : a ≤ b) : ENNReal.ofReal (κ.derivative Kg *
      (P.symbol.η * P.weight (t.slotProduct n) * P.spectral.Λ ^ a)) ≤
        ENNReal.ofReal (P.weight (t.slotProduct n) *
          (|κ.derivative Kg| * (P.symbol.η * P.spectral.Λ ^ b))) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ := Real.rpow_le_rpow_of_exponent_le (ScalarPair.one_le_Λ P.spectral) hb
    calc _ ≤ |κ.derivative Kg| *
          (P.symbol.η * P.weight (t.slotProduct n) * P.spectral.Λ ^ b) :=
          mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left h₁ (by positivity))
            (by positivity) (abs_nonneg _)
      _ = _ := by ring
  rw [Real.sqrt_eq_rpow] at h
  cases t with
  | tau' | d | d' | chi | chi' | chiVV =>
    refine (h.1 ⟨fun m => ?_,?_⟩).trans (key le_rfl)
    · fin_cases m <;> simp [slotProduct,first,second]
    · simp [slotProduct,outside]
  | zetaV | zeta | kD | kN' =>
    refine (h.2 ⟨fun m => ?_,?_⟩).trans (key le_rfl)
    · fin_cases m <;> simp [slotProduct,first,second]
    · simp [slotProduct,outside]
  | lapse =>
    refine (h.1 ⟨fun m => ?_,?_⟩).trans (key (by norm_num [exponent]))
    · fin_cases m <;> simp [slotProduct,first,second]
    · simp [slotProduct,outside]

/-! ### The pairing of one term -/

/-- The array of the first angle, the tensor product of its coefficient and `f`. -/
def firstArray (F : SymbolData G) (q : Event) (θ : Sphere) : Slots (fieldRank 0 t.first) :=
  G.attach e q θ (F.scalarArray e .f q θ) t.first

/-- The array of the second angle, the tensor product of its coefficient and `d_{P'} f'`. -/
def secondArray (F : SymbolData G) (q : Event) (θ : Sphere) : Slots (fieldRank 1 t.second) :=
  G.attach e q θ (F.scalarArray e .dP q θ) t.second

/-- The two arrays are the symbols of the two slots. -/
theorem slot_arrays (F : SymbolData G) (n : Fin 2 → ℕ) :
    ((t.slotProduct n).slot 0).symbol F e = t.firstArray e F ∧
      ((t.slotProduct n).slot 1).symbol F e = t.secondArray e F := by
  have h (q : Event) (θ : Sphere) : G.lapseFactor 0 q θ = 1 := by
    change ((G.phase.b q θ ^ (0:ℤ) : ℝ) : ℂ) = 1
    rw [zpow_zero,Complex.ofReal_one]
  constructor <;> funext q θ
  · change G.lapseFactor 0 q θ • t.firstArray e F q θ = _
    rw [h,one_smul]
  · change G.lapseFactor 0 q θ • t.secondArray e F q θ = _
    rw [h,one_smul]

/-- The contraction of a term as a symbol on the frequencies, divided by `λλ'`. -/
def pairSymbol (F : SymbolData G) : Event → Space × Space → ℂ :=
  separatedSymbol e t.monomial t.contraction.toContraction 1 1 (t.firstArray e F)
    (t.secondArray e F) fun q => G.outsideProduct e q t.outside

/-- The constant of a term. It is determined by the constants of the datum. -/
def rowConstant (κ : GeometryConstants) (Kg : ℝ) : ℝ :=
  transferConstant κ t.monomial t.contraction.toContraction * |κ.derivative Kg|

theorem rowConstant_nonneg (κ : GeometryConstants) (Kg : ℝ) : 0 ≤ t.rowConstant κ Kg :=
  mul_nonneg (CapTransfer.transferConstant_nonneg _ _ _) (abs_nonneg _)

/-- The pairing of one term, by Lemma `st:fd144-1:separate` with `i = i' = 1`. -/
theorem pairing_bound :
    Integrable (fun p : Event × (Space × Space) => pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 *
      t.pairSymbol e P.symbol p.1 p.2) (G.dV.prod volume) ∧
    ‖P.pairing G.dV (t.pairSymbol e P.symbol)‖ ≤ t.rowConstant κ Kg * (P.E * P.symbol.η) *
      (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ t.monomial.power * P.spectral.Λ ^ t.exponent) := by
  have hi : (1:ℤ) ∈ Icc (0:ℤ) 2 := ⟨by norm_num,by norm_num⟩
  have hη := P.symbol.η_mem.1.le
  have hΛ := ScalarPair.Λ_pos P.spectral
  let T := t.slotProduct fun _ => 0
  obtain ⟨M₀,h₀⟩ := P.symbol_bounded (T.slot 0)
  obtain ⟨M₁,h₁⟩ := P.symbol_bounded (T.slot 1)
  obtain ⟨M₂,h₂⟩ := P.outside_bounded t.outside
  have a := t.slot_arrays e P.symbol
  have b₀ : JointBorel S (t.firstArray e P.symbol) :=
    (a fun _ => 0).1 ▸ (T.slot 0).symbol_borel P.symbol e
  have b₁ : JointBorel S (t.secondArray e P.symbol) :=
    (a fun _ => 0).2 ▸ (T.slot 1).symbol_borel P.symbol e
  have k₀ (q : Event) (hq : q.1 ∈ Icc 0 S) (θ : Sphere) : ‖t.firstArray e P.symbol q θ‖ₑ ≤
      P.ball.indicator (fun _ => (M₀ : ℝ≥0∞)) q.2 := by
    rw [← (a fun _ => 0).1]
    exact h₀ e q hq θ
  have k₁ (q : Event) (hq : q.1 ∈ Icc 0 S) (θ : Sphere) : ‖t.secondArray e P.symbol q θ‖ₑ ≤
      P.ball.indicator (fun _ => (M₁ : ℝ≥0∞)) q.2 := by
    rw [← (a fun _ => 0).2]
    exact h₁ e q hq θ
  have hr (q : Event) (θ : Sphere) (J : Fin (fieldRank 1 t.second) → Fin 3) :
      (t.secondArray e P.symbol q θ J).im = 0 := by
    rw [← (a fun _ => 0).2]
    exact slot_real P.symbol e (T.slot 1) q θ J
  have h := CapTransfer.separate_slab P e t.monomial t.contraction.toContraction hi hi
    (b₀.on_cap P.toScalarPair 0) (b₁.on_cap P.toScalarPair 1) (G.outsideProduct_borel e t.outside)
    (P.compact_product (C := M₀ * M₁ * M₂)
      (M := fun q z => ‖t.firstArray e P.symbol q (unit z.1)‖ₑ *
        ‖t.secondArray e P.symbol q (unit z.2)‖ₑ * ‖G.outsideProduct e q t.outside‖ₑ)
      fun q hq z _ => P.product_bounded k₀ k₁ (h₂ e) hq (unit z.1) (unit z.2)).1.ne
    (L := |κ.derivative Kg| * (P.symbol.η * P.spectral.Λ ^ t.exponent)) (by positivity)
    fun m n => by
      have h₃ := t.product_bound P e ![m,n]
      rw [P.weight_product,P.productNorm_eq,ScalarPair.slotCap,ScalarPair.slotCap,(a ![m,n]).1,
        (a ![m,n]).2] at h₃
      rw [CapTransfer.conj_real hr]
      exact h₃
  refine ⟨h.1,h.2.trans_eq ?_⟩
  rw [← CapTransfer.power_neg,rowConstant,show (-1 - 1 : ℤ) = -2 by norm_num]
  ring

end SpatialTerm

end Curvature.Aggregation.PreparedPair
