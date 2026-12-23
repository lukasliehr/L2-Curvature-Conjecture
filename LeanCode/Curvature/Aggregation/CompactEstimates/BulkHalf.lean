import Curvature.Aggregation.CompactEstimates.BulkCaps

/-!
# The bulk products of one ordered half

The bulk column of the table in Lemma `st:fd140-2:compact-estimates`. The slots of one ordered half
are `∇Y, f'` in the dual spaces `L^(3/2), L³` with the cost `Λ^(5/6)`, then `∇f, Y'` in `L²` with
the cost `Λ^(11/12)`, then `f, Y'` in `L²` with the outside factor `∇log n` and the cost
`η Λ^(5/12)`, then `ΘY, f'` and `αY, f'` in `L²` with the cost `η √Λ`, and `Θf, Y'` and `αf, Y'`
with the cost `η √Λ (1+θ Λ^(5/12))` from the transport lemma. Since `η ≤ 1 ≤ Λ`, the first three are
at most `C Λ^(11/12)` and the last four at most `C √Λ (1+θ Λ^(5/12))`. With
`Λ⁻²θ⁻²Λ^(11/12) = Λ^(-1/12) r⁻²` and `Λ⁻²θ⁻³√Λ = r⁻³` the half is at most
`C E (r⁻³+Λ^(-1/12) r⁻²)`, with one constant for both orders.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open CapInputs
open CompactEstimates
open CompactNormal (gradient_own single symbol_cylinder volume_measure)
open Optical.NormalData (Event)
open PreparedPair (nullSlope)
open TransportCap (SliceFrame)

theorem CompactEstimates.CapProduct.mono {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : GeometryConstants}
    {P : GeometryPair κ G} {μ : Measure Event} {e : SliceFrame G.slab} {a b : ℕ}
    {Y : Event → Sphere → Slots a} {Y' : Event → Sphere → Slots b} {L L' : ℝ}
    (h : CapProduct P μ e Y Y' L) (hL : L ≤ L') : CapProduct P μ e Y Y' L' := fun m n =>
  (h m n).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hL
    (mul_nonneg (mul_nonneg (P.D_pos m).le (P.D_pos n).le) P.E_nonneg)))

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {κ : ProductConstants}

namespace PairDatum

/-! ### Constants and sizes -/

/-- The constant `64√(1+|ℓ|)` of the supported lift. -/
def liftConstant (κ : ProductConstants) : ℝ := 64 * √(1 + |κ.ℓ|)

/-- The constant of the seven products of caps, for the constant `Ct` of the transport lemma. -/
def capConstant (C : PrefixChoices p) (κ : ProductConstants) (Ct : ℝ) : ℝ :=
  liftConstant κ * Ct * κ.slot C.K + liftConstant κ * κ.Kb * Ct + κ.slot C.K * Ct * κ.K₁ +
    liftConstant κ * (2 * κ.K₁ * Ct) * κ.slot C.K + Ct

/-- The constants are nonnegative, and each of the five parts is at most `capConstant`. -/
theorem capConstant_parts (C : PrefixChoices p) (κ : ProductConstants) {Ct : ℝ} (hC : 0 ≤ Ct) :
    0 ≤ liftConstant κ ∧ 0 ≤ κ.slot C.K ∧ 0 ≤ capConstant C κ Ct ∧
    liftConstant κ * Ct * κ.slot C.K ≤ capConstant C κ Ct ∧
    liftConstant κ * κ.Kb * Ct ≤ capConstant C κ Ct ∧
    κ.slot C.K * Ct * κ.K₁ ≤ capConstant C κ Ct ∧
    liftConstant κ * (2 * κ.K₁ * Ct) * κ.slot C.K ≤ capConstant C κ Ct ∧
    Ct ≤ capConstant C κ Ct := by
  have h₀ : 0 ≤ liftConstant κ := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have h₁ : 0 ≤ κ.slot C.K :=
    CompactNormal.slot_constant κ.toNormalConstants.toGeometryConstants C.K
  have h₂ := zero_le_one.trans κ.one_le_Kb
  have h₃ := zero_le_one.trans κ.one_le_K₁
  have a₁ : 0 ≤ liftConstant κ * Ct * κ.slot C.K := by positivity
  have a₂ : 0 ≤ liftConstant κ * κ.Kb * Ct := by positivity
  have a₃ : 0 ≤ κ.slot C.K * Ct * κ.K₁ := by positivity
  have a₄ : 0 ≤ liftConstant κ * (2 * κ.K₁ * Ct) * κ.slot C.K := by positivity
  refine ⟨h₀,h₁,?_,?_,?_,?_,?_,?_⟩ <;> rw [capConstant] <;> linarith

variable (d : PairDatum C κ)

/-- The sizes `Λ^(11/12)` and `√Λ (1+θ Λ^(5/12))` of the products. -/
def slopeSize : ℝ := d.record.spectral.Λ ^ (11 / 12 : ℝ)

@[inherit_doc slopeSize]
def turnSize : ℝ :=
  √d.record.spectral.Λ * (1 + d.record.gap * d.record.spectral.Λ ^ (5 / 12 : ℝ))

/-- Powers of the frequency below these sizes. -/
theorem size_powers : 0 ≤ d.slopeSize ∧ 0 ≤ d.turnSize ∧
    √d.record.spectral.Λ * d.record.spectral.Λ ^ (1 - 2 / (3:ℝ≥0∞).toReal) ≤ d.slopeSize ∧
    √d.record.spectral.Λ * d.record.spectral.Λ ^ (5 / 12 : ℝ) = d.slopeSize ∧
    d.record.spectral.Λ ^ (5 / 12 : ℝ) ≤ d.slopeSize ∧ √d.record.spectral.Λ ≤ d.turnSize := by
  have h₀ := ScalarPair.Λ_pos d.record.spectral
  have h₁ := ScalarPair.one_le_Λ d.record.spectral
  have h₂ : 0 ≤ d.record.gap * d.record.spectral.Λ ^ (5 / 12 : ℝ) :=
    mul_nonneg d.record.gap_pos.le (Real.rpow_nonneg h₀.le _)
  have h₃ := Real.sqrt_nonneg d.record.spectral.Λ
  refine ⟨Real.rpow_nonneg h₀.le _,mul_nonneg h₃ (by linarith),?_,?_,?_,?_⟩
  · rw [Real.sqrt_eq_rpow,← Real.rpow_add h₀]
    refine Real.rpow_le_rpow_of_exponent_le h₁ ?_
    norm_num
  · rw [Real.sqrt_eq_rpow,← Real.rpow_add h₀,slopeSize]
    norm_num
  · exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)
  · exact le_mul_of_one_le_right h₃ (by linarith)

/-- The costs `Λ⁻²θ⁻²Λ^(11/12) = Λ^(-1/12) r⁻²` and
`Λ⁻²θ⁻³√Λ (1+θ Λ^(5/12)) = r⁻³+Λ^(-1/12) r⁻²`. -/
theorem size_costs :
    d.record.spectral.Λ ^ (-2:ℤ) * d.record.gap ^ (-2:ℤ) * d.slopeSize =
      d.Λ ^ (-1/12 : ℝ) * d.r ^ (-2:ℤ) ∧
    d.record.spectral.Λ ^ (-2:ℤ) * d.record.gap ^ (-3:ℤ) * d.turnSize =
      d.r ^ (-3:ℤ) + d.Λ ^ (-1/12 : ℝ) * d.r ^ (-2:ℤ) := by
  have h₂ := d.record.toScalarPair.degree_cost 2 (11/12)
  have h₃ := d.record.toScalarPair.degree_cost 3 (1/2)
  rw [show (11/12 - 2 + ((2:ℤ) : ℝ) / 2 : ℝ) = -1/12 by norm_num] at h₂
  rw [show (1/2 - 2 + ((3:ℤ) : ℝ) / 2 : ℝ) = 0 by norm_num,Real.rpow_zero,one_mul,
    ← Real.sqrt_eq_rpow] at h₃
  have hg := d.record.gap_pos.ne'
  have h₄ : d.record.gap ^ (-3:ℤ) * d.record.gap = d.record.gap ^ (-2:ℤ) := by
    rw [← zpow_add_one₀ hg]
    norm_num
  refine ⟨h₂,?_⟩
  have h₅ : d.record.spectral.Λ ^ (-2:ℤ) * d.record.gap ^ (-3:ℤ) * d.turnSize =
      d.record.spectral.Λ ^ (-2:ℤ) * d.record.gap ^ (-3:ℤ) * √d.record.spectral.Λ +
        d.record.spectral.Λ ^ (-2:ℤ) * (d.record.gap ^ (-3:ℤ) * d.record.gap) *
          (√d.record.spectral.Λ * d.record.spectral.Λ ^ (5 / 12 : ℝ)) := by
    rw [turnSize]
    ring
  rw [h₅,h₄,d.size_powers.2.2.2.1]
  exact congrArg₂ (· + ·) h₃ h₂

/-! ### The seven products -/

variable {Ct : ℝ} (hC : 0 ≤ Ct) (h : d.SourceBounds Ct)
include hC h

/-- The products with a gradient, `∇Y, f'` and `∇f, Y'`. -/
theorem slope_products :
    CapProduct d.record.toGeometryPair d.X.charted.dV d.record.frame
      (realArray d.record.frame (slopeTensor d.X.charted (nullSlope d.phase d.f)))
        (fun q θ => single (d.f q θ)) (capConstant C κ Ct * d.slopeSize) ∧
    CapProduct d.record.toGeometryPair d.X.charted.dV d.record.frame
      (realArray d.record.frame (slopeTensor d.X.charted d.f))
        (fun q θ => single (nullSlope d.phase d.f q θ)) (capConstant C κ Ct * d.slopeSize) := by
  let P := d.record.toGeometryPair
  let e := d.record.frame
  have hμ := volume_measure P
  have hf : CompactNormal.CylinderScalar P d.f := symbol_cylinder P
  have hY := d.source_cylinder
  obtain ⟨a₀,a₁,a₂,a₃,a₄,-,-,-⟩ := capConstant_parts C κ hC
  obtain ⟨b₀,-,b₁,b₂,-,-⟩ := d.size_powers
  have hb := zero_le_one.trans κ.one_le_Kb
  have hΛ := Real.sqrt_nonneg d.record.spectral.Λ
  constructor
  · refine holder_product P e hμ (realArray_borel e (slope_cylinder hY)) (single_borel P hf)
      holder_three_halves (M := liftConstant κ * Ct * √d.record.spectral.Λ) (by positivity)
        (fun k => tensor_lift P e 0 k (slope_cylinder hY)
          (fun q hq θ hθ => slope_label (d.source_label θ).2 hq hθ) three_halves.1 three_halves.2
            ((d.X.charted.own_mono fun q hq θ _ => ?_).trans (h.slope 0)))
          (fun l => scalar_lift P e 1 l (by norm_num)) ?_
    · rw [slope_length hq hY.joint]
    · calc _ = liftConstant κ * Ct * κ.slot C.K * (√d.record.spectral.Λ *
            d.record.spectral.Λ ^ (1 - 2 / (3:ℝ≥0∞).toReal)) := by ring
        _ ≤ _ := mul_le_mul a₃ b₁ (mul_nonneg hΛ (Real.rpow_nonneg
            (ScalarPair.Λ_pos d.record.spectral).le _)) a₂
  · refine holder_product P e hμ (realArray_borel e (slope_cylinder hf)) (single_borel P hY)
      (by rw [ENNReal.inv_two_add_inv_two,inv_one])
        (M := liftConstant κ * κ.Kb * √d.record.spectral.Λ) (by positivity)
        (fun k => tensor_lift P e 0 k (slope_cylinder hf)
          (fun q hq θ hθ => slope_label (d.source_label θ).1 hq hθ) (by norm_num) le_rfl
            ((d.X.charted.own_mono fun q hq θ _ => ?_).trans ((gradient_own d.record 0).trans_eq
              (congrArg _ (mul_comm _ _))))) (fun l => h.cap 1 e l) ?_
    · rw [slope_length hq hf.joint]
      exact le_rfl
    · calc _ = liftConstant κ * κ.Kb * Ct * (√d.record.spectral.Λ *
            d.record.spectral.Λ ^ (5 / 12 : ℝ)) := by ring
        _ ≤ _ := by
            rw [b₂]
            exact mul_le_mul_of_nonneg_right a₄ b₀

/-- The product `f, Y'` with the outside factor `∇log n`. -/
theorem lapse_products (m n : ℕ) :
    ∫⁻ q, ‖d.record.A 0 d.record.frame 1 m (fun q θ => single (d.f q θ)) q‖ₑ *
      ‖d.record.A 1 d.record.frame 1 n (fun q θ => single (nullSlope d.phase d.f q θ)) q‖ₑ *
        ‖d.X.charted.lapseArray d.record.frame q‖ₑ ∂d.X.charted.dV ≤
      ENNReal.ofReal (d.record.D m * d.record.D n * d.record.E *
        (capConstant C κ Ct * d.slopeSize)) := by
  let P := d.record.toGeometryPair
  let e := d.record.frame
  have hμ := volume_measure P
  have hf : CompactNormal.CylinderScalar P d.f := symbol_cylinder P
  obtain ⟨-,a₁,a₂,-,-,a₃,-,-⟩ := capConstant_parts C κ hC
  obtain ⟨b₀,-,-,-,b₁,-⟩ := d.size_powers
  have hK := zero_le_one.trans κ.one_le_K₁
  have hη : d.η ≤ 1 := d.spec.1.2.2.2.trans (by norm_num)
  have hD : 0 ≤ d.record.D m * d.record.D n * d.record.E :=
    mul_nonneg (mul_nonneg (d.record.D_pos m).le (d.record.D_pos n).le) d.record.E_nonneg
  have hp : 0 ≤ d.record.spectral.Λ ^ (5 / 12 : ℝ) :=
    Real.rpow_nonneg (ScalarPair.Λ_pos d.record.spectral).le _
  have e₂ : (1 - 2 / (2:ℝ≥0∞).toReal : ℝ) = 0 := by norm_num
  have h₁ : CapProduct P d.X.charted.dV e (fun q θ => single (d.f q θ))
      (fun q θ => single (nullSlope d.phase d.f q θ))
        (κ.slot C.K * (Ct * d.record.spectral.Λ ^ (5 / 12 : ℝ))) :=
    holder_product P e hμ (single_borel P hf) (single_borel P d.source_cylinder)
      (by rw [ENNReal.inv_two_add_inv_two,inv_one]) a₁
        (fun k => (scalar_lift P e 0 k le_rfl).trans_eq (by rw [e₂,Real.rpow_zero,mul_one]))
          (fun l => h.cap 1 e l) le_rfl
  have h₂ : ∀ᵐ q ∂d.X.charted.dV, ‖d.X.charted.lapseArray e q‖ₑ ≤ ENNReal.ofReal κ.K₁ := by
    refine hμ.mem.mono fun q hq => ?_
    rw [← ofReal_norm,d.X.charted.lapseArray_norm e hq]
    refine ENNReal.ofReal_le_ofReal ((P.lapse_slope_le hq).trans ?_)
    exact mul_le_of_le_one_right hK hη
  calc _ ≤ ∫⁻ q, ‖d.record.A 0 e 1 m (fun q θ => single (d.f q θ)) q‖ₑ *
        ‖d.record.A 1 e 1 n (fun q θ => single (nullSlope d.phase d.f q θ)) q‖ₑ *
          ENNReal.ofReal κ.K₁ ∂d.X.charted.dV :=
        lintegral_mono_ae (h₂.mono fun q hq => mul_le_mul' le_rfl hq)
    _ = (∫⁻ q, ‖d.record.A 0 e 1 m (fun q θ => single (d.f q θ)) q‖ₑ *
        ‖d.record.A 1 e 1 n (fun q θ => single (nullSlope d.phase d.f q θ)) q‖ₑ
          ∂d.X.charted.dV) * ENNReal.ofReal κ.K₁ :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul' (h₁ m n) le_rfl
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hD (mul_nonneg a₁ (mul_nonneg hC hp)))]
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ = d.record.D m * d.record.D n * d.record.E * (κ.slot C.K * Ct * κ.K₁ *
              d.record.spectral.Λ ^ (5 / 12 : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul a₃ b₁ hp a₂) hD

/-- The products `ΘY, f'` and `αY, f'`. -/
theorem source_products :
    CapProduct d.record.toGeometryPair d.X.charted.dV d.record.frame
      (realArray d.record.frame (shearTensor d.X.charted (nullSlope d.phase d.f)))
        (fun q θ => single (d.f q θ)) (capConstant C κ Ct * d.turnSize) ∧
    CapProduct d.record.toGeometryPair d.X.charted.dV d.record.frame
      (realArray d.record.frame (turnTensor d.X.charted (nullSlope d.phase d.f)))
        (fun q θ => single (d.f q θ)) (capConstant C κ Ct * d.turnSize) := by
  let P := d.record.toGeometryPair
  let e := d.record.frame
  have hμ := volume_measure P
  have hf : CompactNormal.CylinderScalar P d.f := symbol_cylinder P
  have hY := d.source_cylinder
  obtain ⟨a₀,a₁,a₂,-,-,-,a₃,-⟩ := capConstant_parts C κ hC
  obtain ⟨-,b₀,-,-,-,b₁⟩ := d.size_powers
  obtain ⟨c₁,c₂⟩ := d.coefficient_own h 0
  have hK := zero_le_one.trans κ.one_le_K₁
  have hη₀ := d.spec.1.2.2.1.le
  have hη : d.η ≤ 1 := d.spec.1.2.2.2.trans (by norm_num)
  have hΛ := Real.sqrt_nonneg d.record.spectral.Λ
  have e₂ : (1 - 2 / (2:ℝ≥0∞).toReal : ℝ) = 0 := by norm_num
  have h22 : (2:ℝ≥0∞)⁻¹ + 2⁻¹ = 1⁻¹ := by rw [ENNReal.inv_two_add_inv_two,inv_one]
  have hM : 0 ≤ liftConstant κ * (2 * κ.K₁ * Ct * d.η) * √d.record.spectral.Λ := by positivity
  have hL : liftConstant κ * (2 * κ.K₁ * Ct * d.η) * √d.record.spectral.Λ * κ.slot C.K ≤
      capConstant C κ Ct * d.turnSize := by
    calc _ = d.η * (liftConstant κ * (2 * κ.K₁ * Ct) * κ.slot C.K * √d.record.spectral.Λ) := by
          ring
      _ ≤ 1 * (liftConstant κ * (2 * κ.K₁ * Ct) * κ.slot C.K * √d.record.spectral.Λ) :=
          mul_le_mul_of_nonneg_right hη (by positivity)
      _ ≤ _ := by
          rw [one_mul]
          exact mul_le_mul a₃ b₁ hΛ a₂
  have h₁ (l : ℕ) : eLpNorm (d.record.A 1 e 1 l fun q θ => single (d.f q θ)) 2 d.X.charted.dV ≤
      ENNReal.ofReal (d.record.W 1 l * κ.slot C.K) :=
    (scalar_lift P e 1 l le_rfl).trans_eq (by rw [e₂,Real.rpow_zero,mul_one])
  constructor
  · exact holder_product P e hμ (realArray_borel e (shear_cylinder hY)) (single_borel P hf) h22 hM
      (fun k => tensor_lift P e 0 k (shear_cylinder hY)
        (fun q hq θ hθ => shear_label (d.source_label θ).2 hq hθ) (by norm_num) le_rfl c₁) h₁ hL
  · exact holder_product P e hμ (realArray_borel e (turn_cylinder hY)) (single_borel P hf) h22 hM
      (fun k => tensor_lift P e 0 k (turn_cylinder hY)
        (fun q hq θ hθ => turn_label (d.source_label θ).2 hq hθ) (by norm_num) le_rfl c₂) h₁ hL

omit h in
/-- The bound of the products `Θf, Y'` and `αf, Y'`. -/
theorem turn_bound : Ct * (d.η * (√d.record.spectral.Λ *
    (1 + d.record.gap * d.record.spectral.Λ ^ (5 / 12 : ℝ)))) ≤
      capConstant C κ Ct * d.turnSize := by
  obtain ⟨-,-,a₂,-,-,-,-,a₃⟩ := capConstant_parts C κ hC
  obtain ⟨-,b₀,-,-,-,-⟩ := d.size_powers
  have hη : d.η ≤ 1 := d.spec.1.2.2.2.trans (by norm_num)
  change Ct * (d.η * d.turnSize) ≤ _
  exact mul_le_mul a₃ (mul_le_of_le_one_left b₀ hη) (mul_nonneg d.spec.1.2.2.1.le b₀) a₂

end PairDatum
end Curvature.Aggregation
