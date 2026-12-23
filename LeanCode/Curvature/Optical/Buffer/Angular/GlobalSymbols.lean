import Curvature.Optical.Buffer.Angular.SymbolRecord

/-!
# Symbol estimates and common inputs on the prepared buffer

Theorem `st:a19-angular-symbol:global`. All constants are defined from the choices of the angular
preparation. Every angular prefix with `h ≤ 1/(128·129)` has a fixed input on the same buffer and
all fields of the ray input except the last scalar estimate, and every cap record over this buffer
satisfies the symbol estimates.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A}

namespace AngularChoices

variable (P : AngularChoices p₀)

/-- The constant of the physical bounds on all prefixes. -/
def physicalConst : ℝ := (AngularPrefix.physical_bounds P).choose

theorem one_le_physicalConst : 1 ≤ P.physicalConst :=
  (AngularPrefix.physical_bounds P).choose_spec.1

/-- The constant of the angular increments on all prefixes. -/
def turnConst : ℝ := incrementConst P.toPreparation P.I₀ P.physicalConst

theorem one_le_turnConst : 1 ≤ P.turnConst := one_le_incrementConst _ _ P.one_le_physicalConst

/-- The bound for the slice gradient of the cutoff. -/
def cutoffConst : ℝ := (cutoff_slice_gradient P.toPreparation).choose

/-- The choices of the fixed input, with the constants `H` and `c_F`. They depend on the preparation
only. -/
def fixedData : FixedChoices := fixedChoices P.toPreparation P.I₀ P.cutoffConst
  P.one_le_physicalConst P.one_le_turnConst

/-- The choices of the ray input for a given constant `C_exc ≥ 1`. The constant `H_ray` and the
choices of the fixed input do not depend on `C_exc`. -/
def rayData {Cexc : ℝ} (hC : 1 ≤ Cexc) : RayChoices := rayChoices P.toPreparation P.I₀
  P.cutoffConst P.one_le_physicalConst P.one_le_turnConst hC

/-- The constant of the symbol estimates. -/
def symbolConstant : ℝ := recordConst P.toPreparation P.physicalConst P.turnConst

theorem one_le_symbolConstant : 1 ≤ P.symbolConstant := by
  have h1 := P.one_le_physicalConst
  have h2 := P.one_le_turnConst
  have h3 := P.R_pos
  have h4 : 0 ≤ radiusTwo 2 P.par.Λ P.R := by
    unfold radiusTwo BufferSlab.outerRadius BufferSlab.innerRadius
    positivity
  have h5 : 0 ≤ 1024*√P.par.Λ*radiusTwo 2 P.par.Λ P.R*P.physicalConst := by positivity
  have h6 : 0 ≤ 2*P.physicalConst*P.turnConst := by positivity
  unfold symbolConstant recordConst
  linarith

/-- The constant of the symbol estimates for the weight with the power `a`. -/
def weightConstants (a : ℝ) : ℝ := weightConstant P.physicalConst P.turnConst P.cutoffConst a

/-- The choices use the radius, the cutoff, the metric bound and the seed size of the preparation.
-/
theorem fixedData_spec : P.fixedData.I₀ = P.I₀ ∧ P.fixedData.Λ = P.par.Λ ∧ P.fixedData.R = P.R ∧
    P.fixedData.ι = P.ι := ⟨rfl,rfl,rfl,rfl⟩

theorem rayData_spec {Cexc : ℝ} (hC : 1 ≤ Cexc) : (P.rayData hC).toFixedChoices = P.fixedData ∧
    (P.rayData hC).Hray = 128*P.physicalConst + P.turnConst ∧ (P.rayData hC).Cexc = Cexc :=
  ⟨rfl,rfl,rfl⟩

end AngularChoices

namespace AngularPrefix

variable {P : AngularChoices p₀} {S h η : ℝ} (D : AngularPrefix P S h η)

theorem physical : D.buffer.PhysicalBounds P.physicalConst :=
  (AngularPrefix.physical_bounds P).choose_spec.2 D

theorem turns : D.buffer.IncrementBounds P.turnConst := D.physical.increments

theorem cutoff_le (p : ℝ × Space) (hp : p.1 ∈ Icc 0 S) :
    D.buffer.toOpticalSlab.gradLength (fun q => P.ι q.2) p ≤ P.cutoffConst :=
  (cutoff_slice_gradient P.toPreparation).choose_spec.2 D.buffer p hp

theorem cutoffConst_nonneg (P : AngularChoices p₀) : 0 ≤ P.cutoffConst :=
  (cutoff_slice_gradient P.toPreparation).choose_spec.1

/-- The fixed input on the buffer of an angular prefix. -/
def fixedInput (hh : h ≤ 1/(128*129)) : FixedInput P.fixedData S η :=
  PreparedBuffer.fixedInput D.physical D.turns D.cutoff_le (cutoffConst_nonneg P) hh

/-- The fields of the ray input on the buffer of an angular prefix, except the last scalar
estimate. -/
def rayBase (hh : h ≤ 1/(128*129)) {Cexc : ℝ} (hC : 1 ≤ Cexc) : RayBase (P.rayData hC) S η :=
  PreparedBuffer.rayBase D.physical D.turns D.cutoff_le (cutoffConst_nonneg P) hh hC

/-- The ray input follows from the last scalar estimate for one fixed constant `C_exc ≥ 1`. -/
def rayInput (hh : h ≤ 1/(128*129)) {Cexc : ℝ} (hC : 1 ≤ Cexc)
    (he : RayExcess (P.rayData hC) (D.fixedInput hh)) : RayInput (P.rayData hC) S η where
  toRayBase := D.rayBase hh hC
  excess := he

/-- **Theorem** `st:a19-angular-symbol:global`. The choices `P.fixedData` and `P.rayData`, which
contain `H, H_ray ≥ 1`, and the constants `C` and `C_a` of the symbol estimates depend on the
preparation only. For every angular prefix with `h ≤ 1/(128·129)` there is a fixed input on the same
buffer, with its phase, frame, radius and cutoff. It satisfies every condition of the ray input
apart from the last scalar estimate, and this estimate for one constant `C_exc ≥ 1` suffices for the
ray input. Every cap record formed from the buffer satisfies the symbol estimates, uniformly in the
power of `b - 1`. -/
theorem global_symbols (P : AngularChoices p₀) : ∃ (C : ℝ) (Ca : ℝ → ℝ), 1 ≤ C ∧ (∀ a, 1 ≤ Ca a) ∧
    ∀ {S h η : ℝ} (D : AngularPrefix P S h η), h ≤ 1/(128*129) →
      (∃ I : FixedInput P.fixedData S η, I.toBufferInput = D.buffer.input ∧
        ∀ {Cexc : ℝ} (hC : 1 ≤ Cexc),
          (∃ R : RayBase (P.rayData hC) S η, R.toFixedInput = I) ∧
          (RayExcess (P.rayData hC) I →
            ∃ R : RayInput (P.rayData hC) S η, R.toFixedInput = I)) ∧
      ∀ {F : CapChoices} {cs : ℝ} {j : ℕ} (K : AngularCap P.toPreparation F S h η P.I₀ cs j),
        K.toPreparedBuffer = D.buffer → K.SymbolEstimates C Ca := by
  refine ⟨P.symbolConstant,P.weightConstants,P.one_le_symbolConstant,
    fun a => (AngularCap.weightConstant_spec _ _ _ a).1,fun {S h η} D hh =>
      ⟨⟨D.fixedInput hh,rfl,fun {Cexc} hC => ⟨⟨D.rayBase hh hC,rfl⟩,
        fun he => ⟨D.rayInput hh hC he,rfl⟩⟩⟩,fun {F cs j} K hK => ?_⟩⟩
  have h1 : K.toPreparedBuffer.PhysicalBounds P.physicalConst := hK ▸ D.physical
  have h2 : K.toPreparedBuffer.IncrementBounds P.turnConst := hK ▸ D.turns
  exact AngularCap.symbol_estimates h1 h2 (fun p hp =>
    (cutoff_slice_gradient P.toPreparation).choose_spec.2 K.toPreparedBuffer p hp)
      (cutoffConst_nonneg P) hh

end AngularPrefix
end Curvature.Optical.Buffer
