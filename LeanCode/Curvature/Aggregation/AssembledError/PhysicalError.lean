import Curvature.Aggregation.AssembledError.PhysicalInput
import Curvature.Aggregation.AssembledError.Unique
import Curvature.Aggregation.SpectralSum.LocalizedPairing

/-!
# The physical scalar error on the prepared prefix

Theorem `st:a20-physical-error:estimate`. The threshold `η₀ = min(η_sym,η_ext) ≤ 1/64` depends on
the fixed choices only. A signed constant `C_TP` gives the localized constant `C_loc`, then the
assembly constant `K = max(1,C_phys^ang,C_loc,C_E)` and `C_err = max(1,2C(K))`. On the original
product the two signed half-waves of an annular f satisfy `‖□S_σ f‖ ≤ C_err η ‖λf‖` and
`‖□S_σ f‖ + ‖d□S_σ f‖ ≤ C_err η ‖λ²f‖` in `L²(dV)`, and the pair of phases has an error record.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open AssembledError
open Optical.NormalData (Sign minus plus)
open Optical.PhaseSlab (slabVolume)
open Strichartz (Annular radialPower spectralNorm)

variable {c : Extension.Classical.Choices} {B : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters B}

namespace PhysicalChoices

variable (C : PhysicalChoices p)

/-- The threshold `η₀ = min(κ,η_sym,η_ext)` of the fixed choices, `η_sym ≤ κ = 1/64`. -/
def errorThreshold : ℝ := min C.tests.ηsym C.ηe

theorem errorThreshold_mem : C.errorThreshold ∈ Ioc (0:ℝ) (1/64) :=
  ⟨lt_min C.tests.ηsym_mem.1 C.witness.threshold,(min_le_left _ _).trans C.tests.ηsym_mem.2⟩

/-- The constant `K = max(1,C_phys^ang,C_loc,C_E)` of the assembly input. -/
def assemblyConstant (Cloc : ℝ) : ℝ := max 1 (max C.tests.phys (max Cloc C.Ce))

theorem assemblyConstant_le (Cloc : ℝ) : 1 ≤ C.assemblyConstant Cloc ∧
    C.tests.phys ≤ C.assemblyConstant Cloc ∧ Cloc ≤ C.assemblyConstant Cloc ∧
      C.Ce ≤ C.assemblyConstant Cloc :=
  ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)⟩

end PhysicalChoices

/-- **Theorem** `st:a20-physical-error:estimate`. The threshold precedes the signed constant
`C_TP`, and `C_err` depends on `C_TP` and the fixed choices. The datum has size multipliers
`M,C₀ ≥ 1`, so that both lower bounds are equal to one. -/
theorem physical_error (C : PhysicalChoices p) :
    ∃ η₀ ∈ Ioc (0:ℝ) (1/64), ∀ CTP : ℝ, 0 ≤ CTP → ∃ Cerr : ℝ, 1 ≤ Cerr ∧
      ∀ {S η : ℝ} (D : PhysicalData C S η), η ≤ η₀ → D.SignedTest CTP →
        let P := PhaseProduct.ofPrefix D.toSignedPrefix
        (∀ (σ : Sign) (f : Space → ℂ), Annular f →
          eLpNorm (P.error σ f) 2 D.dV ≤
              ENNReal.ofReal (Cerr * η) * spectralNorm (radialPower 1 f) ∧
            eLpNorm (P.error σ f) 2 D.dV +
              eLpNorm (fun x => covLength D.datum.slab x (P.errorDiff σ f x)) 2 D.dV ≤
                ENNReal.ofReal (Cerr * η) * spectralNorm (radialPower 2 f)) ∧
        ErrorRecord P (max 1 Cerr) η ∧ P.UniqueOperators := by
  refine ⟨C.errorThreshold,C.errorThreshold_mem,fun CTP hT => ?_⟩
  obtain ⟨Cloc,h₁,hU⟩ := PhysicalData.localized_pairing C hT
  obtain ⟨hK,hKp,hKl,hKe⟩ := C.assemblyConstant_le Cloc
  refine ⟨max 1 (2 * errorConstant (C.assemblyConstant Cloc)),le_max_left _ _,
    fun {S η} D hη T => ?_⟩
  intro P
  have hs := hη.trans (min_le_left _ _)
  have I := D.full_input hs (hη.trans (min_le_right _ _)) hKp (zero_le_one.trans h₁) hKl hKe
    (hU D hs T)
  have hη₀ := D.size.1.le
  have hw : ∀ q : ℝ × Space, q.1 ∈ Icc 0 S → ∀ θ, D.opticalSlab.phase.u (q.1,q.2,θ) =
      P.u minus (q.1,q.2,θ) := fun q _ θ => D.phase_eq q θ
  have hr : ∀ q : ℝ × Space, q.1 ∈ Icc 0 S → ∀ θ,
      P.u minus (q.1,q.2,θ) = -P.u plus (q.1,q.2,-θ) := fun q hq θ => D.reflection q.1 hq q.2 θ
  have hC : 0 ≤ errorConstant (C.assemblyConstant Cloc) := by
    have h₂ : 0 ≤ splitConstant (C.assemblyConstant Cloc) :=
      mul_nonneg (zero_le_one.trans hK) (add_nonneg ownConstant_nonneg zero_le_two)
    exact add_nonneg (mul_nonneg (zero_le_one.trans hK) ownConstant_nonneg)
      (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) h₂) (by norm_num))
  have hb : ∀ (σ : Sign) (f : Space → ℂ), Annular f →
      eLpNorm (P.error σ f) 2 (slabVolume P.slab) ≤ ENNReal.ofReal
        (max 1 (2 * errorConstant (C.assemblyConstant Cloc)) * η) *
          spectralNorm (radialPower 1 f) ∧
      eLpNorm (P.error σ f) 2 (slabVolume P.slab) +
        eLpNorm (fun x => covLength P.slab x (P.errorDiff σ f x)) 2 (slabVolume P.slab) ≤
          ENNReal.ofReal (max 1 (2 * errorConstant (C.assemblyConstant Cloc)) * η) *
            spectralNorm (radialPower 2 f) := fun σ f hf => by
    obtain ⟨h₂,h₃⟩ := half_wave_errors I (u := P.u) hw hr hf σ
    refine ⟨h₂.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ?_ hη₀)) _),h₃.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hη₀)) _)⟩
    exact (by linarith : errorConstant (C.assemblyConstant Cloc) ≤
      2 * errorConstant (C.assemblyConstant Cloc)).trans (le_max_right _ _)
  have hR : ErrorRecord P (max 1 (max 1 (2 * errorConstant (C.assemblyConstant Cloc)))) η := by
    rw [max_eq_right (le_max_left _ _)]
    exact .of_bounds (le_max_left _ _) D.size.1 (fun σ f hf => (hb σ f hf).1)
      fun σ f hf => (hb σ f hf).2
  exact ⟨hb,hR,hR.unique_operators⟩

end Curvature.Aggregation
