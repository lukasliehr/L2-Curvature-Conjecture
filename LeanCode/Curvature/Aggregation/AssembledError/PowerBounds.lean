import Curvature.Aggregation.AssembledError.Outputs
import Curvature.Strichartz.Parametrix.Windows

/-!
# The operators `T_{m,r}` on arbitrary compact annuli

Step 2 of the proof of `st:active-error:assembled:theorem` and the inverse lapse in step 3. Split
the datum at the frequency one. The bound (2) of the assembly input applies to the high part and
the coarea lemma to the low part, whose first radial moment is at most its norm. Hence
`‖T_{m,r}h‖ ≤ Mηκ^m‖h‖` with `M = K(D+2)`, `D = 2π√(2(1+κ/2))`. The additional assertion of the
coarea lemma then inserts the inverse lapse at the cost of `(1-κ)⁻¹`.
-/

open Filter Manifold MeasureTheory Set IsManifold Module
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology Real
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.AssembledError

open Angular (ChartPlane Space Sphere)
open Optical.AngularGeometry
open Optical.Lapse.FixedExterior (operator symbol)
open Optical.PhaseSlab (OpticalSlab flatVolume size)
open Spectral (field)
open Strichartz (Annular radialPower radialPower_norm spectralNorm)
open TensorCoarea (TensorSection moment)

section Data

variable {h : Space → ℂ}

/-- Radial weights preserve the class of annular data. -/
theorem weighted_annular (hh : Annular h) (m : ℕ) : Annular (radialPower m h) := by
  obtain ⟨r₁,r₂,h₁,h₂,hA⟩ := hh.support
  refine ⟨hh.memLp.of_le_mul (c := r₂ ^ m)
    (Strichartz.radialPower_aestronglyMeasurable hh.memLp.1 m) ?_,r₁,r₂,h₁,h₂,?_⟩
  · filter_upwards [hA] with ξ hξ
    rw [radialPower_norm]
    by_cases hm : ξ ∈ {ξ : Space | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂}
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hm.2 m) (norm_nonneg _)
    · rw [hξ hm,norm_zero,mul_zero,mul_zero]
  · filter_upwards [hA] with ξ hξ hn
    rw [radialPower,hξ hn,mul_zero]

theorem radial_smul (h : Space → ℂ) : (fun ξ : Space => ‖ξ‖ • h ξ) = radialPower 1 h :=
  funext fun ξ => by rw [radialPower,pow_one,Complex.real_smul]

/-- The first radial moment of annular data. -/
theorem annular_moment (hh : Annular h) : MemLp (fun ξ : Space => ‖ξ‖ • h ξ) 2 volume := by
  rw [radial_smul]
  exact (weighted_annular hh 1).memLp

theorem moment_spectral (h : Space → ℂ) : moment h = spectralNorm (radialPower 1 h) := by
  rw [← radial_smul]
  rfl

/-- The parts of annular data in a measurable set of frequencies are annular. -/
theorem indicator_annular (hh : Annular h) {A : Set Space} (hA : MeasurableSet A) :
    Annular (A.indicator h) := by
  obtain ⟨r₁,r₂,h₁,h₂,h₃⟩ := hh.support
  refine ⟨hh.memLp.indicator hA,r₁,r₂,h₁,h₂,h₃.mono fun ξ hξ hn => ?_⟩
  by_cases hm : ξ ∈ A
  · rw [indicator_of_mem hm,hξ hn]
  · exact indicator_of_notMem hm h

theorem indicator_spectral (h : Space → ℂ) (A : Set Space) :
    spectralNorm (A.indicator h) ≤ spectralNorm h := eLpNorm_indicator_le h

theorem high_measurable : MeasurableSet {ξ : Space | 1 ≤ ‖ξ‖} :=
  measurableSet_le measurable_const measurable_norm

/-- The first radial moment of data at frequencies below one is at most the norm. -/
theorem low_moment (h : Space → ℂ) : spectralNorm (radialPower 1
    ({ξ : Space | 1 ≤ ‖ξ‖}ᶜ.indicator h)) ≤ spectralNorm ({ξ : Space | 1 ≤ ‖ξ‖}ᶜ.indicator h) := by
  refine eLpNorm_mono fun ξ => ?_
  rw [radialPower_norm,pow_one]
  by_cases hξ : 1 ≤ ‖ξ‖
  · have hm : ξ ∉ {ξ : Space | 1 ≤ ‖ξ‖}ᶜ := not_not.mpr hξ
    have h₁ : {ξ : Space | 1 ≤ ‖ξ‖}ᶜ.indicator h ξ = 0 := indicator_of_notMem hm h
    rw [h₁,norm_zero,mul_zero]
  · exact mul_le_of_le_one_left (norm_nonneg _) (not_le.mp hξ).le

/-- The high part lies in `1 ≤ λ ≤ L` for some finite `L ≥ 1`. -/
theorem high_support (hh : Annular h) : ∃ L : ℝ, 1 ≤ L ∧ ∀ᵐ ξ,
    ξ ∉ {ξ : Space | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ L} → {ξ : Space | 1 ≤ ‖ξ‖}.indicator h ξ = 0 := by
  obtain ⟨r₁,r₂,h₁,h₂,h₃⟩ := hh.support
  refine ⟨max 1 r₂,le_max_left _ _,h₃.mono fun ξ hξ hn => ?_⟩
  by_cases hm : 1 ≤ ‖ξ‖
  · rw [indicator_of_mem (s := {ξ : Space | 1 ≤ ‖ξ‖}) hm]
    exact hξ fun h₄ => hn ⟨hm,h₄.2.trans (le_max_right _ _)⟩
  · exact indicator_of_notMem (s := {ξ : Space | 1 ≤ ‖ξ‖}) hm h

end Data

/-- The constant `D = 2π√(2(1+κ/2))` with `κ = 1/64`. -/
def ownConstant : ℝ := 2*π*√(2*(1+1/64/2))

/-- The constant `M = K(D+2)`. -/
def splitConstant (K : ℝ) : ℝ := K * (ownConstant + 2)

/-- The constant `C = KD + √2 M/(1-κ)` with `κ = 1/64`. -/
def errorConstant (K : ℝ) : ℝ := K * ownConstant + √2 * splitConstant K / (1-1/64)

theorem ownConstant_nonneg : 0 ≤ ownConstant := by
  unfold ownConstant
  positivity

variable {S : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold 𝓘(ℝ,Space) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {Q : OpticalSlab S M} {K η : ℝ} (I : FullFrequencyInput Q K η) {h : Space → ℂ}
    (hh : Annular h)

omit [IsManifold 𝓘(ℝ,Space) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] in
/-- The operator `T_{m,r}` is the synthesis of the symbol `cβ^m N^{⊗r}`. -/
theorem operator_field (Q : OpticalSlab S M) (m r : ℕ) (h : Space → ℂ) (p : ℝ × M) :
    operator Q.slab Q.phase.u (fun _ => 1) m r h p =
      field Q.phase (symbol Q.slab Q.phase.u (fun _ => 1) m r) h p := rfl

include I hh

namespace FullFrequencyInput

/-- The coarea bound for an amplitude with a bounded own norm. -/
theorem coarea_bound {r : ℕ} {a : ℝ × M → Sphere → (ℝ × Space) [×r]→L[ℝ] ℂ}
    (ha : TensorSection Q.slab univ a) {A : ℝ≥0∞} (hA : tensorOwn Q.phase a ≤ A) :
    eLpNorm (fun p => size Q.slab p (field Q.phase a h p)) 2 (flatVolume Q.slab) ≤
      ENNReal.ofReal ownConstant * A * spectralNorm (radialPower 1 h) := by
  have h₁ := (observer_lapse_coarea Q.phase ha (B := 1+1/64/2) (fun t ht x θ => I.b_le ht x θ)
    hh.integrable (annular_moment hh)).2.2.1
  rw [moment_spectral] at h₁
  exact h₁.trans (mul_le_mul_left (mul_le_mul_right hA _) _)

/-- Step 2 of the proof. The bound `‖T_{m,r}h‖ ≤ Mηκ^m‖h‖` for all annular data. -/
theorem power_bound (m : ℕ) {r : ℕ} (hr : r ≤ 1) :
    eLpNorm (fun p => size Q.slab p (field Q.phase
      (symbol Q.slab Q.phase.u (fun _ => 1) m r) h p)) 2 (flatVolume Q.slab) ≤
        ENNReal.ofReal (splitConstant K * η * (1/64) ^ m) * spectralNorm h := by
  have hK := I.constant
  have hη := I.eta.1.le
  let A : Set Space := {ξ | 1 ≤ ‖ξ‖}
  have ha := symbol_section Q.phase m r
  have h₁ : Annular (A.indicator h) := indicator_annular hh high_measurable
  have h₂ : Annular (Aᶜ.indicator h) := indicator_annular hh high_measurable.compl
  have h₃ := output_add Q.phase ha h₁.integrable (annular_moment h₁) h₂.integrable
    (annular_moment h₂)
  rw [indicator_self_add_compl] at h₃
  have h₄ := I.moments m r hr (A.indicator h) h₁.memLp (high_support hh)
  have h₅ := I.coarea_bound h₂ ha (I.symbol_own m r)
  refine h₃.trans ((add_le_add h₄ h₅).trans ?_)
  have h₆ : spectralNorm (radialPower 1 (Aᶜ.indicator h)) ≤ spectralNorm h :=
    (low_moment h).trans (indicator_spectral h _)
  refine (add_le_add (mul_le_mul_right (indicator_spectral h A) _)
    (mul_le_mul_right h₆ _)).trans ?_
  rw [← ENNReal.ofReal_mul ownConstant_nonneg,← add_mul]
  have h₇ : (0:ℝ) ≤ K * η * (1/64/2) ^ m := by positivity
  rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg ownConstant_nonneg h₇)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h₈ : (1/64/2 : ℝ) ^ m ≤ (1/64) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have h₉ := mul_le_mul_of_nonneg_left h₈ (mul_nonneg ownConstant_nonneg (mul_nonneg hK hη))
  unfold splitConstant
  linarith

end FullFrequencyInput

end Curvature.Aggregation.AssembledError
