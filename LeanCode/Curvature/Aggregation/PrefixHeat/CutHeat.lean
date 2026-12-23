import Curvature.Aggregation.PrefixData.Individual
import Curvature.Aggregation.PrefixHeat.FaceInput
import Curvature.Aggregation.PrefixHeat.Regular
import Curvature.Aggregation.PrefixHeat.SignedTransfer

/-!
# The signed prefix, its faces and the compact scalar

**Lemma** `st:fd147-3:cut-heat`. For all sufficiently small data of `D₁` each normalized phase, with
the original cap, the transported graphs, the cutoffs and the cap system, gives a signed prefix. On
it the face input holds in the original transported charts, the three displays hold for
`f_r = χ₀τ(b-1)^r` and `e_r = ηκ^r` with a constant independent of the power, and `f_r`, `Lf_r` are
jointly smooth through both time faces with supports over `supp χ₀`. The constants follow the
parameters of `D₀`. They precede the threshold, the aperture, the cap systems, the chart constant of
the prefix, the multipliers and the product.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event Sign minus)
open Strategy.Provisional

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The three displays for every signed prefix formed from small data of `D₀`. The constant `a`
follows the constant `H` of the face input. -/
theorem exists_cutConstant (C : DomainChoices p) {H : ℝ} (hH : 1 ≤ H) : ∃ a : ℝ, 1 ≤ a ∧
    C.Small fun {μ ε} (X : Base.{u} C.toBaseChoices μ ε) D =>
      ∀ {K : ℝ} (hK : 1 ≤ K) {κ : CapConstants} (s : ∀ j, CapSystem κ j) (σ : Sign)
        (Z : SignedPrefix (C.signedChoices hK κ) X.S X.record.q.η) {Raff : ℝ},
          X.IsSigned D.labels.toLabelCharts hK s σ Z → Z.FaceInput H Raff →
            Z.CutEstimates a := by
  obtain ⟨εA,CA,hA⟩ :=
    Strategy.Provisional.exists_angularWitness C.low.choices.toPreparation
  obtain ⟨q,-⟩ := Heat.Profiles.exists_order 2 le_rfl
  obtain ⟨k,Kg,-,-,-,-,-,η₁,h₁,hE⟩ := optical_charts.{u} C hA q
  obtain ⟨Km,hm,hM⟩ := exists_magnitudes.{u} C.toBaseChoices k.ordinary
  have h₂ := C.one_le_Cbr
  have h₃ := k.one_ordinary
  set K₀ := C.Cbr + Km + 2 * k.ordinary with e₀
  have hK₀ : 1 ≤ K₀ := by linarith
  obtain ⟨a,ha,hc⟩ := PrefixHeat.exists_cutEstimates (p := p) hH hK₀ (2 * C.R₁)
  refine ⟨a,ha,η₁,h₁,?_⟩
  intro μ ε X D hX K hK κ s σ Z Raff hZ hF
  have E := hE X D hX
  have hη : 0 ≤ X.record.q.η := (Domain.size_mem (X := X)).1.le
  have hw {x : ℝ} (hx : x ≤ K₀) : x * X.record.q.η ≤ K₀ * X.record.q.η :=
    mul_le_mul_of_nonneg_right hx hη
  have he (θ : Sphere) (v : ℝ) := E.inputs.ordinary.energies minus θ (-v)
  refine hc rfl hF (fun θ => hZ.angles (fun q hq θ => ?_) (fun i q hq hq' => ?_) θ)
    (fun v θ => (hZ.mean_two (he θ v)).trans (ENNReal.ofReal_le_ofReal ?_))
    fun v θ => (hZ.cap_four (he θ v)).trans (ENNReal.ofReal_le_ofReal (hw (by linarith)))
  · have h₄ := D.minus_scalars hq θ
    have h₅ := abs_nonneg (X.defect q θ)
    exact (by linarith : _ ≤ C.Cbr * X.record.q.η).trans (hw (by linarith))
  · exact ((hM X E.inputs.comparison (fun θ => (E.comparison minus θ).1) E.inputs.ordinary).1
      i q hq hq').trans (ENNReal.ofReal_le_ofReal (hw (by linarith)))
  · rw [← mul_assoc]
    exact hw (by linarith)

/-- **Lemma** `st:fd147-3:cut-heat`. `C` fixes the parameters of `D₀` with the additional choices of
`D₁`, κ carries the aperture with the caps and their systems, and σ is one of the two normalized
phases. The prefix may be formed with every chart constant `K ≥ K_f`. -/
theorem cut_heat (C : IndividualChoices p) : ∃ Kf : ℝ, 2 ≤ Kf ∧ ∃ a : ℝ, 1 ≤ a ∧
    C.Small fun {μ ε} (X : Base.{u} C.toBaseChoices μ ε) D κ =>
      ∀ {K : ℝ} (hK : 1 ≤ K), Kf ≤ K → ∀ σ : Sign,
        ∃ Z : SignedPrefix (C.signedChoices hK κ.caps) X.S X.record.q.η,
          X.IsSigned D.labels.toLabelCharts hK κ.system σ Z ∧ Z.FaceInput Kf (3/2) ∧
            Z.CutEstimates a ∧ Z.CutRegular := by
  obtain ⟨Kf,hf,η₁,h₁,hF⟩ := exists_faceInput.{u} C.toDomainChoices
  obtain ⟨a,ha,η₂,h₂,hA⟩ := exists_cutConstant.{u} C.toDomainChoices (one_le_two.trans hf)
  refine ⟨Kf,hf,a,ha,min η₁ η₂,⟨lt_min h₁.1 h₂.1,(min_le_left _ _).trans h₁.2⟩,?_⟩
  intro μ ε X D κ hX K hK hKf σ
  obtain ⟨Z,hZ,hI⟩ := hF X D (hX.trans (min_le_left _ _)) hK hKf κ.system σ
  exact ⟨Z,hZ,hI,hA X D (hX.trans (min_le_right _ _)) hK κ.system σ Z hZ hI,
    PrefixHeat.cutRegular Z⟩

end Curvature.Aggregation.PrefixData
