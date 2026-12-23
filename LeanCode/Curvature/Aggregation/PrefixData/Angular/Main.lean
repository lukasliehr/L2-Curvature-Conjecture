import Curvature.Aggregation.PrefixAngular.Main
import Curvature.Aggregation.PrefixData.Angular.CentreRays
import Curvature.Aggregation.PrefixData.Parameters

/-!
# The individual caps with their angular records and the parameters of the full prefix

`st:fd147-3:rays` for the records of `st:fd147-3:angular`. For assembly parameters which cover the
bound determined by `D₀` the hypothesis on the angular records holds for all sufficiently small
data, so the numbers `H,K_sh` of the centre rays give the individual estimates of
`st:fd147-3:parameters`. Hence the comparison numbers `K,C_a,A₀,A` and the full parameters exist for
all parameters of `D₀`. For every choice of these numbers the record on each cap holds with exactly
these constants.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event Sign minus)
open PrefixAngular (Fitted exists_fitted recorded)
open TransportCap (Cap)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- Two properties of small data hold together. -/
theorem IndividualChoices.Small.combine {C : IndividualChoices p} {P Q R : ∀ {μ : Multipliers C.low}
    {ε : ℝ} (X : Base.{u} C.toBaseChoices μ ε), Domain C.toDomainChoices X → IndividualCaps C →
      Prop} (hP : C.Small P) (hQ : C.Small Q) (h : ∀ {μ : Multipliers C.low} {ε : ℝ}
        (X : Base.{u} C.toBaseChoices μ ε) (D : Domain C.toDomainChoices X) (κ : IndividualCaps C),
          P X D κ → Q X D κ → R X D κ) : C.Small R := by
  obtain ⟨η₁,h₁,hP⟩ := hP
  obtain ⟨η₂,h₂,hQ⟩ := hQ
  exact ⟨min η₁ η₂,⟨lt_min h₁.1 h₂.1,(min_le_left _ _).trans h₁.2⟩,fun X D κ hX =>
    h X D κ (hP X D κ (hX.trans (min_le_left _ _))) (hQ X D κ (hX.trans (min_le_right _ _)))⟩

variable {C : IndividualChoices p}

/-- **Lemma** `st:fd147-3:rays` on the angular records of the prefix. The numbers `H`, `K_sh` and
the threshold follow the parameters of `D₁` before the caps. -/
theorem prefix_rays (hC : Fitted.{u} C) : ∃ (H : ℝ) (h₂ : 2 ≤ H) (Ksh : ℝ) (hs : 1 ≤ Ksh)
    (hχ : ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ Ksh),
    2 * max C.tests.B₀ (C.tests.C₁ * Real.exp C.tests.Kr) ≤ H ∧
    C.Small.{u} fun X D κ => RayEstimates X D κ h₂ hs hχ := by
  obtain ⟨H,h₂,Ksh,hs,hχ,hb,h⟩ := centre_rays.{u} C
  exact ⟨H,h₂,Ksh,hs,hχ,hb,h.combine (recorded hC) fun _ _ _ h₁ h₃ => h₁ h₃⟩

/-- **The comparison numbers.** One pair `H,K_sh` with `H ≥ 2max(B₀,C₁e^{K_ray})` serves all
individual estimates on small data of `D₁`. After it all numbers `K,C_a,A₀,A` with the stated
inequalities are allowed. -/
theorem prefix_comparisons (hC : Fitted.{u} C) : ∃ H Ksh : ℝ,
    2 * max C.tests.B₀ (C.tests.C₁ * Real.exp C.tests.Kr) ≤ H ∧
    ∀ {K Ca A₀ B a half : ℝ}, H ≤ K → max 1 (max C.tests.fixed C.tests.ray) ≤ Ca → K ≤ A₀ →
      4 * max 1 (√K * Ca) ≤ B → A₀ ≤ a → C.tests.half ≤ half → half ≤ a →
        ∃ F : Comparisons.{u} C, F.H = H ∧ F.Ksh = Ksh ∧ F.K = K ∧ F.Ca = Ca ∧ F.A₀ = A₀ ∧
          F.prefactor = B ∧ F.A = a ∧ F.half = half := by
  obtain ⟨H,h₂,Ksh,hs,hχ,hb,η₀,h₀,h⟩ := prefix_rays hC
  exact ⟨H,Ksh,hb,fun hK hCa hA hB ha hh hh' => exists_comparisons C h₂ hs
    ⟨η₀,h₀,fun X D κ hX => (h X D κ hX).individual⟩ hK (hb.trans hK) hCa hA hB ha hh hh'⟩

/-- The full parameters of `st:fd147-3:parameters` exist for all parameters of `D₀`, every
`r_* ≥ 1`, every upper diameter `d_in ∈ (0,1/4]`, every shear bound of the aperture and every
separation factor `c₀ ∈ (0,1]`. -/
theorem exists_parameters (C : DomainChoices p) {r d b c₀ : ℝ} (hr : 1 ≤ r)
    (hd : d ∈ Ioc (0:ℝ) (1/4)) (hb : 0 < b) (hc : c₀ ∈ Ioc (0:ℝ) 1) :
    ∃ E : FullChoices.{u} p, E.toDomainChoices = C ∧ Fitted.{u} E.toIndividualChoices ∧
      E.r = r ∧ E.tests.dIn = d ∧ E.cShear = b ∧ E.cap.caps.c₀ = c₀ := by
  obtain ⟨D,rfl,hD,rfl,rfl,rfl⟩ := exists_fitted.{u} C hr hd hb
  obtain ⟨H,Ksh,-,h⟩ := prefix_comparisons hD
  obtain ⟨F,-⟩ := h (K := H) (A₀ := H) (a := max H D.tests.half) le_rfl le_rfl le_rfl le_rfl
    (le_max_left _ _) le_rfl (le_max_right _ _)
  obtain ⟨E,rfl,-,hE,-⟩ := exists_fullChoices D F hc
  exact ⟨E,rfl,hD,rfl,rfl,rfl,hE⟩

/-- The records on the caps at the comparison numbers of a full prefix. For small data with angular
records each increasing branch gives a signed prefix with the constant `K`. On all its caps with the
given aperture and any Borel annular datum the estimates hold with `C_full = √K C_a`, and the
transport record holds with `K_sh`, the base `A₀` and the fixed prefactor. -/
theorem Comparisons.records (F : Comparisons.{u} C) : C.Small.{u} fun X D κ => Recorded X D κ →
    ∃ hχ : ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ F.Ksh, ∀ σ : Sign,
      ∃ Z : SignedPrefix (C.signedChoices F.spec.1.2.2.2.2.1 κ.caps) X.S X.record.q.η,
        X.IsSigned D.labels.toLabelCharts F.spec.1.2.2.2.2.1 κ.system σ Z ∧
        Z.FaceInput F.K (3/2) ∧ ∀ U W,
          (D.uniform.buffer minus).ShearBounds C.χ₀ U X.record.q.η C.tests.shear W →
            ∀ b : Cap Z.transport, b.c = κ.caps.c →
              CapRecord b (Z.localizerAt F.one_le_Ksh hχ)
                (fun q θ => slots ((D.uniform.buffer minus).innerShear C.χ₀ U q θ))
                (fun q θ => slots ((D.uniform.buffer minus).restShear C.χ₀ U q θ))
                F.Ca F.A₀ F.prefactor := by
  obtain ⟨η₀,h₀,h⟩ := F.covered
  refine ⟨η₀,h₀,fun X D κ hX T => ?_⟩
  have E := h X D κ hX
  refine ⟨E.cutoff,fun σ => ?_⟩
  obtain ⟨Z,hZ,hF,h₁,h₂⟩ := E.signed σ
  refine ⟨Z,hZ,hF,fun U W B b hb => ?_⟩
  obtain ⟨h₃,h₄⟩ := hZ.amplitudes T F.one_le_Ksh E.cutoff F.bases_le
    (max_le F.one_le_Ca F.prefactors_le) b hb
  exact ⟨h₃,h₄,h₁ b hb,h₂ U W B b hb,rayInput F.K_le_A₀ F.prefactor_ge
    (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans F.one_le_Ca)) h₃ h₄⟩

end Curvature.Aggregation.PrefixData
