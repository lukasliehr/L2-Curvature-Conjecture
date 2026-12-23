import Curvature.Optical.Buffer.Assembly.BothPhases
import Curvature.Optical.MassiveShear.Prefix.Statement

/-!
# The angular assembly with the localized shear estimates

For Theorem `st:a19-angular-assembly:main`. The localized massive data of `st:fd115-2:massive` hold
for every angular prefix within the tests. They apply to the prefix of the assembly input and to its
reflection, so estimate (1) holds for the records of both normalized increasing phases, with the
same constants. The pointwise bound of `X°` and the increment of `Y°` are the input of the ray
estimates.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open MassiveShear (Thresholds)
open MassiveShear.Prefix (LocalizedMassive)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

/-- The angular assembly from the localized massive data H of the preparation. -/
theorem assembly_of_massive (P : AssemblyChoices p) (F : CapChoices) {Kf Cₑ hm ηm Cs : ℝ}
    {T : Thresholds Kf} (H : LocalizedMassive P.angularChoices P.hs P.ηs T Cₑ hm ηm Cs) :
    ∃ (hstar ηstar c₀ Cζ Cσ C B₀ C₁ Kr : ℝ) (Ca : ℝ → ℝ),
      (hstar ∈ Ioc (0:ℝ) 1 ∧ ηstar ∈ Ioc (0:ℝ) 1 ∧ c₀ ∈ Ioc (0:ℝ) 1) ∧
      (c₀ ≤ 1/512 ∧ 192*C₁*Real.exp Kr*c₀ ≤ F.r ∧ 2*C₁*Real.exp Kr*c₀ ≤ 1) ∧
      (1 ≤ B₀ ∧ B₀ ≤ C₁ ∧ 1 ≤ Kr) ∧
      ∀ {S h η ε : ℝ} (D : AssemblyInput P S h η ε) (hh : h ≤ min hstar (P.Ko*η)), η ≤ ηstar →
        c₀ ≤ aperture P.toPreparation P.I₀ ∧
        ((D.toPrefix (hh.trans (min_le_right _ _))).buffer = D.buffer ∧
          (D.toPrefix (hh.trans (min_le_right _ _))).broad = D.broad ∧
            P.angularChoices.Kb = P.Ko ∧ D.buffer.cap.d.η.toReal = ε ∧ ε ∈ Icc 0 η) ∧
        (∀ x, P.ϑ x = P.step.φ (‖x‖/P.R - 3)) ∧
        ∀ B : PreparedBuffer P.toPreparation S h η P.I₀,
          B = D.buffer ∨ B = D.buffer.reflectedBuffer → ∀ cs ∈ Ioc 0 c₀, ∀ j : ℕ,
            ∃ K : AngularCap P.toPreparation F S h η P.I₀ cs j, K.toPreparedBuffer = B ∧
              ((∀ x ∈ tsupport P.ι, outputCut P.R =ᶠ[𝓝 x] 1) ∧
                (∀ x, outputCut P.R x ∈ Icc (0:ℝ) 1) ∧
                (tsupport fun p : ℝ × Space => outputCut P.R p.2) ∩ Icc 0 S ×ˢ univ ⊆ K.inner) ∧
              K.ShearEstimates Cs ∧ K.SectorEstimates Cζ Cσ Ca C B₀ C₁ Kr := by
  have hr {S h η : ℝ} (D : AngularPrefix P.angularChoices S h η) (hh : h ≤ min P.hs hm)
      (hη : η ≤ min P.ηs ηm) : D.Residual Cs := by
    obtain ⟨L,-,-,-,hb,-⟩ := H.realize D hh hη
    exact AngularPrefix.residual_of_shear ⟨H.positive,L.U,L.Z,hb⟩
  obtain ⟨hstar,ηstar,c₀,Cζ,Cσ,C,B₀,C₁,Kr,Ca,⟨k₁,k₂,k₃⟩,k₄,k₅,Q⟩ :=
    assembly_of_residual P F H.ray H.data H.positive.le hr
  refine ⟨min hstar hm,min ηstar ηm,c₀,Cζ,Cσ,C,B₀,C₁,Kr,Ca,
    ⟨⟨lt_min k₁.1 H.ray,(min_le_left _ _).trans k₁.2⟩,
      ⟨lt_min k₂.1 H.data,(min_le_left _ _).trans k₂.2⟩,k₃⟩,k₄,k₅,
        fun {S h η ε} D hh hη => ?_⟩
  have g₁ : h ≤ P.Ko*η := hh.trans (min_le_right _ _)
  have g₂ : h ≤ min hstar hm := hh.trans (min_le_left _ _)
  have g₃ : h ≤ min P.hs hm := le_min D.sharpRay (g₂.trans (min_le_right _ _))
  have g₄ : η ≤ min P.ηs ηm := le_min D.sharpData (hη.trans (min_le_right _ _))
  obtain ⟨q₁,q₂,q₃,q₄⟩ := Q D (le_min (g₂.trans (min_le_left _ _)) g₁) (hη.trans (min_le_left _ _))
  refine ⟨q₁,q₂,q₃,fun B hB cs hcs j => ?_⟩
  obtain ⟨K,hK,q₅,q₆⟩ := q₄ B hB cs hcs j
  refine ⟨K,hK,q₅,?_,q₆⟩
  rcases hB with rfl | rfl
  · exact H.shearEstimates (D.toPrefix g₁) g₃ g₄ K hK
  · exact H.shearEstimates (D.toPrefix g₁).reflect g₃ g₄ K hK

end Curvature.Optical.Buffer
